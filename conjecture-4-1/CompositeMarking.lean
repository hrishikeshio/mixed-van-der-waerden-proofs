import Mathlib
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! Maran, Reddy, Sharma and Tripathi's Conjecture 4.1 for primes from 53 onwards. -/

-- Blocks
/- The distinguished point and consecutive singleton blocks for the
classification proposed in Maran–Reddy–Sharma–Tripathi, Remark 2.10.
The sliding-window argument also appears in Korsky, arXiv:2606.01780v2,
Lemma 2.1. -/

namespace Maran210

/-- A set meets all length-p progressions with positive difference in [1,N]. -/
def Hits (p N : ℕ) (H : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 1 ≤ a → 0 < d → a+(p-1)*d ≤ N → ∃ j < p, a+j*d ∈ H

/-- First point in row i after deleting 1+a*p and reindexing the p−1 rows. -/
def blockStart (p a i : ℕ) := i*p + if i < a then 1 else 2

theorem starts_separated {p a i j : ℕ} (hij : i < j) :
    blockStart p a i+p ≤ blockStart p a j := by
  have bound := Nat.mul_le_mul_right p (show i+1 ≤ j by omega)
  rw [Nat.succ_mul] at bound
  unfold blockStart
  split <;> split <;> omega

private theorem pivot_not_in_block {p a i x : ℕ}
    (lo : blockStart p a i ≤ x) (hi : x < blockStart p a i+p) : x ≠ 1+a*p := by
  by_cases h : i < a
  · have bound := Nat.mul_le_mul_right p (show i+1 ≤ a by omega)
    rw [Nat.succ_mul] at bound
    simp [blockStart,h] at lo hi
    omega
  · have bound := Nat.mul_le_mul_right p (show a ≤ i by omega)
    simp [blockStart,h] at lo hi
    omega

/-- The pivot and the unique member of H in each of the remaining rows. -/
structure BlockPartition (p : ℕ) (H : Finset ℕ) where
  pivot : Fin p
  mark : ℕ → ℕ
  pivot_mem : 1 + pivot.val*p ∈ H
  mark_mem : ∀ i < p-1, mark i ∈ H
  mark_lo : ∀ i < p-1, blockStart p pivot.val i ≤ mark i
  mark_hi : ∀ i < p-1, mark i < blockStart p pivot.val i + p
  unique_mark : ∀ i < p-1, ∀ x ∈ H,
    blockStart p pivot.val i ≤ x → x < blockStart p pivot.val i+p → x = mark i
  all_holes : H = insert (1+pivot.val*p) ((Finset.range (p-1)).image mark)

/-- Cardinality and the central step-p progression force an exact block
partition. Thus the subset-of-interval hypothesis is actually redundant. -/
theorem exists_blockPartition {p : ℕ} (hp : 0 < p) {H : Finset ℕ}
    (hcard : H.card = p) (hH : Hits p ((p-1)*p+1) H) :
    Nonempty (BlockPartition p H) := by
  classical
  obtain ⟨a, ha, hq⟩ := hH 1 p (by decide) hp (by omega)
  have exists_mark (i : ℕ) : ∃ x, i < p-1 →
      x ∈ H ∧ blockStart p a i ≤ x ∧ x < blockStart p a i+p := by
    by_cases hi : i < p-1
    · have bound := Nat.mul_le_mul_right p (show i+1 ≤ p-1 by omega)
      rw [Nat.succ_mul] at bound
      obtain ⟨j,hj,hm⟩ := hH (blockStart p a i) 1
        (by unfold blockStart; split <;> omega) (by decide)
        (by unfold blockStart; split <;> omega)
      exact ⟨_,fun _ => ⟨hm,by omega,by omega⟩⟩
    · exact ⟨0,fun contra => False.elim (hi contra)⟩
  choose f hf using exists_mark
  let S := (Finset.range (p-1)).image f
  have disjointRows (i j : ℕ) (hi : i < p-1) (hj : j < p-1)
      (hij : i < j) : f i < f j :=
    ((hf i hi).2.2.trans_le (starts_separated hij)).trans_le (hf j hj).2.1
  have inj : Set.InjOn f (Finset.range (p-1) : Finset ℕ) := by
    intro i hi j hj eq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with alt|same|agt
    · exact ((disjointRows i j hi' hj' alt).ne eq).elim
    · exact same
    · exact ((disjointRows j i hj' hi' agt).ne eq.symm).elim
  have qout : 1+a*p ∉ S := by
    intro hs
    obtain ⟨i,hir,heq⟩ := Finset.mem_image.mp hs
    have h := hf i (Finset.mem_range.mp hir)
    exact pivot_not_in_block h.2.1 h.2.2 heq
  have sub : insert (1+a*p) S ⊆ H := by
    rw [Finset.insert_subset_iff]
    refine ⟨hq,?_⟩
    intro x hx
    obtain ⟨i,hir,rfl⟩ := Finset.mem_image.mp hx
    exact (hf i (Finset.mem_range.mp hir)).1
  have scard : S.card = p-1 := by
    change ((Finset.range (p-1)).image f).card = p-1
    rw [Finset.card_image_of_injOn inj,Finset.card_range]
  have full : H = insert (1+a*p) S := by
    apply (Finset.eq_of_subset_of_card_le sub ?_).symm
    rw [hcard,Finset.card_insert_of_notMem qout,scard]
    omega
  refine ⟨⟨⟨a,ha⟩,f,hq,fun i hi => (hf i hi).1,
    fun i hi => (hf i hi).2.1,fun i hi => (hf i hi).2.2,?_,full⟩⟩
  intro i hi x hx lo up
  simp only at lo up ⊢
  rw [full] at hx
  rcases Finset.mem_insert.mp hx with hx|hx
  · exact (pivot_not_in_block lo up hx).elim
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h|eq|h
    · have := starts_separated (p:=p) (a:=a) h
      have := (hf j hj').2.1
      omega
    · rw [eq]
    · have := starts_separated (p:=p) (a:=a) h
      have := (hf j hj').2.2
      omega


/-- A consecutive run of t singleton p-blocks in any interval yields a
permutation modulo t. This statement does not assume a bound on the total
number of holes or the shape of any other block. -/
theorem singleton_window {p t b N : ℕ} {H : Finset ℕ} (hp : 0 < p)
    (ht : 0 < t) (hb : 1 ≤ b) (hN : b+t*p ≤ N+1) (hit : Hits p N H)
    (mark : ℕ → ℕ) (hlo : ∀ i < t, b ≤ mark i)
    (unique : ∀ i < t, ∀ x ∈ H, b+i*p ≤ x → x < b+i*p+p → x = mark i) :
    Function.Bijective (fun i : Fin t => (⟨mark i.val % t, Nat.mod_lt _ ht⟩ : Fin t)) := by
  let f : Fin t → Fin t := fun i => ⟨(mark i.val-b)%t, Nat.mod_lt _ ht⟩
  have fsur : Function.Surjective f := by
    intro r
    have bound := hN
    rw [Nat.mul_comm t p] at bound
    have succProd : (p-1)*t+t = p*t := by
      rw [← Nat.succ_mul, show (p-1).succ=p by omega]
    obtain ⟨j,hj,hh⟩ := hit (b+r.val) t (by omega) ht (by have := r.isLt; omega)
    let e := r.val+j*t
    have he : e < t*p := by
      have prod := Nat.mul_le_mul_right t (show j+1 ≤ p by omega)
      rw [Nat.succ_mul] at prod
      rw [Nat.mul_comm t p]
      have := r.isLt
      dsimp [e]
      omega
    have hrow : e/p < t := (Nat.div_lt_iff_lt_mul hp).mpr he
    have div := Nat.div_add_mod e p
    rw [Nat.mul_comm p (e/p)] at div
    have hrem := Nat.mod_lt e hp
    have hx : b+e ∈ H := by simpa [e,Nat.add_assoc] using hh
    have hm := unique (e/p) hrow (b+e) hx (by omega) (by omega)
    refine ⟨⟨e/p,hrow⟩,Fin.ext ?_⟩
    change (mark (e/p)-b)%t = r.val
    rw [← hm, Nat.add_sub_cancel_left]
    simp [e,Nat.add_mod,Nat.mod_eq_of_lt r.isLt]
  have finj : Function.Injective f := Finite.injective_iff_surjective.mpr fsur
  have inj : Function.Injective (fun i : Fin t =>
      (⟨mark i.val % t, Nat.mod_lt _ ht⟩ : Fin t)) := by
    intro i j eqij
    apply finj
    apply Fin.ext
    exact Nat.ModEq.sub_right (hlo _ i.isLt) (hlo _ j.isLt) (congrArg Fin.val eqij)
  exact ⟨inj, Finite.injective_iff_surjective.mp inj⟩

/-- Apply the generic permutation lemma to any window entirely before or
entirely after the pivot of the exact p-hole partition. -/
theorem BlockPartition.window {p : ℕ} {H : Finset ℕ} (B : BlockPartition p H)
    (hp : 0 < p) (hit : Hits p ((p-1)*p+1) H) (i t : ℕ) (ht : 0 < t)
    (hend : i+t ≤ p-1) (side : i+t ≤ B.pivot.val ∨ B.pivot.val ≤ i) :
    Function.Bijective (fun j : Fin t =>
      (⟨B.mark (i+j.val) % t, Nat.mod_lt _ ht⟩ : Fin t)) := by
  let b := blockStart p B.pivot.val i
  have align (j : ℕ) (hj : j < t) :
      blockStart p B.pivot.val (i+j) = b+j*p := by
    dsimp [b,blockStart]
    rw [Nat.add_mul]
    rcases side with left|right
    · rw [if_pos (by omega),if_pos (by omega)]
      omega
    · rw [if_neg (by omega),if_neg (by omega)]
      omega
  have top : b+t*p ≤ (p-1)*p+1+1 := by
    have bound := Nat.mul_le_mul_right p hend
    rw [Nat.add_mul] at bound
    dsimp [b,blockStart]
    split <;> omega
  apply singleton_window hp ht (b:=b) (N:=(p-1)*p+1) (H:=H)
    (by dsimp [b,blockStart];split <;> omega) top hit (fun j => B.mark (i+j))
  · intro j hj
    have lower := B.mark_lo (i+j) (by omega)
    rw [align j hj] at lower
    omega
  · intro j hj x hx lo hi
    apply B.unique_mark (i+j) (by omega) x hx
    · rwa [align j hj]
    · rwa [align j hj]


/-- Moving the window one row to the right preserves the residue of the point
removed on the left and added on the right. -/
theorem BlockPartition.window_congr {p : ℕ} {H : Finset ℕ} (B : BlockPartition p H)
    (hp : 0 < p) (hit : Hits p ((p-1)*p+1) H) (i t : ℕ) (ht : 0 < t)
    (hend : i+t+1 ≤ p-1) (side : i+t+1 ≤ B.pivot.val ∨ B.pivot.val ≤ i) :
    B.mark (i+t) % t = B.mark i % t := by
  have left := B.window hp hit i t ht (by omega) (by omega)
  have right := B.window hp hit (i+1) t ht (by omega) (by omega)
  obtain ⟨j,hj⟩ := right.2 ⟨B.mark i % t,Nat.mod_lt _ ht⟩
  have heq := congrArg Fin.val hj
  change B.mark (i+1+j.val)%t = B.mark i%t at heq
  by_cases last : j.val+1 = t
  · rwa [show i+1+j.val=i+t by omega] at heq
  · have hmid : j.val+1 < t := by have := j.isLt; omega
    let u : Fin t := ⟨j.val+1,hmid⟩
    let z : Fin t := ⟨0,ht⟩
    obtain bad : u = z := left.1 (by
      apply Fin.ext
      change B.mark (i+(j.val+1))%t=B.mark (i+0)%t
      rwa [Nat.add_zero,show i+(j.val+1)=i+1+j.val by omega])
    have impossible := congrArg Fin.val bad
    change j.val+1=0 at impossible
    omega


/-- Adjacent marks in a singleton run differ by at most p: otherwise the
ordinary length-p progression immediately after the first would miss H. -/
theorem singleton_adjacent_gap {p b N x y : ℕ} {H : Finset ℕ} (hp : 0 < p)
    (hit : Hits p N H) (xlo : b ≤ x) (yhi : y < b+p+p) (yN : y ≤ N)
    (onlyX : ∀ u ∈ H, b ≤ u → u < b+p → u = x)
    (onlyY : ∀ u ∈ H, b+p ≤ u → u < b+p+p → u = y) : y ≤ x+p := by
  by_contra! tooFar
  obtain ⟨j,hj,hm⟩ := hit (x+1) 1 (by omega) (by decide) (by omega)
  by_cases loc : x+1+j*1 < b+p
  · have := onlyX _ hm (by omega) loc
    omega
  · have := onlyY _ hm (by omega) (by omega)
    omega

theorem BlockPartition.mark_next_le {p : ℕ} {H : Finset ℕ} (B : BlockPartition p H)
    (hp : 0 < p) (hit : Hits p ((p-1)*p+1) H) (i : ℕ) (hend : i+1 < p-1)
    (side : i+1 < B.pivot.val ∨ B.pivot.val ≤ i) : B.mark (i+1) ≤ B.mark i+p := by
  let b := blockStart p B.pivot.val i
  have align : blockStart p B.pivot.val (i+1) = b+p := by
    dsimp [b,blockStart]
    rw [Nat.succ_mul]
    rcases side with left|right
    · rw [if_pos (by omega),if_pos (by omega)]
      omega
    · rw [if_neg (by omega),if_neg (by omega)]
      omega
  have hi := B.mark_hi (i+1) hend
  have endN : B.mark (i+1) ≤ (p-1)*p+1 := by
    have bound := Nat.mul_le_mul_right p (show (i+1)+1 ≤ p-1 by omega)
    rw [Nat.succ_mul] at bound
    unfold blockStart at hi
    split at hi <;> omega
  rw [align] at hi
  apply singleton_adjacent_gap hp hit (b:=b) (B.mark_lo i (by omega)) hi endN
  · exact B.unique_mark i (by omega)
  · simpa only [align] using B.unique_mark (i+1) hend


end Maran210

-- Rows41
/- Global row accounting with an arbitrary number of full rows, adapted from the Conjecture 4.2 proof for
Maran, Reddy, Sharma and Tripathi. -/

namespace Maran41

open Maran210

/-- Representatives of the r full rows and the two leftover holes. -/
structure SurplusRows (p r : ℕ) (H : Finset ℕ) where
  mark : ℕ → ℕ
  extra : Finset ℕ
  mark_mem : ∀ i < r, mark i ∈ H
  mark_lo : ∀ i < r, i*p < mark i
  mark_hi : ∀ i < r, mark i ≤ (i+1)*p
  extra_card : extra.card = 2
  extra_sub : extra ⊆ H
  disjoint : Disjoint ((Finset.range (r)).image mark) extra
  all_holes : H = ((Finset.range (r)).image mark) ∪ extra

theorem exists_surplusRows_prefer {p r : ℕ} {H : Finset ℕ} (hp : 0 < p)
    (hcard : H.card=r+2) (hit : Hits p (r*p+5) H) (P : ℕ → Prop) :
    ∃ B : SurplusRows p r H, ∀ i < r,
      (∃ y ∈ H, i*p < y ∧ y ≤ (i+1)*p ∧ P y) → P (B.mark i) := by
  classical
  have chooseRow (i : ℕ) : ∃ x, i < r →
      (x∈H ∧ i*p < x ∧ x ≤ (i+1)*p) ∧
      ((∃ y ∈ H, i*p < y ∧ y ≤ (i+1)*p ∧ P y) → P x) := by
    by_cases hi : i < r
    · by_cases good : ∃ y ∈ H, i*p < y ∧ y ≤ (i+1)*p ∧ P y
      · obtain ⟨y,hy,hlo,hhi,hP⟩ := good
        exact ⟨y,fun _ => ⟨⟨hy,hlo,hhi⟩,fun _ => hP⟩⟩
      · have cap := Nat.mul_le_mul_right p (show i+1 ≤ r by omega)
        rw [Nat.succ_mul] at cap
        obtain ⟨j,hj,hx⟩ := hit (i*p+1) 1 (by omega) (by decide) (by omega)
        exact ⟨_,fun _ => ⟨⟨hx,by omega,by rw [Nat.succ_mul];omega⟩,
          fun contra => (good contra).elim⟩⟩
    · exact ⟨0,fun contra => (hi contra).elim⟩
  choose f spec using chooseRow
  have hf (i : ℕ) (hi : i<r) := (spec i hi).1
  let S := (Finset.range (r)).image f
  have order {i j : ℕ} (hi : i < r) (hj : j < r) (h : i < j) : f i < f j :=
    ((hf i hi).2.2.trans (Nat.mul_le_mul_right p (show i+1 ≤ j by omega))).trans_lt
      (hf j hj).2.1
  have inj : Set.InjOn f (Finset.range (r) : Finset ℕ) := by
    intro i hi j hj eq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact ((order hi' hj' h).ne eq).elim
    · exact h
    · exact ((order hj' hi' h).ne eq.symm).elim
  have cardS : S.card = r := by
    change ((Finset.range (r)).image f).card = r
    rw [Finset.card_image_of_injOn inj,Finset.card_range]
  have sub : S ⊆ H := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (hf i (Finset.mem_range.mp hi)).1
  refine ⟨⟨f,H \ S,fun i hi => (hf i hi).1,fun i hi => (hf i hi).2.1,
    fun i hi => (hf i hi).2.2,?_,Finset.sdiff_subset,?_,?_⟩,fun i hi => (spec i hi).2⟩
  · rw [Finset.card_sdiff_of_subset sub,hcard,cardS]
    omega
  · exact Finset.disjoint_left.mpr fun x hx he => (Finset.mem_sdiff.mp he).2 hx
  · ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    change x∈H ↔ x∈S ∨ (x∈H ∧ x∉S)
    by_cases hx : x∈S
    · simp [hx,sub hx]
    · simp [hx]

theorem exists_surplusRows {p r : ℕ} {H : Finset ℕ} (hp : 0<p)
    (hcard : H.card=r+2) (hit : Hits p (r*p+5) H) :
    Nonempty (SurplusRows p r H) :=
  let ⟨B,_⟩ := exists_surplusRows_prefer hp hcard hit (fun _ => True)
  ⟨B⟩

/-- Every additional point in a row, other than its designated mark, is an extra. -/
theorem SurplusRows.extra_or_mark {p r : ℕ} {H : Finset ℕ} (B : SurplusRows p r H)
    {i x : ℕ} (_hi : i<r) (hx : x∈H) (lo : i*p<x) (up : x≤(i+1)*p) :
    x∈B.extra ∨ x=B.mark i := by
  rw [B.all_holes] at hx
  rcases Finset.mem_union.mp hx with hm|he
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
    have hj' := Finset.mem_range.mp hj
    right
    rcases lt_trichotomy i j with h|e|h
    · have := Nat.mul_le_mul_right p (show i+1≤j by omega)
      have := B.mark_lo j hj'
      omega
    · rw [e]
    · have := Nat.mul_le_mul_right p (show j+1 ≤ i by omega)
      have := B.mark_hi j hj'
      omega
  · exact Or.inl he

/-- A two-point set cannot meet all three disjoint consecutive intervals. -/
private theorem one_third_empty (E : Finset ℕ) (he : E.card ≤ 2) (s p : ℕ) :
    ∃ b, b+s ≤ 3*s ∧ ∀ x ∈ E, ¬ (b*p < x ∧ x ≤ (b+s)*p) := by
  by_cases h0 : ∃ x∈E, 0 < x ∧ x ≤ s*p
  · obtain ⟨x,hx,xlo,xhi⟩ := h0
    by_cases h1 : ∃ y∈E, s*p < y ∧ y ≤ (s+s)*p
    · obtain ⟨y,hy,ylo,yhi⟩ := h1
      refine ⟨s+s,by omega,?_⟩
      intro z hz hzloc
      have xy : x ≠ y := by omega
      have yz : y ≠ z := by omega
      have xz : x ≠ z := by omega
      have subset : ({x,y,z} : Finset ℕ) ⊆ E := by
        simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using
          And.intro hx (And.intro hy hz)
      have count := (Finset.card_le_card subset).trans he
      simp [xy,yz,xz] at count
    · exact ⟨s,by omega,fun y hy hiloc => h1 ⟨y,hy,hiloc⟩⟩
  · refine ⟨0,by omega,?_⟩
    intro x hx hl
    exact h0 ⟨x,hx,by simpa using hl⟩

/-- The first three sets of s rows contain a full run without either surplus
hole. In particular every point of H in those rows is its designated mark. -/
theorem SurplusRows.clean_run {p r : ℕ} {H : Finset ℕ} (B : SurplusRows p r H)
    (s : ℕ) (hs : 3*s ≤ r) :
    ∃ b, b+s ≤ r ∧
      (∀ x∈B.extra, ¬ (b*p < x ∧ x ≤ (b+s)*p)) ∧
      (∀ j < s, ∀ x∈H, (b+j)*p < x → x ≤ (b+j+1)*p → x=B.mark (b+j)) := by
  obtain ⟨b,hb,absent⟩ := one_third_empty B.extra B.extra_card.le s p
  refine ⟨b,by omega,absent,?_⟩
  intro j hj x hx lo hi
  rcases B.extra_or_mark (i:=b+j) (by omega) hx lo hi with ex|eq
  · apply (absent x ex ?_).elim
    exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right p (by omega : b≤b+j)) lo,
      hi.trans (Nat.mul_le_mul_right p (by omega : b+j+1≤b+s))⟩
  · exact eq


end Maran41

-- LongSide
/- Rigidity on one side of a distinguished hole in a minimum transversal.
The ith full block has its hole at an offset u i between one and p.
Adding a fixed common translation to the hole coordinates preserves the
window assumption. -/

namespace MaranLongSide

def point (p : ℕ) (u : ℕ → ℕ) (i : ℕ) : ℕ := i*p + u i

/-- In each full window of t blocks, different holes have different residues mod t. -/
def WindowDistinct (p s : ℕ) (u : ℕ → ℕ) : Prop :=
  ∀ t i, i+t ≤ s → ∀ j k, j < t → k < t → j ≠ k →
    point p u (i+j) % t ≠ point p u (i+k) % t

/-- Number of consecutive coordinate gaps of size p−2 among the first n edges. -/
def twoEdges (u : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => u i = u (i+1)+2).card

private theorem slide {p s : ℕ} {u : ℕ → ℕ} (W : WindowDistinct p s u)
    {t i : ℕ} (ht : 0<t) (hi : i+t<s) : u i ≡ u (i+t) [MOD t] := by
  let f (j : Fin t) : Fin t := ⟨point p u ((i+1)+j) % t, Nat.mod_lt _ ht⟩
  have finj : Function.Injective f := by
    intro j k he
    apply Fin.ext
    by_contra h
    exact W t (i+1) (by omega) j k j.isLt k.isLt h (congrArg Fin.val he)
  obtain ⟨j, hj⟩ := (Finite.surjective_of_injective finj)
    (⟨point p u i % t, Nat.mod_lt _ ht⟩ : Fin t)
  have hj' : point p u (i+1+j) % t = point p u i % t := congrArg Fin.val hj
  have bound := j.isLt
  have last : 1+j.val=t := by
    by_contra hh
    have hne := W t i (by omega) (1+j.val) 0 (by omega) ht (by omega)
    simp only [Nat.add_zero, ← Nat.add_assoc] at hne
    exact hne hj'
  have he : point p u i ≡ point p u (i+t) [MOD t] := by
    change point p u i % t = point p u (i+t) % t
    simpa only [Nat.add_assoc, last] using hj'.symm
  have base : i*p ≡ (i+t)*p [MOD t] := by
    rw [Nat.add_mul]
    exact Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)
  exact base.add_left_cancel he

private theorem three_residues (x y z : ℕ) (hxy : x%3 ≠ y%3)
    (hyz : y%3 ≠ z%3) (hxz : x%3 ≠ z%3) : (x+z)%3=(2*y)%3 := by
  omega

private theorem mod_three (z p a b c : ℕ) (hba : b ≤ a) (hcb : c ≤ b)
    (hab : (z+a)%3 ≠ (z+p+b)%3)
    (hbc : (z+p+b)%3 ≠ (z+2*p+c)%3)
    (hac : (z+a)%3 ≠ (z+2*p+c)%3) :
    (a-b)%3=(b-c)%3 := by
  have hr := three_residues (z+a) (z+p+b) (z+2*p+c) hab hbc hac
  clear hab hbc hac
  omega

private theorem prefix_eight (u : ℕ → ℕ) (n : ℕ)
    (hlow : ∀ i<n, u i = u (i+1)+2 ∨ u (i+1)+8 ≤ u i) :
    8*n+u n ≤ u 0 + 6*twoEdges u n := by
  induction n with
  | zero => simp [twoEdges]
  | succ n ih =>
    have h := ih (fun i hi => hlow i (by omega))
    have hl := hlow n (by omega)
    by_cases eq : u n = u (n+1)+2
    · have hc : twoEdges u (n+1) = twoEdges u n+1 := by
        simp [twoEdges, Finset.range_add_one, eq, Finset.filter_insert]
      omega
    · have hc : twoEdges u (n+1) = twoEdges u n := by
        simp [twoEdges, Finset.range_add_one, eq, Finset.filter_insert]
      omega

private theorem prefix_four (u : ℕ → ℕ) (n : ℕ)
    (hlow : ∀ i<n, u (i+1)+4 ≤ u i) : 4*n+u n ≤ u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => hlow i (by omega))
    have ht := hlow n (by omega)
    omega

/-- An uninterrupted run of at least (p−3)/3 blocks is rigid when at most
three consecutive hole pairs have coordinate gap p−2. -/
theorem constant_run (p s : ℕ) (u : ℕ → ℕ) (hp : 23 ≤ p) (hodd : p%2=1)
    (hsize : p ≤ 3*s+3) (hu : ∀ i<s, 1 ≤ u i ∧ u i ≤ p)
    (hmono : ∀ i j, i ≤ j → j < s → u j ≤ u i)
    (W : WindowDistinct p s u) (hshort : twoEdges u (s-1) ≤ 3) :
    ∀ i<s, u i = u 0 := by
  have hs : 7 ≤ s := by omega
  have parity (i : ℕ) (hi : i+1<s) : u i%2 = u (i+1)%2 := by
    have h := W 2 i (by omega) 0 1 (by decide) (by decide) (by decide)
    simp only [point, Nat.add_zero, Nat.add_one_mul] at h
    omega
  let drop (i : ℕ) := u i-u (i+1)
  have triple (i : ℕ) (hi : i+2<s) : drop i % 3 = drop (i+1) % 3 := by
    have h₁ := W 3 i (by omega) 0 1 (by decide) (by decide) (by decide)
    have h₂ := W 3 i (by omega) 1 2 (by decide) (by decide) (by decide)
    have h₃ := W 3 i (by omega) 0 2 (by decide) (by decide) (by decide)
    simp only [point, Nat.add_zero, Nat.add_mul, one_mul] at h₁ h₂ h₃
    exact mod_three (i*p) p _ _ _ (hmono _ _ (by omega) (by omega))
      (hmono _ _ (by omega) hi) h₁ h₂ h₃
  have allThree (i : ℕ) (hi : i+1<s) : drop 0 % 3 = drop i % 3 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (triple i (by omega))
  have evenDrop (i : ℕ) (hi : i+1<s) : drop i%2=0 := by
    have ha := hmono i (i+1) (by omega) hi
    have hb := parity i hi
    dsimp [drop]
    omega
  have same (i : ℕ) (hi : i+1<s) : drop i%6=drop 0%6 := by
    have ha := allThree i hi
    have hb := evenDrop i hi
    have hc := evenDrop 0 (by omega)
    omega
  have hlast := hu (s-1) (by omega)
  have hfirst := hu 0 (by omega)
  have first : drop 0%6=0 := by
    have hpar := evenDrop 0 (by omega)
    by_contra hn
    by_cases ht : drop 0%6=2
    · have hb := prefix_eight u (s-1) (by
        intro i hi
        have h := same i (by omega)
        change (u i-u (i+1))%6=drop 0%6 at h
        omega)
      omega
    · have hb := prefix_four u (s-1) (by
        intro i hi
        have h := same i (by omega)
        change (u i-u (i+1))%6=drop 0%6 at h
        omega)
      omega
  have common (i : ℕ) (hi : i<s) : u i%6 = u 0%6 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hmod := (same i (by omega)).trans first
      change (u i-u (i+1))%6=0 at hmod
      have hle := hmono i (i+1) (by omega) hi
      have hprior := ih (by omega)
      omega
  obtain ⟨t, ht, hts, hwidth, cop⟩ :
      ∃ t, 0<t ∧ t<s ∧ p-1<6*t ∧ Nat.Coprime 6 t := by
    by_cases hseven : s=7
    · exact ⟨5, by omega, by omega, by omega, by decide⟩
    · refine ⟨6*((s-2)/6)+1, by omega, by omega, by omega, ?_⟩
      rw [Nat.add_comm, Nat.coprime_add_mul_left_right]
      decide
  have equalStep (i : ℕ) (hi : i+t<s) : u i=u (i+t) := by
    have hle := hmono i (i+t) (by omega) hi
    have h₁ : 6 ∣ u i-u (i+t) :=
      (Nat.modEq_iff_dvd' hle).mp ((common (i+t) hi).trans (common i (by omega)).symm)
    have h₂ : t ∣ u i-u (i+t) := (Nat.modEq_iff_dvd' hle).mp (slide W ht hi).symm
    have hdiv := cop.mul_dvd_of_dvd_of_dvd h₁ h₂
    by_contra hne
    have hh := Nat.le_of_dvd (by omega : 0<u i-u (i+t)) hdiv
    have hleft := hu i (by omega)
    have hright := hu (i+t) hi
    omega
  have hstart := equalStep 0 (by omega)
  simp only [Nat.zero_add] at hstart
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hsmall : i≤t
    · have hl := hmono 0 i (by omega) hi
      have hr := hmono i t hsmall hts
      omega
    · have hsum : i-t+t=i := by omega
      have hback := equalStep (i-t) (by omega)
      rw [hsum] at hback
      exact hback.symm.trans (ih (i-t) (by omega) (by omega))

/-- The original p-hole problem has a side of at least (p−1)/2 blocks
and at most two edges of coordinate gap p−2. -/
theorem constant_offsets (p s : ℕ) (u : ℕ → ℕ) (hp : 23 ≤ p) (hodd : p%2=1)
    (hsize : p-1 ≤ 2*s) (hu : ∀ i<s, 1 ≤ u i ∧ u i ≤ p)
    (hmono : ∀ i j, i ≤ j → j < s → u j ≤ u i)
    (W : WindowDistinct p s u) (hshort : twoEdges u (s-1) ≤ 2) :
    ∀ i<s, u i = u 0 :=
  constant_run p s u hp hodd (by omega) hu hmono W (by omega)


end MaranLongSide

-- Rigidity41
/- Modular rigidity for composite row width in Maran et al., Conjecture 4.1.
The sliding and three-residue calculations are adapted from LongSide. -/

namespace Maran41
open MaranLongSide

private theorem slide {p s : ℕ} {u : ℕ → ℕ} (W : WindowDistinct p s u)
    {t i : ℕ} (ht : 0<t) (hi : i+t<s) : u i ≡ u (i+t) [MOD t] := by
  let f (j : Fin t) : Fin t := ⟨point p u ((i+1)+j) % t, Nat.mod_lt _ ht⟩
  have finj : Function.Injective f := by
    intro j k he
    apply Fin.ext
    by_contra h
    exact W t (i+1) (by omega) j k j.isLt k.isLt h (congrArg Fin.val he)
  obtain ⟨j, hj⟩ := (Finite.surjective_of_injective finj)
    (⟨point p u i % t, Nat.mod_lt _ ht⟩ : Fin t)
  have hj' : point p u (i+1+j) % t = point p u i % t := congrArg Fin.val hj
  have bound := j.isLt
  have last : 1+j.val=t := by
    by_contra hh
    have hne := W t i (by omega) (1+j.val) 0 (by omega) ht (by omega)
    simp only [Nat.add_zero, ← Nat.add_assoc] at hne
    exact hne hj'
  have he : point p u i ≡ point p u (i+t) [MOD t] := by
    change point p u i % t = point p u (i+t) % t
    simpa only [Nat.add_assoc, last] using hj'.symm
  have base : i*p ≡ (i+t)*p [MOD t] := by
    rw [Nat.add_mul]
    exact Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)
  exact base.add_left_cancel he

private theorem three_residues (x y z : ℕ) (hxy : x%3 ≠ y%3)
    (hyz : y%3 ≠ z%3) (hxz : x%3 ≠ z%3) : (x+z)%3=(2*y)%3 := by
  omega

private theorem mod_three (z p a b c : ℕ) (hba : b ≤ a) (hcb : c ≤ b)
    (hab : (z+a)%3 ≠ (z+p+b)%3)
    (hbc : (z+p+b)%3 ≠ (z+2*p+c)%3)
    (hac : (z+a)%3 ≠ (z+2*p+c)%3) :
    (a-b)%3=(b-c)%3 := by
  have hr := three_residues (z+a) (z+p+b) (z+2*p+c) hab hbc hac
  clear hab hbc hac
  omega


theorem common_slope {k s : ℕ} (u : ℕ → ℕ) (hk : 53 ≤ k) (hodd : k%2=1)
    (composite : ¬ Nat.Prime k) (hsize : k ≤ 3*s+4)
    (hu : ∀ i<s, 1 ≤ u i ∧ u i ≤ k)
    (hmono : ∀ i j, i ≤ j → j < s → u j ≤ u i) (W : WindowDistinct k s u) :
    ∀ i<s, u i+i*2=u 0 := by
  have hs : 17 ≤ s := by omega
  have parity (i : ℕ) (hi : i+1<s) : u i%2 = u (i+1)%2 := by
    have h := W 2 i (by omega) 0 1 (by decide) (by decide) (by decide)
    simp only [point, Nat.add_zero, Nat.add_one_mul] at h
    omega
  let drop (i : ℕ) := u i-u (i+1)
  have triple (i : ℕ) (hi : i+2<s) : drop i % 3 = drop (i+1) % 3 := by
    have h₁ := W 3 i (by omega) 0 1 (by decide) (by decide) (by decide)
    have h₂ := W 3 i (by omega) 1 2 (by decide) (by decide) (by decide)
    have h₃ := W 3 i (by omega) 0 2 (by decide) (by decide) (by decide)
    simp only [point, Nat.add_zero, Nat.add_mul, one_mul] at h₁ h₂ h₃
    exact mod_three (i*k) k _ _ _ (hmono _ _ (by omega) (by omega))
      (hmono _ _ (by omega) hi) h₁ h₂ h₃
  have allThree (i : ℕ) (hi : i+1<s) : drop 0 % 3 = drop i % 3 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (triple i (by omega))
  have evenDrop (i : ℕ) (hi : i+1<s) : drop i%2=0 := by
    have ha := hmono i (i+1) (by omega) hi
    have hb := parity i hi
    dsimp [drop]
    omega
  have same (i : ℕ) (hi : i+1<s) : drop i%6=drop 0%6 := by
    have ha := allThree i hi
    have hb := evenDrop i hi
    have hc := evenDrop 0 (by omega)
    omega

  let r := drop 0%6
  let v (i : ℕ) := u i+i*r
  have vr (i : ℕ) (hi : i+1<s) : v (i+1) ≤ v i ∧ v (i+1)%6=v i%6 := by
    have hd := same i hi
    have hm := hmono i (i+1) (by omega) hi
    have rem := Nat.mod_le (drop i) 6
    change drop i%6 = r at hd
    dsimp [drop] at hd rem
    dsimp [v]
    rw [Nat.succ_mul]
    omega
  have monoV (i j : ℕ) (hij : i≤j) (hj : j<s) : v j ≤ v i := by
    induction j with
    | zero =>
      have he : i=0 := by omega
      subst i
      rfl
    | succ j ih =>
      by_cases eq : i=j+1
      · subst i; rfl
      · exact (vr j hj).1.trans (ih (by omega) (by omega))
  have common (i : ℕ) (hi : i<s) : v i%6=v 0%6 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (vr i hi).2.trans (ih (by omega))
  have bound (i : ℕ) (hi : i<s) : 1≤v i ∧ v i≤k := by
    have h := hu i hi
    have hzero := hu 0 (by omega)
    have le := monoV 0 i (by omega) hi
    simp only [v,Nat.zero_mul,Nat.add_zero] at le ⊢
    omega
  obtain ⟨t,ht,hts,hw,cop⟩ :
      ∃ t, 0<t ∧ t<s ∧ k-1<6*t ∧ Nat.Coprime 6 t := by
    refine ⟨6*((s-2)/6)+1,by omega,by omega,by omega,?_⟩
    rw [Nat.add_comm,Nat.coprime_add_mul_left_right]
    decide
  have equalStep (i : ℕ) (hi : i+t<s) : v i=v (i+t) := by
    have hle := monoV i (i+t) (by omega) hi
    have d6 : 6 ∣ v i-v (i+t) :=
      (Nat.modEq_iff_dvd' hle).mp ((common (i+t) hi).trans (common i (by omega)).symm)
    have add : i*r ≡ (i+t)*r [MOD t] := by
      rw [Nat.add_mul]
      exact Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)
    have step : v i ≡ v (i+t) [MOD t] := (slide W ht hi).add add
    have dt := (Nat.modEq_iff_dvd' hle).mp step.symm
    have d6t := cop.mul_dvd_of_dvd_of_dvd d6 dt
    by_contra hne
    have hh := Nat.le_of_dvd (by omega : 0<v i-v (i+t)) d6t
    have hl := bound i (by omega)
    have hr := bound (i+t) hi
    omega
  have start := equalStep 0 (by omega)
  simp only [Nat.zero_add] at start
  have cv (i : ℕ) (hi : i<s) : v i=v 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hsmall : i≤t
      · have hl := monoV 0 i (by omega) hi
        have hr := monoV i t hsmall hts
        omega
      · have hsum : i-t+t=i := by omega
        have hback := equalStep (i-t) (by omega)
        rw [hsum] at hback
        exact hback.symm.trans (ih (i-t) (by omega) (by omega))
  have allU (i : ℕ) (hi : i<s) : u i+i*r=u 0 := by simpa [v] using cv i hi
  have nr4 : r≠4 := by
    intro eq
    have h := allU (s-1) (by omega)
    rw [eq] at h
    have hf := hu 0 (by omega)
    have hl := hu (s-1) (by omega)
    omega
  have nr0 : r≠0 := by
    intro eq
    let l := k.minFac
    have prime : Nat.Prime l := Nat.minFac_prime (by omega)
    have dl : l ∣ k := Nat.minFac_dvd _
    have sq : l^2 ≤ k := Nat.minFac_sq_le_self (by omega) composite
    have big := prime.two_le
    have ls : l ≤ s := by
      by_contra! h
      nlinarith [Nat.mul_self_le_mul_self (show s+1 ≤ l by omega), (show 4 ≤ s by omega)]
    have pair := W l 0 (by omega) 0 1 (by omega) (by omega) (by decide)
    have h := allU 1 (by omega)
    simp [eq] at h
    simp [point,h,Nat.add_mod,Nat.mod_eq_zero_of_dvd dl] at pair
  have er := evenDrop 0 (by omega)
  have r2 : r=2 := by dsimp [r] at *; omega
  intro i hi
  simpa [r2] using allU i hi

end Maran41

-- Seed41
/- Long singleton runs force a prime-spaced string of marks in
Maran–Reddy–Sharma–Tripathi Conjecture 4.1. The singleton-to-window
argument is adapted from the clean-run proof for Conjecture 4.2. -/

namespace Maran41
open Maran210 MaranLongSide

theorem singleton_seed {p s N b : ℕ} {H : Finset ℕ} (mark : ℕ → ℕ)
    (hp : 53 ≤ p) (composite : ¬ Nat.Prime p) (hodd : p%2=1) (hsize : p ≤ 3*s+4)
    (hend : b+s*p ≤ N) (hit : Hits p N H) 
    (bounds : ∀ i<s, b+i*p < mark i ∧ mark i ≤ b+(i+1)*p)
    (unique : ∀ i<s, ∀ x∈H, b+i*p < x → x ≤ b+(i+1)*p → x=mark i) :
    ∀ i<s, mark i=mark 0+i*(p-2) := by
  let u := fun i => mark i-(b+i*p)
  have hu (i : ℕ) (hi : i<s) : 1≤u i ∧ u i≤p := by
    have h := bounds i hi
    rw [Nat.succ_mul] at h
    dsimp [u]
    omega
  have coord (i : ℕ) (hi : i<s) : mark i=b+point p u i := by
    have h := (bounds i hi).1
    dsimp [point,u]
    omega
  have step (i : ℕ) (hi : i+1<s) : u (i+1) ≤ u i := by
    have h₁ := bounds i (by omega)
    have h₂ := bounds (i+1) hi
    have hN := Nat.mul_le_mul_right p (show (i+1)+1 ≤ s by omega)
    simp only [Nat.succ_mul] at h₁ h₂ hN
    have gap := singleton_adjacent_gap (p:=p) (b:=b+i*p+1)
      (x:=mark i) (y:=mark (i+1)) (by omega) hit (by omega) (by omega) (by omega)
      (fun x hx h₃ h₄ => unique i (by omega) x hx (by omega) (by rw [Nat.succ_mul]; omega))
      (fun x hx h₃ h₄ => unique (i+1) hi x hx (by rw [Nat.succ_mul]; omega)
        (by simp only [Nat.succ_mul]; omega))
    dsimp [u]
    rw [Nat.succ_mul]
    omega
  have anti (i j : ℕ) (hij : i≤j) (hj : j<s) : u j ≤ u i := by
    induction j with
    | zero =>
      have h : i=0 := by omega
      subst i
      rfl
    | succ j ih =>
      by_cases he : i=j+1
      · subst i; rfl
      · exact (step j hj).trans (ih (by omega) (by omega))
  have W : WindowDistinct p s u := by
    intro t i hitIndex j k hj hk hjk eq
    have ht : 0 < t := by omega
    have hend' := Nat.mul_le_mul_right p hitIndex
    rw [Nat.add_mul] at hend'
    have win := singleton_window (p:=p) (t:=t) (b:=b+i*p+1) (by omega) ht
      (by omega) (by omega) hit (fun n => mark (i+n))
      (by
        intro n hn
        have h := (bounds (i+n) (by omega)).1
        rw [Nat.add_mul] at h
        omega)
      (by
        intro n hn x hx h₁ h₂
        apply unique (i+n) (by omega) x hx
        · rw [Nat.add_mul]; omega
        · rw [Nat.succ_mul, Nat.add_mul]; omega)
    have translated : mark (i+j)%t=mark (i+k)%t := by
      rw [coord _ (by omega), coord _ (by omega)]
      exact Nat.ModEq.rfl.add (show point p u (i+j) ≡ point p u (i+k) [MOD t] from eq)
    have hindices : (⟨j,hj⟩ : Fin t) = ⟨k,hk⟩ := win.1 (Fin.ext translated)
    exact hjk (congrArg Fin.val hindices)
  have slope := common_slope u hp hodd composite hsize hu anti W
  intro i hi
  have c0 := coord 0 (by omega)
  have ci := coord i hi
  have sl := slope i hi
  have split : i*(p-2)+i*2=i*p := by
    rw [← Nat.mul_add]; congr 1; omega
  simp only [point,Nat.zero_mul,Nat.zero_add] at c0 ci
  omega

/-- A run of floor(p/3) consecutive marks of common difference p. -/
theorem exists_seed_41 {p : ℕ} {H : Finset ℕ} (hp : Nat.Prime p)
    (h53 : 53 ≤ p) (composite : ¬ Nat.Prime (p+2))
    (hcard : H.card=p+1) (hit : Hits (p+2) ((p+1)*p+3) H) :
    ∃ f, 1≤f ∧ f+(p/3-1)*p ≤ (p+1)*p+3 ∧ ∀ i<p/3, f+i*p ∈ H := by
  have lengthEq : (p-1)*(p+2)+5=(p+1)*p+3 := by
    cases p with
    | zero => omega
    | succ p => simp only [Nat.succ_sub_one]; ring
  have hnot : ¬3∣p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  obtain ⟨B⟩ := Maran41.exists_surplusRows (p:=p+2) (r:=p-1) (by omega)
    (by omega : H.card=p-1+2) (lengthEq.symm ▸ hit)
  obtain ⟨b,hb,_,unique⟩ := B.clean_run (p/3) (by omega)
  have hend := Nat.mul_le_mul_right (p+2) hb
  rw [Nat.add_mul] at hend
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have bounds (i : ℕ) (hi : i<p/3) : b*(p+2)+i*(p+2) < B.mark (b+i) ∧
      B.mark (b+i) ≤ b*(p+2)+(i+1)*(p+2) := by
    have hlo := B.mark_lo (b+i) (by omega)
    have hup := B.mark_hi (b+i) (by omega)
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using And.intro hlo hup
  have localSeed := singleton_seed (p:=p+2) (b:=b*(p+2)) (s:=p/3)
    (fun i => B.mark (b+i)) (by omega) composite (by omega) (by omega) (by omega)
    hit bounds (by
      intro i hi x hx hlo hup
      apply unique i hi x hx
      · simpa only [Nat.add_mul] using hlo
      · simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using hup)
  simp only [Nat.add_zero, Nat.add_sub_cancel] at localSeed
  have coord (i : ℕ) (hi : i<p/3) : B.mark (b+i) = B.mark b+i*p := localSeed i hi
  have hlo := B.mark_lo b (by omega)
  have last := B.mark_hi (b+(p/3-1)) (by omega)
  have cap := Nat.mul_le_mul_right (p+2) (show b+(p/3-1)+1 ≤ p-1 by omega)
  rw [coord _ (by omega)] at last
  refine ⟨B.mark b,by omega,by omega,?_⟩
  intro i hi
  rw [← coord i hi]
  exact B.mark_mem _ (by omega)

end Maran41

-- Propagation
/- Propagation from a constant side in Maran, Reddy, Sharma and Tripathi,
Remark 2.10. A missing position would require two offsets to meet all the
forward progressions through that position. -/

namespace Maran210

private lemma polynomial_lt_pow (n : ℕ) (hn : 22 ≤ n) :
    (n + 1) * (2 * n * (2 * n + 1)^2) < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2))
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    nlinarith only [Nat.zero_le t, Nat.zero_le (t^2), Nat.zero_le (t^3), Nat.zero_le (t^4)]

/-- A numerical bound for the least common multiple of the eligible steps. -/
theorem cubic_lt_lcmUpto (n : ℕ) (hn : 11 ≤ n) : 2*n*(2*n+1)^2 < Nat.lcmUpto n := by
  by_cases hlarge : 22 ≤ n
  · have h := lt_of_lt_of_le (polynomial_lt_pow n hlarge) (Chebyshev.two_pow_le_mul_lcmUpto n)
    exact Nat.lt_of_mul_lt_mul_left h
  · interval_cases n <;> decide

/-- No two offsets of the indicated sizes can meet all forward rays from a missing point. -/
theorem no_two_offsets {n u v : ℕ} (hn : 11 ≤ n) (hu : u ≤ 2*n) (hv : v ≤ (2*n+1)^2)
    (covered : ∀ d, 1 ≤ d → d ≤ n → (0 < u ∧ d ∣ u) ∨ (0 < v ∧ d ∣ v)) : False := by
  let U := max u 1
  let V := max v 1
  have hdiv : Nat.lcmUpto n ∣ U*V := by
    apply Finset.lcm_dvd
    intro d hd
    obtain ⟨hd1, hdn⟩ := Finset.mem_Icc.mp hd
    rcases covered d hd1 hdn with ⟨hpos, hdu⟩ | ⟨hpos, hdv⟩
    · simpa [U, max_eq_left (show 1 ≤ u by omega)] using dvd_mul_of_dvd_left hdu V
    · simpa [V, max_eq_left (show 1 ≤ v by omega)] using dvd_mul_of_dvd_right hdv U
  have hU : 0 < U := lt_of_lt_of_le Nat.zero_lt_one (le_max_right u 1)
  have hV : 0 < V := lt_of_lt_of_le Nat.zero_lt_one (le_max_right v 1)
  have hUb : U ≤ 2*n := max_le hu (by omega)
  have hVb : V ≤ (2*n+1)^2 := max_le hv (by nlinarith)
  have := (Nat.le_of_dvd (Nat.mul_pos hU hV) hdiv).trans (Nat.mul_le_mul hUb hVb)
  exact (not_lt_of_ge this) (cubic_lt_lcmUpto n hn)

/-- A prime-length ray contains the starting residue only at its starting point. -/
lemma ray_changes_residue {p x i d : ℕ} (hp : Nat.Prime p) (hi : 0 < i) (hip : i < p)
    (hd : 0 < d) (hdp : d < p) : (x+i*d)%p ≠ x%p := by
  intro he
  have he' : x + i*d ≡ x + 0 [MOD p] := by simpa only [Nat.add_zero, Nat.ModEq] using he
  have hdiv : p ∣ i*d := Nat.modEq_zero_iff_dvd.mp (he'.add_left_cancel' x)
  rcases hp.dvd_mul.mp hdiv with h | h
  · exact (Nat.not_le_of_lt hip) (Nat.le_of_dvd hi h)
  · exact (Nat.not_le_of_lt hdp) (Nat.le_of_dvd hd h)

/-- For odd primes at least 23, a position with all forward rays covered must itself
be a hole if only the two specified off-residue holes can lie to its right. -/
theorem must_contain_of_two_offsets {H : Set ℕ} {p n x u v : ℕ}
    (hp : Nat.Prime p) (hlen : p = 2*n+1) (h23 : 23 ≤ p)
    (hu : u ≤ p-1) (hv : v ≤ p^2)
    (rays : ∀ d, 1 ≤ d → d ≤ n → ∃ i < p, x+i*d ∈ H)
    (right : ∀ y ∈ H, x < y → y%p ≠ x%p → y = x+u ∨ y = x+v) : x ∈ H := by
  by_contra hmiss
  apply no_two_offsets (n := n) (u := u) (v := v) (by omega) (by omega) (by simpa [hlen] using hv)
  intro d hd hdn
  obtain ⟨i, hip, hy⟩ := rays d hd hdn
  have hi : 0 < i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hy
    exact hmiss (by simpa using hy)
  have hmul : 0 < i*d := Nat.mul_pos hi hd
  have hoff := right (x+i*d) hy (by omega) (ray_changes_residue hp hi hip hd (by omega))
  have hdvd : d ∣ i*d := dvd_mul_left d i
  rcases hoff with h | h
  · have he : i*d = u := by omega
    exact Or.inl ⟨he ▸ hmul, he ▸ hdvd⟩
  · have he : i*d = v := by omega
    exact Or.inr ⟨he ▸ hmul, he ▸ hdvd⟩

/-- Interval form: the global hitting-set hypothesis provides all forward rays when the
missing position is on the short side of the anchor. -/
theorem must_contain_of_interval {H : Set ℕ} {p n x u v : ℕ}
    (hp : Nat.Prime p) (hlen : p = 2*n+1) (h23 : 23 ≤ p)
    (hx : 1 ≤ x) (hleft : x ≤ p*n) (hu : u ≤ p-1) (hv : v ≤ p^2)
    (hits : ∀ a d : ℕ, 1 ≤ a → 1 ≤ d → a+(p-1)*d ≤ p*(p-1)+1 →
      ∃ i < p, a+i*d ∈ H)
    (right : ∀ y ∈ H, x < y → y%p ≠ x%p → y = x+u ∨ y = x+v) : x ∈ H := by
  apply must_contain_of_two_offsets hp hlen h23 hu hv _ right
  intro d hd hdn
  apply hits x d hx hd
  have hstep : (p-1)*d ≤ (p-1)*n := Nat.mul_le_mul_left _ hdn
  have he : p-1 = 2*n := by omega
  rw [he] at *
  nlinarith [hleft, hstep]

end Maran210

-- ThreeOffsets
/- Three-offset obstruction for the propagation step in Conjecture 4.2. -/

namespace Maran210.ThreeOffsets

def Fits (k d z : ℕ) : Prop := 0 < z ∧ d ∣ z ∧ z ≤ k*d

abbrev Group := ℕ × ℕ

private def addStep (g : Group) (k d : ℕ) : Group := (g.1.lcm d, min g.2 (k*d))

private def holds (g : Group) (z : ℕ) : Prop := 0 < z ∧ g.1 ∣ z ∧ z ≤ g.2

private theorem holds_add {g : Group} {z k d : ℕ} (h : holds g z) (hd : Fits k d z) :
    holds (addStep g k d) z := ⟨h.1, Nat.lcm_dvd h.2.1 hd.2.1, le_min h.2.2 hd.2.2⟩

private theorem possible {g : Group} {z : ℕ} (h : holds g z) : g.1 ≤ g.2 :=
  (Nat.le_of_dvd h.1 h.2.1).trans h.2.2

private def allocate (k : ℕ) : List ℕ → Group → Group → Group → Bool
  | [], _, _, _ => true
  | d::ds, a, b, c =>
    let a' := addStep a k d
    let b' := addStep b k d
    let c' := addStep c k d
    (decide (a'.1 ≤ a'.2) && allocate k ds a' b c) ||
    (decide (b'.1 ≤ b'.2) && allocate k ds a b' c) ||
    (decide (c'.1 ≤ c'.2) && allocate k ds a b c')

private theorem allocate_of_witnesses {k u v w : ℕ} (ds : List ℕ) {a b c : Group}
    (ha : holds a u) (hb : holds b v) (hc : holds c w)
    (cover : ∀ d ∈ ds, Fits k d u ∨ Fits k d v ∨ Fits k d w) :
    allocate k ds a b c = true := by
  induction ds generalizing a b c with
  | nil => rfl
  | cons d ds ih =>
    have rest : ∀ e ∈ ds, Fits k e u ∨ Fits k e v ∨ Fits k e w :=
      fun e he ↦ cover e (by simp [he])
    rcases cover d (by simp) with h | h | h
    · have ha' := holds_add ha h
      simp [allocate, possible ha', ih ha' hb hc rest]
    · have hb' := holds_add hb h
      simp [allocate, possible hb', ih ha hb' hc rest]
    · have hc' := holds_add hc h
      simp [allocate, possible hc', ih ha hb hc' rest]

private def steps : List ℕ := [3,5,7,8,9,10,11,12,13]

private lemma no_allocation : allocate 55 steps (1,55) (1,55*13) (1,55*13) = false := by decide

private def clip (z M : ℕ) := max 1 (min z M)

private lemma clip_holds (z M : ℕ) (hM : 1 ≤ M) : holds (1,M) (clip z M) :=
  ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), one_dvd _, max_le hM (min_le_right _ _)⟩

private lemma fits_clip {k d z M K : ℕ} (h : Fits k d z) (hz : z ≤ M) (hk : k ≤ K) :
    Fits K d (clip z M) := by
  have hpos : 1 ≤ z := h.1
  have he : clip z M = z := by simp only [clip, min_eq_left hz, max_eq_right hpos]
  rw [he]
  exact ⟨h.1, h.2.1, h.2.2.trans (Nat.mul_le_mul_right d hk)⟩

/-- For step multipliers up to 55, nine short steps already exclude three offsets. -/
theorem short_obstruction {k u v w : ℕ} (hk : k ≤ 55) (hu : u ≤ k)
    (cover : ∀ d, 1 ≤ d → d ≤ 13 → Fits k d u ∨ Fits k d v ∨ Fits k d w) : False := by
  have hf : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 13 := by decide
  have h := allocate_of_witnesses (k := 55) steps (clip_holds u 55 (by decide))
    (clip_holds v (55*13) (by decide)) (clip_holds w (55*13) (by decide)) (by
      intro d hd
      obtain ⟨hd0, hd1⟩ := hf d hd
      have hbound : k*d ≤ 55*13 := Nat.mul_le_mul hk hd1
      rcases cover d hd0 hd1 with h | h | h
      · exact Or.inl (fits_clip h (hu.trans hk) hk)
      · exact Or.inr (Or.inl (fits_clip h (h.2.2.trans hbound) hk))
      · exact Or.inr (Or.inr (fits_clip h (h.2.2.trans hbound) hk)))
  rw [no_allocation] at h
  contradiction

private lemma exp_bound (n : ℕ) (hn : 41 ≤ n) :
    (n+1)*((3*n+1)^3*n^2) < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2))
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    nlinarith only [Nat.zero_le t, Nat.zero_le (t^2), Nat.zero_le (t^3), Nat.zero_le (t^4),
      Nat.zero_le (t^5), Nat.zero_le (t^6)]

theorem product_lt_lcm (s : ℕ) (hs : 19 ≤ s) : (3*s+1)^3*s^2 < Nat.lcmUpto s := by
  by_cases h : 41 ≤ s
  · exact Nat.lt_of_mul_lt_mul_left ((exp_bound s h).trans_le (Chebyshev.two_pow_le_mul_lcmUpto s))
  · interval_cases s <;> decide

/-- No triple can meet every test ray from a run of at least `p/3` full blocks, for p≥41. -/
theorem no_three_offset_rays {p s u v w : ℕ} (hp : 41 ≤ p) (hs : p/3 ≤ s)
    (hu : u ≤ p-1) (coverage : ∀ d, 1 ≤ d → d ≤ s →
      Fits (p-1) d u ∨ Fits (p-1) d v ∨ Fits (p-1) d w) : False := by
  by_cases small : p ≤ 56
  · apply short_obstruction (k := p-1) (u := u) (v := v) (w := w) (by omega) hu
    exact fun d hd0 hd1 ↦ coverage d hd0 (by omega)
  have hs19 : 19 ≤ s := by omega
  let k := 3*s+1
  have hk : p-1 ≤ k := by dsimp [k]; omega
  let U := clip u k
  let V := clip v (k*s)
  let W := clip w (k*s)
  have hU := clip_holds u k (by dsimp [k]; omega)
  have hV := clip_holds v (k*s) (by dsimp [k]; nlinarith)
  have hW := clip_holds w (k*s) (by dsimp [k]; nlinarith)
  have hdiv : Nat.lcmUpto s ∣ U*V*W := by
    apply Finset.lcm_dvd
    intro d hd
    obtain ⟨hd0,hds⟩ := Finset.mem_Icc.mp hd
    have hcap : (p-1)*d ≤ k*s := Nat.mul_le_mul hk hds
    rcases coverage d hd0 hds with h | h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (fits_clip h (hu.trans hk) hk).2.1 V) W
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (fits_clip h (h.2.2.trans hcap) hk).2.1 U) W
    · exact dvd_mul_of_dvd_right (fits_clip h (h.2.2.trans hcap) hk).2.1 (U*V)
  have hle : U*V*W ≤ k*(k*s)*(k*s) := Nat.mul_le_mul (Nat.mul_le_mul hU.2.2 hV.2.2) hW.2.2
  have hLCM := (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hU.1 hV.1) hW.1) hdiv).trans hle
  have he : k*(k*s)*(k*s) = (3*s+1)^3*s^2 := by dsimp [k]; ring
  rw [he] at hLCM
  exact (not_lt_of_ge hLCM) (product_lt_lcm s hs19)

end Maran210.ThreeOffsets

-- Corridor41
/- A shifted progression of length p+2 contains a missing site as its
only member of the specified residue class. -/

namespace Maran41

open Finset Maran210 Maran210.ThreeOffsets

def distance (x y : ℕ) := (x-y)+(y-x)

/-- Necessary distance conditions if four marks hit all the shifted tests. -/
def Obstruction (p : ℕ) : Prop :=
  ∀ u v w t : ℕ, u ≤ p+1 →
    (∀ d, 1 ≤ d → d ≤ p/3 →
      Fits (p-1) d u ∨ Fits (p-1) d v ∨ Fits (p-1) d w ∨ t=d ∨ t=2*d) → False

structure RowMarks (p r : ℕ) (H : Finset ℕ) where
  mark : ℕ → ℕ
  row : ∀ i, i*(p+2)+1 ≤ mark i ∧ mark i ≤ (i+1)*(p+2)
  prefer : ∀ i < p-1, (∃ y ∈ H, i*(p+2)<y ∧ y≤(i+1)*(p+2) ∧ y%p=r) → mark i%p=r
  extra₁ : ℕ
  extra₂ : ℕ
  covers : ∀ y ∈ H, y=extra₁ ∨ y=extra₂ ∨ ∃ j < p-1, y=mark j

theorem choose_row_marks {p : ℕ} (hp : 3<p) (r : ℕ) {H : Finset ℕ}
    (hcard : H.card=p+1) (hit : Hits (p+2) ((p+1)*p+3) H) :
    Nonempty (RowMarks p r H) := by
  classical
  let k := p+2
  have board : (p-1)*k+5=(p+1)*p+3 := by
    have h : p-1+1=p := by omega
    dsimp [k]; nlinarith [congrArg (·*p) h]
  have chooseRow (i : ℕ) : ∃ y, (i*k<y ∧ y≤(i+1)*k) ∧ (i<p-1 → y∈H) ∧
      ((∃ z∈H, i*k<z ∧ z≤(i+1)*k ∧ z%p=r) → y%p=r) := by
    by_cases good : ∃ z∈H, i*k<z ∧ z≤(i+1)*k ∧ z%p=r
    · obtain ⟨z,hz,lo,hi,hr⟩ := good
      exact ⟨z,⟨lo,hi⟩,fun _ => hz,fun _ => hr⟩
    · by_cases hi : i<p-1
      · have cap := Nat.mul_le_mul_right k (show i+1≤p-1 by omega)
        obtain ⟨j,hj,hm⟩ := hit (i*k+1) 1 (by omega) (by decide) (by
          change i*k+1+(k-1)*1 ≤ _
          rw [Nat.succ_mul] at cap; dsimp [k] at *; omega)
        refine ⟨_,⟨by omega,?_⟩,fun _ => hm,fun contra => (good contra).elim⟩
        rw [Nat.succ_mul]; change j<k at hj; omega
      · exact ⟨i*k+1,⟨by omega, by rw [Nat.succ_mul]; dsimp [k]; omega⟩,
          fun contra => (hi contra).elim, fun contra => (good contra).elim⟩
  choose f hf using chooseRow
  have inj : Function.Injective f := by
    have increasing : StrictMono f := by
      intro i j hij
      exact ((hf i).1.2.trans (Nat.mul_le_mul_right k (show i+1≤j by omega))).trans_lt (hf j).1.1
    exact increasing.injective
  let S := (range (p-1)).image f
  have sub : S ⊆ H := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (hf i).2.1 (mem_range.mp hi)
  have cardS : S.card=p-1 := by simp [S, card_image_of_injective _ inj]
  have cardE : (H \ S).card=2 := by rw [card_sdiff_of_subset sub,hcard,cardS]; omega
  obtain ⟨u,v,_,he⟩ := card_eq_two.mp cardE
  refine ⟨⟨f,fun i => (hf i).1,fun i _ => (hf i).2.2,u,v,?_⟩⟩
  intro y hy
  by_cases hs : y∈S
  · obtain ⟨i,hi,eq⟩ := mem_image.mp hs
    exact Or.inr (Or.inr ⟨i,mem_range.mp hi,eq.symm⟩)
  · have h : y∈ H \ S := mem_sdiff.mpr ⟨hy,hs⟩
    rw [he] at h
    have h' : y=u ∨ y=v := by simpa using h
    exact h'.elim Or.inl (fun e => Or.inr (Or.inl e))

private theorem in_row {x k : ℕ} (hx : 0<x) (hk : 0<k) :
    ((x-1)/k)*k < x ∧ x ≤ ((x-1)/k+1)*k := by
  have h := Nat.mod_add_div (x-1) k
  have ht := Nat.mod_lt (x-1) hk
  rw [Nat.succ_mul,Nat.mul_comm ((x-1)/k) k]
  omega

private theorem witness_in_row {lo T p : ℕ} (h : lo≤T) (hp : 0<p) :
    ∃ y, lo≤y ∧ y<lo+p ∧ y≤T ∧ y%p=T%p := by
  let u := (T-lo)%p
  refine ⟨lo+u,by omega,?_,?_,?_⟩
  · dsimp [u]; have := Nat.mod_lt (T-lo) hp; omega
  · dsimp [u]; have := Nat.mod_le (T-lo) p; omega
  · have eq : lo+(T-lo)=T := by omega
    change (lo+(T-lo)%p)%p=T%p
    rw [Nat.add_mod_mod,eq]

/-- Extends a fully occupied corridor leftwards by its nearest missing position. -/
theorem extend_left {p x T : ℕ} {H : Finset ℕ} (hp : p.Prime) (h53 : 53≤p)
    (obs : Obstruction p) (hx : p+1≤x) (cap : T≤(p+1)*p+3)
    (room : x+(p/3)*p≤T) (hT : T%p=x%p)
    (known : ∀ y, x<y → y≤T → y%p=x%p → y∈H)
    (marks : RowMarks p (x%p) H) (hit : Hits (p+2) ((p+1)*p+3) H) : x∈H := by
  classical
  let k := p+2
  let i := (x-1)/k
  have rowX : i*k<x ∧ x≤(i+1)*k := in_row (by omega) (by dsimp [k]; omega)
  let f := marks.mark
  have row (j : ℕ) : j*k<f j ∧ f j≤(j+1)*k := marks.row j
  have own : distance x (f i) ≤ p+1 := by
    have hr := row i
    rw [Nat.succ_mul] at rowX hr
    dsimp [distance,k] at *; omega
  by_contra hxmiss
  apply obs (distance x (f i)) (distance x marks.extra₁) (distance x marks.extra₂)
    (distance x (f (i-1))) own
  intro d hd hs
  have lower : 2*d<x := by omega
  have upper : x+(p-1)*d≤T := by
    have h := Nat.mul_le_mul (show p-1≤p by omega) hs
    rw [Nat.mul_comm (p/3) p] at room
    omega
  obtain ⟨j,hj,hm⟩ := hit (x-2*d) d (by omega) hd (by
    have split : (p+2-1)*d=(p-1)*d+2*d := by
      rw [←Nat.add_mul]; congr 1; omega
    omega)
  let y := x-2*d+j*d
  change y∈H at hm
  have hne : y≠x := fun e => hxmiss (e ▸ hm)
  have dir : (∃ l, 1≤l ∧ l≤2 ∧ y+l*d=x) ∨
      (∃ l, 1≤l ∧ l<p ∧ x+l*d=y) := by
    by_cases h : j≤2
    · left
      refine ⟨2-j,?_,by omega,?_⟩
      · by_contra! he
        have eq : j=2 := by omega
        apply hne; dsimp [y]; rw [eq]; omega
      · have eq : (2-j+j)*d=2*d := by congr 1; omega
        rw [Nat.add_mul] at eq; dsimp [y]; omega
    · right
      refine ⟨j-2,by omega,by omega,?_⟩
      have eq : (j-2+2)*d=j*d := by congr 1; omega
      rw [Nat.add_mul] at eq; dsimp [y]; omega
  have hres : y%p≠x%p := by
    rcases dir with ⟨l,hl,hh,e⟩ | ⟨l,hl,hh,e⟩
    · rw [←e]; exact (ray_changes_residue hp hl (by omega) hd (by omega)).symm
    · rw [←e]; exact ray_changes_residue hp hl hh hd (by omega)
  have ylo : x≤y+2*d := by dsimp [y]; omega
  have yhi : y≤T := by
    have co : j≤p+1 := by omega
    have h := Nat.mul_le_mul_right d co
    have eq : (p+1)*d=(p-1)*d+2*d := by rw [←Nat.add_mul]; congr 1; omega
    dsimp [y]; omega
  have fits : Fits (p-1) d (distance x y) := by
    obtain ⟨l,hl,hh,hdir⟩ : ∃ l, 1≤l ∧ l<p ∧ (y+l*d=x ∨ x+l*d=y) := by
      rcases dir with ⟨l,hl,hh,e⟩ | ⟨l,hl,hh,e⟩
      · exact ⟨l,hl,by omega,Or.inl e⟩
      · exact ⟨l,hl,hh,Or.inr e⟩
    have eq : distance x y=l*d := by
      dsimp [distance]; rcases hdir with h|h <;> omega
    exact eq ▸ ⟨Nat.mul_pos hl hd, dvd_mul_left d l, Nat.mul_le_mul_right d (by omega)⟩
  rcases marks.covers y hm with e | e | ⟨j',hj',e⟩
  · exact Or.inr (Or.inl (e ▸ fits))
  · exact Or.inr (Or.inr (Or.inl (e ▸ fits)))
  · change y=f j' at e
    have hr := row j'
    by_cases eq : j'=i
    · exact Or.inl ((e.trans (congrArg f eq)) ▸ fits)
    by_cases left : j' < i
    · have near : j'=i-1 := by
        by_contra! far
        have h := Nat.mul_le_mul_right k (show j'+1+1 ≤ i by omega)
        rw [Nat.succ_mul] at h
        dsimp [k] at *; omega
      have h := Nat.mul_le_mul_right k (show j'+1 ≤ i by omega)
      have lt : y<x := by omega
      have abs : distance x y=d ∨ distance x y=2*d := by
        rcases dir with ⟨l,hl,hh,he⟩ | ⟨l,hl,hh,he⟩
        · have two : l=1 ∨ l=2 := by omega
          rcases two with one | two
          · left
            rw [one,Nat.one_mul] at he
            dsimp [distance]; omega
          · right
            rw [two] at he
            dsimp [distance]; omega
        · omega
      exact Or.inr (Or.inr (Or.inr ((e.trans (congrArg f near)) ▸ abs)))
    · have ix : (i+1)*k≤j'*k := Nat.mul_le_mul_right k (by omega)
      have hlow : j'*k+1≤T := by omega
      obtain ⟨z,hzlo,hzhi,hzt,hzm⟩ := witness_in_row hlow hp.pos
      have hzH := known z (by omega) hzt (hzm.trans hT)
      have hrow : z≤(j'+1)*k := by rw [Nat.succ_mul]; dsimp [k] at *; omega
      have same := marks.prefer j' hj' ⟨z,hzH,by change j'*k<z; omega,hrow,hzm.trans hT⟩
      exact (hres (by rw [e]; exact same)).elim

end Maran41

-- FourOffsets
/- Four-offset obstruction for propagating the interior of a residue class
in Conjecture 4.1 of Maran, Reddy, Sharma and Tripathi. The fourth offset
can meet a ray only at one of the two positions preceding its center.

The three-group allocation test and its proof follow `ThreeOffsets.lean`.
-/

namespace Maran41

open Maran210.ThreeOffsets (Fits)

abbrev Away (d t : ℕ) := t = d ∨ t = 2*d

private abbrev Group := ℕ × ℕ

private def assign (g : Group) (d : ℕ) : Group := (g.1.lcm d, min g.2 (73*d))

private def holds (g : Group) (z : ℕ) : Prop := 0 < z ∧ g.1 ∣ z ∧ z ≤ g.2

private lemma holds_assign {g : Group} {d z : ℕ} (h : holds g z) (hd : Fits 73 d z) :
    holds (assign g d) z := ⟨h.1,Nat.lcm_dvd h.2.1 hd.2.1,le_min h.2.2 hd.2.2⟩

private lemma possible {g : Group} {z : ℕ} (h : holds g z) : g.1 ≤ g.2 :=
  (Nat.le_of_dvd h.1 h.2.1).trans h.2.2

private def allocate : List ℕ → Group → Group → Group → Bool
  | [], _, _, _ => true
  | d::ds, a, b, c =>
    let a' := assign a d
    let b' := assign b d
    let c' := assign c d
    (decide (a'.1 ≤ a'.2) && allocate ds a' b c) ||
    (decide (b'.1 ≤ b'.2) && allocate ds a b' c) ||
    (decide (c'.1 ≤ c'.2) && allocate ds a b c')

private theorem allocated {u v w : ℕ} (ds : List ℕ) {a b c : Group}
    (ha : holds a u) (hb : holds b v) (hc : holds c w)
    (cover : ∀ d ∈ ds, Fits 73 d u ∨ Fits 73 d v ∨ Fits 73 d w) :
    allocate ds a b c = true := by
  induction ds generalizing a b c with
  | nil => rfl
  | cons d ds ih =>
    have rest : ∀ e ∈ ds, Fits 73 e u ∨ Fits 73 e v ∨ Fits 73 e w :=
      fun e he ↦ cover e (by simp [he])
    rcases cover d (by simp) with h | h | h
    · have ha' := holds_assign ha h
      simp [allocate,possible ha',ih ha' hb hc rest]
    · have hb' := holds_assign hb h
      simp [allocate,possible hb',ih ha hb' hc rest]
    · have hc' := holds_assign hc h
      simp [allocate,possible hc',ih ha hb hc' rest]

private def steps := [17,16,15,13,11,10,9,7,3,2]

private def remaining (t : ℕ) := steps.filter fun d => decide (¬Away d t)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma check : ∀ t : Fin 35,
    allocate (remaining t) (1,75) (1,73*17) (1,73*17) = false := by decide

private def clip (z M : ℕ) := max 1 (min z M)

private lemma clip_holds (z M : ℕ) (hM : 1 ≤ M) : holds (1,M) (clip z M) :=
  ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),one_dvd _,max_le hM (min_le_right _ _)⟩

private lemma clip_eq {z M : ℕ} (hz : 0 < z) (hM : z ≤ M) : clip z M = z :=
  (congrArg (max 1) (min_eq_left hM)).trans (max_eq_right hz)

private lemma fits_clip {k K d z M : ℕ} (hf : Fits k d z) (hM : z ≤ M) (hk : k ≤ K) :
    Fits K d (clip z M) := by
  rw [clip_eq hf.1 hM]
  exact ⟨hf.1,hf.2.1,hf.2.2.trans (Nat.mul_le_mul_right d hk)⟩

/-- One bounded allocation calculation excludes all sizes 53 through 74. -/
theorem short_four {k u v w t : ℕ} (hk : k ≤ 73) (hu : u ≤ 75)
    (cov : ∀ d, 1 ≤ d → d ≤ 17 → Fits k d u ∨ Fits k d v ∨ Fits k d w ∨ Away d t) : False := by
  let t' : Fin 35 := ⟨if t ≤ 34 then t else 0,by split <;> omega⟩
  have bounds : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 17 := by decide
  have h := allocated (remaining t') (clip_holds u 75 (by decide))
    (clip_holds v (73*17) (by decide)) (clip_holds w (73*17) (by decide)) (by
      intro d hd
      obtain ⟨hin,haway⟩ := List.mem_filter.mp hd
      have hnot : ¬Away d t'.val := of_decide_eq_true haway
      obtain ⟨hd1,hd17⟩ := bounds d hin
      have hmax : k*d ≤ 73*17 := Nat.mul_le_mul hk hd17
      rcases cov d hd1 hd17 with h | h | h | h
      · exact Or.inl (fits_clip h hu hk)
      · exact Or.inr (Or.inl (fits_clip h (h.2.2.trans hmax) hk))
      · exact Or.inr (Or.inr (fits_clip h (h.2.2.trans hmax) hk))
      · have ht : t ≤ 34 := by rcases h with h|h <;> omega
        have he : t'.val = t := by simp [t',ht]
        exact (hnot (he ▸ h)).elim)
  rw [check t'] at h
  contradiction

private def P (s : ℕ) := (3*s+3)*(2*s)*((3*s+1)*s)^2

private lemma exponential (s : ℕ) (hs : 45 ≤ s) : (s+1)*P s < 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    unfold P
    nlinarith only [Nat.zero_le j,Nat.zero_le (j^2),Nat.zero_le (j^3),Nat.zero_le (j^4),
      Nat.zero_le (j^5),Nat.zero_le (j^6),Nat.zero_le (j^7)]

theorem product_lt_lcm (s : ℕ) (hs : 25 ≤ s) : (3*s+3)*(2*s)*((3*s+1)*s)^2 < Nat.lcmUpto s := by
  by_cases h : 45 ≤ s
  · exact Nat.lt_of_mul_lt_mul_left ((exponential s h).trans_le (Chebyshev.two_pow_le_mul_lcmUpto s))
  · interval_cases s <;> decide

/-- Among four offsets one is short and one can hit only at distance `d` or `2*d`.
Those offsets cannot account for all steps up to `s` if `53 ≤ p` and `p/3 ≤ s`. -/
theorem no_four_offset_rays {p s u v w t : ℕ} (hp : 53 ≤ p) (hs : p/3 ≤ s) (hu : u ≤ p+1)
    (cover : ∀ d, 1 ≤ d → d ≤ s →
      Fits (p-1) d u ∨ Fits (p-1) d v ∨ Fits (p-1) d w ∨ Away d t) : False := by
  by_cases hsmall : p ≤ 74
  · exact short_four (k := p-1) (u := u) (v := v) (w := w) (t := t) (by omega) (by omega)
      (fun d hd0 hd1 => cover d hd0 (by omega))
  have hs25 : 25 ≤ s := by omega
  let k := 3*s+1
  have hk : p-1 ≤ k := by dsimp [k]; omega
  let U := clip u (3*s+3)
  let V := clip v (k*s)
  let W := clip w (k*s)
  let T := clip t (2*s)
  have hU := clip_holds u (3*s+3) (by omega)
  have hV := clip_holds v (k*s) (by dsimp [k]; nlinarith)
  have hW := clip_holds w (k*s) (by dsimp [k]; nlinarith)
  have hT := clip_holds t (2*s) (by omega)
  have hdvd : Nat.lcmUpto s ∣ U*V*W*T := by
    apply Finset.lcm_dvd
    intro d hd
    obtain ⟨hd1,hds⟩ := Finset.mem_Icc.mp hd
    have hmax : (p-1)*d ≤ k*s := Nat.mul_le_mul hk hds
    rcases cover d hd1 hds with h | h | h | h
    · have hdU : d ∣ U := (fits_clip h (show u ≤ 3*s+3 by omega) hk).2.1
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdU V) W) T
    · have hdV : d ∣ V := (fits_clip h (h.2.2.trans hmax) hk).2.1
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdV U) W) T
    · have hdW : d ∣ W := (fits_clip h (h.2.2.trans hmax) hk).2.1
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdW (U*V)) T
    · have hpos : 0 < t := by rcases h with h|h <;> omega
      have hcap : t ≤ 2*s := by rcases h with h|h <;> omega
      have hdT : d ∣ T := by
        change d ∣ clip t (2*s)
        rw [clip_eq hpos hcap]
        rcases h with e|e
        · exact e ▸ dvd_rfl
        · rw [e]; exact dvd_mul_left _ _
      exact dvd_mul_of_dvd_right hdT (U*V*W)
  have hbound : U*V*W*T ≤ (3*s+3)*(k*s)*(k*s)*(2*s) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hU.2.2 hV.2.2) hW.2.2) hT.2.2
  have l := (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hU.1 hV.1) hW.1) hT.1) hdvd).trans hbound
  have e : (3*s+3)*(k*s)*(k*s)*(2*s) = (3*s+3)*(2*s)*((3*s+1)*s)^2 := by dsimp [k]; ring
  rw [e] at l
  exact (not_lt_of_ge l) (product_lt_lcm s hs25)

end Maran41

-- Column41
/- Propagation from a gap-p run, including reflection of the board. -/

namespace Maran41

open Finset Maran210

private theorem obstruct {p : ℕ} (hp : 53 ≤ p) : Obstruction p := by
  intro u v w t hu hc
  exact no_four_offset_rays hp le_rfl hu hc

private theorem left_of_seed {p f : ℕ} {H : Finset ℕ} (hp : p.Prime) (h53 : 53 ≤ p)
    (hcard : H.card = p+1) (hit : Hits (p+2) ((p+1)*p+3) H)
    (seed : ∀ j < p/3, f+j*p ∈ H) (cap : f+(p/3-1)*p ≤ (p+1)*p+3) :
    ∀ x, p+1 ≤ x → x ≤ f+(p/3-1)*p → x%p = f%p → x ∈ H := by
  let s := p/3
  let T := f+(s-1)*p
  have hs : 0 < s := by dsimp [s]; omega
  have hlen : (s-1)*p+p = s*p := by rw [←Nat.succ_mul,show (s-1).succ = s by omega]
  have hresT : T%p = f%p := by simp [T,Nat.add_mod]
  have aux : ∀ n x, T-x = n → p+1 ≤ x → x ≤ T → x%p = f%p → x ∈ H := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hn hx hT hmod
      by_cases hxf : f ≤ x
      · have hcong : f ≡ x [MOD p] := hmod.symm
        obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hxf).mp hcong
        have he : x = f+j*p := by rw [Nat.mul_comm j]; omega
        have hjlen : j < s := by
          by_contra! h
          have := Nat.mul_le_mul_right p h
          dsimp [T] at hT
          omega
        exact he ▸ seed j hjlen
      · have hcong : x ≡ f [MOD p] := hmod
        have hdvd := (Nat.modEq_iff_dvd' (by omega : x ≤ f)).mp hcong
        have hpstep := Nat.le_of_dvd (show 0 < f-x by omega) hdvd
        obtain ⟨marks⟩ := choose_row_marks (by omega : 3 < p) (x%p) hcard hit
        apply extend_left hp h53 (obstruct h53) hx cap _ (hresT.trans hmod.symm) _ marks hit
        · change x+s*p ≤ T
          dsimp [T]; omega
        · intro y hxy hy hmodY
          exact ih (T-y) (by omega) y rfl (by omega) hy (hmodY.trans hmod)
  intro x hx ht hr
  exact aux (T-x) x rfl hx ht hr

private def flip (N x : ℕ) := N+1-x

private def reflected (N : ℕ) (H : Finset ℕ) := H.image (flip N)

private theorem reflected_card {N : ℕ} {H : Finset ℕ} (hH : H ⊆ Icc 1 N) :
    (reflected N H).card = H.card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  have hxN := (mem_Icc.mp (hH hx)).2
  have hyN := (mem_Icc.mp (hH hy)).2
  dsimp [flip] at eq
  omega

private theorem reflected_hits {k N : ℕ} {H : Finset ℕ} (hit : Hits k N H) :
    Hits k N (reflected N H) := by
  intro a d ha hd hl
  let b := flip N (a+(k-1)*d)
  have hb : 1 ≤ b := by dsimp [b,flip]; omega
  have hlast : b+(k-1)*d ≤ N := by dsimp [b,flip]; omega
  obtain ⟨j,hj,hy⟩ := hit b d hb hd hlast
  have hlen : j*d+(k-1-j)*d = (k-1)*d := by rw [←Nat.add_mul]; congr 1; omega
  refine ⟨k-1-j,by omega,Finset.mem_image.mpr ⟨b+j*d,hy,?_⟩⟩
  dsimp [flip,b]; omega

/-- Every interior site of the seed's residue class is a hole. The interval is
`[1,(p+1)*p+3]` and the bounds on `x` discard at most one site at either end of the class. -/
theorem column41 {p f : ℕ} {H : Finset ℕ} (hp : p.Prime) (h53 : 53 ≤ p)
    (hH : H ⊆ Icc 1 ((p+1)*p+3)) (hcard : H.card = p+1)
    (hit : Hits (p+2) ((p+1)*p+3) H)
    (seed : ∀ j < p/3, f+j*p ∈ H) (cap : f+(p/3-1)*p ≤ (p+1)*p+3) :
    ∀ x, p+1 ≤ x → x+p ≤ (p+1)*p+3 → x%p = f%p → x ∈ H := by
  let N := (p+1)*p+3
  let s := p/3
  let T := f+(s-1)*p
  have hs : 0<s := by dsimp [s]; omega
  have hTN : T ≤ N := cap
  have hfN : f ≤ N := by change f+(s-1)*p ≤ N at hTN; omega
  intro x hx hxN hres
  by_cases left : x ≤ T
  · exact left_of_seed hp h53 hcard hit seed cap x hx left hres
  let R := reflected N H
  let g := flip N T
  have seedR : ∀ j < s, g+j*p ∈ R := by
    intro j hj
    have hj' : s-1-j < s := by omega
    have he : j*p+(s-1-j)*p = (s-1)*p := by rw [←Nat.add_mul]; congr 1; omega
    refine Finset.mem_image.mpr ⟨f+(s-1-j)*p,seed _ hj',?_⟩
    dsimp [g,flip,T] at *
    omega
  have hend : g+(s-1)*p = flip N f := by dsimp [g,flip,T] at *; omega
  have capR : g+(s-1)*p ≤ N := by
    rw [hend]
    dsimp [flip]
    have hf : 1 ≤ f := by simpa using (mem_Icc.mp (hH (seed 0 hs))).1
    omega
  have hxB : x ≤ N := (Nat.le_add_right x p).trans hxN
  have hxlow : p+1 ≤ flip N x := by dsimp [flip,N] at *; omega
  have hxhi : flip N x ≤ g+(s-1)*p := by rw [hend]; dsimp [flip,T] at *; omega
  have htmod : T%p = f%p := by simp [T,Nat.add_mod]
  have congr : x ≡ T [MOD p] := hres.trans htmod.symm
  have hmod : (flip N x)%p = g%p := Nat.ModEq.sub (by omega : x ≤ N+1)
    (by omega : T ≤ N+1) Nat.ModEq.rfl congr
  have hm : flip N x ∈ R := left_of_seed hp h53 ((reflected_card hH).trans hcard)
    (reflected_hits hit) seedR capR _ hxlow hxhi hmod
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hm
  have hyN : y ≤ N := (mem_Icc.mp (hH hy)).2
  have hyx : y = x := by dsimp [flip] at he; omega
  exact hyx ▸ hy

end Maran41

-- Final41
/- Final column count and preceding-board construction for Conjecture 4.1
of Maran, Reddy, Sharma and Tripathi. The lower construction below uses the
equivalent marking on two consecutive board lengths from HBreitkreutz's
mixed-composite finite-certificate archive. -/

namespace Maran41

open Finset Maran210

/-- The interior part of one column and the three disjoint step-p
progressions require at least p+2 marks in all. -/
theorem interior_column_requires_two_extra {p : ℕ} (hp : 3 < p) {H : Finset ℕ}
    (hit : Hits (p+2) ((p+1)*p+3) H) {c : ℕ} (hc₁ : 1 ≤ c) (hcp : c ≤ p)
    (column : ∀ x, p+1 ≤ x → x ≤ (p+1)*p+3-p → x%p=c%p → x ∈ H) :
    p+2 ≤ H.card := by
  classical
  let f := fun i : ℕ => (i+1)*p+c
  let P := (range (p-1)).image f
  have scale : (p+1)*p=p*p+p := Nat.succ_mul _ _
  have fmod (i : ℕ) : f i % p = c%p := by simp [f, Nat.add_mod]
  have lower (i : ℕ) : p+1 ≤ f i := by
    dsimp [f]
    rw [Nat.succ_mul]
    omega
  have upper {i : ℕ} (hi : i < p-1) : f i ≤ p*p := by
    have hh := Nat.mul_le_mul_right p (show (i+1)+1 ≤ p by omega)
    rw [Nat.succ_mul] at hh
    dsimp [f]
    omega
  have subP : P ⊆ H := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact column _ (lower i) ((upper (mem_range.mp hi)).trans (by omega)) (fmod i)
  have good (b : Fin 3) : ∃ x ∈ H, x%p=b.val+1 ∧ x ∉ P := by
    let z := b.val+1
    have hz : z < p := by dsimp [z]; omega
    have hz3 : z ≤ 3 := by dsimp [z]; omega
    have hzpos : 1 ≤ z := by dsimp [z]; omega
    by_cases eq : z = c%p
    · let x := p*p+z
      have hm : x%p = z := by simp [x,Nat.add_mod,Nat.mod_eq_of_lt hz]
      have sq := Nat.mul_le_mul_right p (show 1 ≤ p by omega)
      simp only [Nat.one_mul] at sq
      have hx : x ∈ H := column x (by dsimp [x]; omega) (by dsimp [x]; omega) (hm.trans eq)
      refine ⟨x,hx,hm,?_⟩
      rintro hmem
      obtain ⟨i,hi,he⟩ := mem_image.mp hmem
      have hb := upper (mem_range.mp hi)
      change f i=p*p+z at he
      omega
    · obtain ⟨j,_,hj⟩ := hit z p hzpos (by omega) (by simp; omega)
      have hm : (z+j*p)%p=z := by simp [Nat.add_mod,Nat.mod_eq_of_lt hz]
      refine ⟨_,hj,hm,?_⟩
      rintro hx
      obtain ⟨i,_,he⟩ := mem_image.mp hx
      have hh := fmod i
      change f i=z+j*p at he
      rw [he,hm] at hh
      exact eq hh
  choose g hg hgmod hgP using good
  let Q := (univ : Finset (Fin 3)).image g
  have inj : Function.Injective g := by
    intro i j eq
    have hh := congrArg (·%p) eq
    rw [hgmod i,hgmod j] at hh
    apply Fin.ext
    omega
  have subQ : Q ⊆ H := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact hg i
  have disj : Disjoint P Q := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hgP i hy
  have injf : Function.Injective f := by
    intro i j hh
    change (i+1)*p+c=(j+1)*p+c at hh
    have he := Nat.eq_of_mul_eq_mul_right (show 0 < p by omega) (Nat.add_right_cancel hh)
    omega
  have cp : P.card = p-1 := by simp [P, card_image_of_injective _ injf]
  have cq : Q.card = 3 := by simp [Q, card_image_of_injective _ inj]
  have total := card_le_card (union_subset subP subQ)
  rw [card_union_of_disjoint disj,cp,cq] at total
  omega

/-- The p internal sites jp+1 hit the shorter board; extending it by one
site only requires marking the new endpoint. -/
theorem preceding_board {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∃ H : Finset ℕ, H ⊆ Icc 1 ((p+1)*p+2) ∧ H.card ≤ p+1 ∧
      Hits (p+2) ((p+1)*p+2) H := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let A := (Icc 1 p).image (fun j => j*p+1)
  let N := (p+1)*p+1
  have small : Hits (p+2) N A := by
    intro a d ha hd hbound
    change a+(p+1)*d ≤ (p+1)*p+1 at hbound
    have hdle : d ≤ p := by
      by_contra! h
      have hh := Nat.mul_le_mul_left (p+1) (show p+1 ≤ d by omega)
      rw [Nat.mul_succ] at hh
      omega
    by_cases eq : d=p
    · subst d
      have ah : a=1 := by omega
      refine ⟨1,by omega,mem_image.mpr ⟨1,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩⟩
      simp [ah,Nat.add_comm]
    · have hdsmall : d < p := by omega
      have hn : (d : ZMod p) ≠ 0 := by
        intro z
        exact (Nat.not_dvd_of_pos_of_lt hd hdsmall) ((ZMod.natCast_eq_zero_iff d p).mp z)
      let base := a-1+d
      let j := (-(base : ZMod p)/(d : ZMod p)).val
      have hj : j < p := ZMod.val_lt _
      have modular : ((base+j*d : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add, Nat.cast_mul]
        dsimp [j]
        rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hn]
        exact add_neg_cancel _
      obtain ⟨v,hv⟩ := (ZMod.natCast_eq_zero_iff (base+j*d) p).mp modular
      have hfit := Nat.mul_le_mul_right d (show (j+1)+1 ≤ p+1 by omega)
      simp only [Nat.succ_mul] at hfit
      have vpos : 1 ≤ v := by
        by_contra! h
        have he : v=0 := by omega
        simp [he,base] at hv
        omega
      have vle : v ≤ p := by
        by_contra! h
        have hh := Nat.mul_le_mul_left p (show p+1 ≤ v by omega)
        rw [Nat.mul_comm p (p+1)] at hh
        simp only [Nat.succ_mul] at hh hbound
        dsimp [base] at hv
        omega
      refine ⟨j+1, by omega, mem_image.mpr ⟨v, mem_Icc.mpr ⟨vpos,vle⟩,?_⟩⟩
      rw [Nat.succ_mul,Nat.mul_comm v p]
      dsimp [base] at hv
      omega
  let M := N+1
  refine ⟨insert M A, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · dsimp [M,N]
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have hb := Nat.mul_le_mul_right p (mem_Icc.mp hi).2
      have eq : (p+1)*p=p*p+p := Nat.succ_mul _ _
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  · have hA : A.card ≤ p := by
      have h : A.card ≤ (Icc 1 p).card := Finset.card_image_le
      simpa using h
    have h := Finset.card_insert_le M A
    omega
  · intro a d ha hd hbound
    by_cases inside : a+(p+2-1)*d ≤ N
    · obtain ⟨i,hi,hm⟩ := small a d ha hd inside
      exact ⟨i,hi,mem_insert_of_mem hm⟩
    · refine ⟨p+2-1, by omega, mem_insert.mpr (Or.inl ?_)⟩
      dsimp [M,N] at *
      omega


end Maran41

-- Conjecture41
/- The least impossible board in the composite-length conjecture,
Maran–Reddy–Sharma–Tripathi (2018), Conjecture 4.1. -/

namespace Maran41

open Finset Maran210

/-- At most t marks on the board meet all the positive-step progressions of length k. -/
def feasible (k n t : ℕ) : Prop :=
  ∃ H : Finset ℕ, H ⊆ Icc 1 n ∧ H.card ≤ t ∧ Hits k n H

lemma feasible_mono_board {k n m t : ℕ} (hn : n ≤ m) (h : feasible k m t) :
    feasible k n t := by
  classical
  obtain ⟨H,_,hc,hit⟩ := h
  refine ⟨H ∩ Icc 1 n,inter_subset_right,(card_le_card inter_subset_left).trans hc,?_⟩
  intro a d ha hd hlast
  obtain ⟨j,hj,hm⟩ := hit a d ha hd (hlast.trans hn)
  refine ⟨j,hj,mem_inter.mpr ⟨hm,mem_Icc.mpr ⟨by omega,?_⟩⟩⟩
  have hh := Nat.mul_le_mul_right d (show j ≤ k-1 by omega)
  omega

theorem first_impossible {p : ℕ} (hp : p.Prime) (h53 : 53≤p) (composite : ¬(p+2).Prime) :
    IsLeast {n : ℕ | ¬ feasible (p+2) n (p+1)} ((p+1)*p+3) := by
  classical
  constructor
  · rintro ⟨H,hH,hc,hit⟩
    have room : p+1 ≤ (Icc 1 ((p+1)*p+3)).card := by
      simp only [Nat.card_Icc,Nat.add_sub_cancel]; nlinarith [Nat.zero_le (p*p)]
    obtain ⟨S,hHS,hS,size⟩ := exists_subsuperset_card_eq hH hc room
    have lifted : Hits (p+2) ((p+1)*p+3) S := by
      intro a d ha hd hbound
      obtain ⟨j,hj,hm⟩ := hit a d ha hd hbound
      exact ⟨j,hj,hHS hm⟩
    obtain ⟨f,_,cap,seed⟩ := exists_seed_41 hp h53 composite size lifted
    have col := column41 hp h53 hS size lifted seed cap
    let c := if f%p=0 then p else f%p
    have rem := Nat.mod_lt f hp.pos
    have hclo : 1≤c := by dsimp [c]; split <;> omega
    have hchi : c≤p := by dsimp [c]; split <;> omega
    have ceq : c%p=f%p := by dsimp [c]; split <;> simp_all
    have count := interior_column_requires_two_extra (by omega : 3<p) lifted hclo hchi (by
      intro x hx hlo hmod
      apply col x hx _ (hmod.trans ceq)
      have cap' : p≤(p+1)*p+3 := by nlinarith [Nat.zero_le (p*p)]
      omega)
    omega
  · intro n hbad
    by_contra! smaller
    exact hbad (feasible_mono_board (show n≤(p+1)*p+2 by omega) (preceding_board hp (by omega)))

end Maran41

#print axioms Maran41.first_impossible
