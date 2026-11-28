import Mathlib
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! A proof of Conjecture 4.2 of Maran–Reddy–Sharma–Tripathi for primes at least 41. -/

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

-- Run42
/- Global row accounting at length p(p−1)+3 for Conjecture 4.2 of
Maran, Reddy, Sharma and Tripathi. -/

namespace Maran210

/-- Representatives of the p−1 full rows and the two leftover holes. -/
structure SurplusRows (p : ℕ) (H : Finset ℕ) where
  mark : ℕ → ℕ
  extra : Finset ℕ
  mark_mem : ∀ i < p-1, mark i ∈ H
  mark_lo : ∀ i < p-1, i*p < mark i
  mark_hi : ∀ i < p-1, mark i ≤ (i+1)*p
  extra_card : extra.card = 2
  extra_sub : extra ⊆ H
  disjoint : Disjoint ((Finset.range (p-1)).image mark) extra
  all_holes : H = ((Finset.range (p-1)).image mark) ∪ extra

theorem exists_surplusRows_prefer {p : ℕ} {H : Finset ℕ} (hp : 0 < p)
    (hcard : H.card=p+1) (hit : Hits p ((p-1)*p+3) H) (P : ℕ → Prop) :
    ∃ B : SurplusRows p H, ∀ i < p-1,
      (∃ y ∈ H, i*p < y ∧ y ≤ (i+1)*p ∧ P y) → P (B.mark i) := by
  classical
  have chooseRow (i : ℕ) : ∃ x, i < p-1 →
      (x∈H ∧ i*p < x ∧ x ≤ (i+1)*p) ∧
      ((∃ y ∈ H, i*p < y ∧ y ≤ (i+1)*p ∧ P y) → P x) := by
    by_cases hi : i < p-1
    · by_cases good : ∃ y ∈ H, i*p < y ∧ y ≤ (i+1)*p ∧ P y
      · obtain ⟨y,hy,hlo,hhi,hP⟩ := good
        exact ⟨y,fun _ => ⟨⟨hy,hlo,hhi⟩,fun _ => hP⟩⟩
      · have cap := Nat.mul_le_mul_right p (show i+1 ≤ p-1 by omega)
        rw [Nat.succ_mul] at cap
        obtain ⟨j,hj,hx⟩ := hit (i*p+1) 1 (by omega) (by decide) (by omega)
        exact ⟨_,fun _ => ⟨⟨hx,by omega,by rw [Nat.succ_mul];omega⟩,
          fun contra => (good contra).elim⟩⟩
    · exact ⟨0,fun contra => (hi contra).elim⟩
  choose f spec using chooseRow
  have hf (i : ℕ) (hi : i<p-1) := (spec i hi).1
  let S := (Finset.range (p-1)).image f
  have order {i j : ℕ} (hi : i < p-1) (hj : j < p-1) (h : i < j) : f i < f j :=
    ((hf i hi).2.2.trans (Nat.mul_le_mul_right p (show i+1 ≤ j by omega))).trans_lt
      (hf j hj).2.1
  have inj : Set.InjOn f (Finset.range (p-1) : Finset ℕ) := by
    intro i hi j hj eq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact ((order hi' hj' h).ne eq).elim
    · exact h
    · exact ((order hj' hi' h).ne eq.symm).elim
  have cardS : S.card = p-1 := by
    change ((Finset.range (p-1)).image f).card = p-1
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

theorem exists_surplusRows {p : ℕ} {H : Finset ℕ} (hp : 0<p)
    (hcard : H.card=p+1) (hit : Hits p ((p-1)*p+3) H) :
    Nonempty (SurplusRows p H) :=
  let ⟨B,_⟩ := exists_surplusRows_prefer hp hcard hit (fun _ => True)
  ⟨B⟩

/-- Every additional point in a row, other than its designated mark, is an extra. -/
theorem SurplusRows.extra_or_mark {p : ℕ} {H : Finset ℕ} (B : SurplusRows p H)
    {i x : ℕ} (_hi : i<p-1) (hx : x∈H) (lo : i*p<x) (up : x≤(i+1)*p) :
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
theorem SurplusRows.clean_run {p : ℕ} {H : Finset ℕ} (B : SurplusRows p H)
    (s : ℕ) (hs : 3*s ≤ p-1) :
    ∃ b, b+s ≤ p-1 ∧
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

theorem SurplusRows.prime_clean_run {p : ℕ} {H : Finset ℕ} (B : SurplusRows p H)
    (hp : Nat.Prime p) (h3 : 3<p) :
    ∃ b, b+p/3 ≤ p-1 ∧
      (∀ x∈B.extra, ¬ (b*p < x ∧ x ≤ (b+p/3)*p)) ∧
      (∀ j < p/3, ∀ x∈H, (b+j)*p < x → x ≤ (b+j+1)*p → x=B.mark (b+j)) := by
  apply B.clean_run
  have hnot : ¬3∣p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  omega


end Maran210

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

-- EdgeBudget
/- Covering all classes modulo m leaves at most |H|−m members of H
that can have a later member in the same residue class. -/

namespace MaranEdgeBudget

open Maran210 MaranLongSide

theorem residue_coverage {p N m : ℕ} {H : Finset ℕ} (hp : 0 < p) (hm : 0 < m)
    (hlen : p*m ≤ N) (hit : Hits p N H) :
    ∀ r < m, ∃ x∈H, x%m=r := by
  intro r hr
  let a := if r=0 then m else r
  have ha : 1≤a := by dsimp [a]; split <;> omega
  have ham : a ≤ m := by dsimp [a]; split <;> omega
  have hbase : (p-1)*m+m=p*m := by
    rw [← Nat.succ_mul, show (p-1).succ=p by omega]
  obtain ⟨j, _, hx⟩ := hit a m ha hm (by omega)
  refine ⟨a+j*m, hx, ?_⟩
  rw [Nat.add_mul_mod_self_right]
  dsimp [a]
  split <;> rename_i hz
  · simp [hz]
  · exact Nat.mod_eq_of_lt hr

/-- Strictly later endpoints mean that no starting point in E can be
the largest representative of its class. -/
theorem count_nonmaximal (H E : Finset ℕ) (m : ℕ) (hsub : E ⊆ H)
    (coverage : ∀ r < m, ∃ x∈H, x%m=r)
    (later : ∀ x∈E, ∃ y∈H, x<y ∧ x%m=y%m) : E.card+m ≤ H.card := by
  classical
  have covers : Finset.range m ⊆ (H \ E).image (fun x => x%m) := by
    intro r hr
    obtain ⟨x, hx, hxr⟩ := coverage r (Finset.mem_range.mp hr)
    let fiber := H.filter fun z => z%m=r
    have nne : fiber.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx,hxr⟩⟩
    let y := fiber.max' nne
    have hym : y∈fiber := Finset.max'_mem _ _
    obtain ⟨hy, hyr⟩ := Finset.mem_filter.mp hym
    have hyout : y∉E := by
      intro hye
      obtain ⟨z,hz,hlt,heq⟩ := later y hye
      have hzf : z∈fiber := Finset.mem_filter.mpr ⟨hz, heq.symm.trans hyr⟩
      exact (not_lt_of_ge (Finset.le_max' _ _ hzf)) hlt
    exact Finset.mem_image.mpr ⟨y,Finset.mem_sdiff.mpr ⟨hy,hyout⟩,hyr⟩
  have hbound : (Finset.range m).card ≤ (H \ E).card :=
    (Finset.card_le_card covers).trans Finset.card_image_le
  rw [Finset.card_range] at hbound
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- The repeat budget for a translated run of block marks. No assumption
of uniqueness within a block is needed for this count. -/
theorem twoEdges_bound {p s N b : ℕ} {H : Finset ℕ} (u : ℕ → ℕ) (hp : 2<p)
    (hlen : p*(p-2) ≤ N) (hit : Hits p N H)
    (hu : ∀ i<s, 1≤u i ∧ u i≤p)
    (mem : ∀ i<s, b+point p u i∈H) :
    twoEdges u (s-1)+(p-2) ≤ H.card := by
  classical
  let mark := fun i => b+point p u i
  let indices := (Finset.range (s-1)).filter fun i => u i = u (i+1)+2
  let E := indices.image mark
  have unpack (i : ℕ) (hi : i∈indices) : i<s-1 ∧ u i=u (i+1)+2 := by
    simpa [indices] using hi
  have ordered (i j : ℕ) (hi : i<j) (hj : j<s) : mark i < mark j := by
    have hm := Nat.mul_le_mul_right p (show i+1≤j by omega)
    rw [Nat.succ_mul] at hm
    have h₁ := hu i (by omega)
    have h₂ := hu j hj
    dsimp [mark, point]
    omega
  have inj : Set.InjOn mark (indices : Set ℕ) := by
    intro i hi j hj he
    have h₁ := (unpack i hi).1
    have h₂ := (unpack j hj).1
    rcases lt_trichotomy i j with h|h|h
    · exact ((ordered i j h (by omega)).ne he).elim
    · exact h
    · exact ((ordered j i h (by omega)).ne he.symm).elim
  have hE : E.card=twoEdges u (s-1) := Finset.card_image_of_injOn inj
  have sub : E ⊆ H := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have := (unpack i hi).1
    exact mem i (by omega)
  have later (x : ℕ) (hx : x∈E) : ∃ y∈H, x<y ∧ x%(p-2)=y%(p-2) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hindex,hgap⟩ := unpack i hi
    have step : mark (i+1) = mark i+(p-2) := by
      dsimp [mark,point]
      rw [Nat.succ_mul]
      omega
    refine ⟨mark (i+1), mem _ (by omega), ordered i (i+1) (by omega) (by omega), ?_⟩
    simp [step]
  rw [← hE]
  exact count_nonmaximal H E (p-2) sub (residue_coverage (by omega) (by omega) hlen hit) later

/-- Three edges suffice as the repeat budget for the p+1-mark problem. -/
theorem twoEdges_le_three {p s N b : ℕ} {H : Finset ℕ} (u : ℕ → ℕ) (hp : 2<p)
    (hlen : p*(p-2) ≤ N) (hit : Hits p N H) (hcard : H.card ≤ p+1)
    (hu : ∀ i<s, 1≤u i ∧ u i≤p) (mem : ∀ i<s, b+point p u i∈H) :
    twoEdges u (s-1) ≤ 3 := by
  have h := twoEdges_bound u hp hlen hit hu mem
  omega


end MaranEdgeBudget

-- CleanRun
/- A translated run of singleton blocks of a progression transversal has
constant offsets under the three-edge surplus bound. -/

namespace MaranEdgeBudget

open Maran210 MaranLongSide

/-- A clean run of s full blocks determines one common column. Here b is
the integer immediately before its first block, and the row i interval is
(b+i*p,b+(i+1)*p]. -/
theorem singleton_run_constant {p s N b : ℕ} {H : Finset ℕ} (mark : ℕ → ℕ)
    (hp : 23 ≤ p) (hodd : p%2=1) (hsize : p ≤ 3*s+3)
    (hend : b+s*p ≤ N) (hlen : p*(p-2) ≤ N) (hit : Hits p N H) (hcard : H.card ≤ p+1)
    (hmem : ∀ i<s, mark i∈H)
    (bounds : ∀ i<s, b+i*p < mark i ∧ mark i ≤ b+(i+1)*p)
    (unique : ∀ i<s, ∀ x∈H, b+i*p < x → x ≤ b+(i+1)*p → x=mark i) :
    ∃ c, 1≤c ∧ c≤p ∧ ∀ i<s, mark i=b+i*p+c := by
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
  have budget := twoEdges_le_three u (by omega) hlen hit hcard hu
    (fun i hi => (coord i hi) ▸ hmem i hi)
  have const := constant_run p s u hp hodd hsize hu anti W budget
  refine ⟨u 0,(hu 0 (by omega)).1,(hu 0 (by omega)).2,?_⟩
  intro i hi
  have hc := coord i hi
  dsimp [point] at hc
  rw [const i hi] at hc
  omega


end MaranEdgeBudget

-- Seed42
/- A full run with a common marked column at the board length of
Maran–Reddy–Sharma–Tripathi Conjecture 4.2. -/

namespace Maran210

theorem exists_column_seed_42 {p : ℕ} {H : Finset ℕ} (hp : Nat.Prime p)
    (h23 : 23 ≤ p) (hcard : H.card = p+1) (hit : Hits p ((p-1)*p+3) H) :
    ∃ b c, 1 ≤ c ∧ c ≤ p ∧ b+p/3 ≤ p-1 ∧
      ∀ j, b ≤ j → j < b+p/3 → j*p+c ∈ H := by
  obtain ⟨B⟩ := exists_surplusRows (by omega : 0<p) hcard hit
  obtain ⟨b,hb,_,unique⟩ := B.prime_clean_run hp (by omega)
  have hend := Nat.mul_le_mul_right p hb
  rw [Nat.add_mul] at hend
  have hlen := Nat.mul_le_mul_right p (show p-2 ≤ p-1 by omega)
  rw [Nat.mul_comm (p-2) p] at hlen
  have hmem (i : ℕ) (hi : i < p/3) := B.mark_mem (b+i) (by omega)
  have bounds (i : ℕ) (hi : i<p/3) : b*p+i*p < B.mark (b+i) ∧
      B.mark (b+i) ≤ b*p+(i+1)*p := by
    have hlo := B.mark_lo (b+i) (by omega)
    have hup := B.mark_hi (b+i) (by omega)
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using And.intro hlo hup
  obtain ⟨c,hc,hp',hconst⟩ := MaranEdgeBudget.singleton_run_constant
    (p:=p) (b:=b*p) (s:=p/3) (fun i => B.mark (b+i)) h23
    (hp.eq_two_or_odd.resolve_left (by omega)) (by omega) (by omega) (by omega)
    hit hcard.le hmem bounds (by
      intro i hi x hx hlo hup
      apply unique i hi x hx
      · simpa only [Nat.add_mul] using hlo
      · simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using hup)
  refine ⟨b,c,hc,hp',hb,?_⟩
  intro j hlo hup
  let i := j-b
  have hbi : b+i=j := by dsimp [i]; omega
  have hi : i<p/3 := by dsimp [i]; omega
  have covered := hmem i hi
  rw [hconst i hi,← Nat.add_mul,hbi] at covered
  exact covered

end Maran210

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

-- ThreeRayGeometry
/- Bidirectional propagation from a run of full blocks. The set `C` is the
interval between the candidate site and the opposite end of the run. -/

namespace Maran210.ThreeOffsets

/-- If every test ray meets `H` inside `C`, at most three off-residue offsets inside `C`,
one strictly smaller than `p`, suffice to force its starting point into `H`. A ray may
point either left or right. -/
theorem mem_of_bidirectional_rays {H C : Set ℕ} {p x u v w : ℕ}
    (hp : Nat.Prime p) (h41 : 41 ≤ p) (hu : u ≤ p-1)
    (rays : ∀ d, 1 ≤ d → d ≤ p/3 → ∃ y ∈ H, y ∈ C ∧
      ∃ i < p, y+i*d = x ∨ x+i*d = y)
    (offsets : ∀ y ∈ H, y ∈ C → y%p ≠ x%p →
      (x-y)+(y-x) = u ∨ (x-y)+(y-x) = v ∨ (x-y)+(y-x) = w) : x ∈ H := by
  by_contra hx
  apply no_three_offset_rays (s := p/3) (u := u) (v := v) (w := w) h41 le_rfl hu
  intro d hd hdlen
  obtain ⟨y, hy, hC, i, hi, hdir⟩ := rays d hd hdlen
  have hip : 0 < i := by
    by_contra! he
    have : i = 0 := by omega
    rcases hdir with h | h <;> simp [this] at h <;> subst y <;> exact hx hy
  have hres : y%p ≠ x%p := by
    rcases hdir with h | h
    · rw [← h]
      exact Ne.symm (Maran210.ray_changes_residue hp hip hi hd (by omega))
    · rw [← h]
      exact Maran210.ray_changes_residue hp hip hi hd (by omega)
  have hdist : (x-y)+(y-x) = i*d := by rcases hdir with h | h <;> omega
  have hfits : Fits (p-1) d (i*d) :=
    ⟨Nat.mul_pos hip hd, dvd_mul_left d i, Nat.mul_le_mul_right d (by omega)⟩
  have h := offsets y hy hC hres
  rw [hdist] at h
  rcases h with e | e | e
  · exact Or.inl (e ▸ hfits)
  · exact Or.inr (Or.inl (e ▸ hfits))
  · exact Or.inr (Or.inr (e ▸ hfits))

end Maran210.ThreeOffsets

-- Column42
/- Global propagation from a run of full rows in Conjecture 4.2. -/

namespace Maran210

private structure ColumnMarks (p c : ℕ) (H : Finset ℕ) where
  mark : ℕ → ℕ
  row : ∀ i, i*p+1 ≤ mark i ∧ mark i ≤ (i+1)*p
  prefer : ∀ i < p-1, i*p+c ∈ H → mark i = i*p+c
  extra₁ : ℕ
  extra₂ : ℕ
  covers : ∀ y ∈ H, y = extra₁ ∨ y = extra₂ ∨ ∃ j < p-1, y = mark j

private theorem row_unique {p i j x : ℕ} (hi : i*p+1 ≤ x ∧ x ≤ (i+1)*p)
    (hj : j*p+1 ≤ x ∧ x ≤ (j+1)*p) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := Nat.mul_le_mul_right p (show i+1 ≤ j by omega)
    omega
  · exact h
  · have := Nat.mul_le_mul_right p (show j+1 ≤ i by omega)
    omega

private theorem choose_marks {p c : ℕ} {H : Finset ℕ} (hp : 0 < p) (hc : 1 ≤ c ∧ c ≤ p)
    (hcard : H.card = p+1) (hits : Hits p ((p-1)*p+3) H) : Nonempty (ColumnMarks p c H) := by
  classical
  have site_row (i : ℕ) : i*p+1 ≤ i*p+c ∧ i*p+c ≤ (i+1)*p := by
    rw [Nat.add_mul]; simp; omega
  have existsMark (i : ℕ) : ∃ y : ℕ,
      (i*p+1 ≤ y ∧ y ≤ (i+1)*p) ∧ (i < p-1 → y ∈ H) ∧ (i*p+c ∈ H → y = i*p+c) := by
    by_cases hm : i*p+c ∈ H
    · exact ⟨_,site_row i,fun _ => hm,fun _ => rfl⟩
    by_cases hi : i < p-1
    · have bound := Nat.mul_le_mul_right p (show i+1 ≤ p-1 by omega)
      rw [Nat.succ_mul] at bound
      obtain ⟨z,hz,hy⟩ := hits (i*p+1) 1 (by omega) (by decide) (by omega)
      refine ⟨_,⟨by omega,?_⟩,fun _ => hy,fun hc' => (hm hc').elim⟩
      rw [Nat.succ_mul]; omega
    · exact ⟨_,site_row i,fun h => (hi h).elim,fun _ => rfl⟩
  choose f hf using existsMark
  let S := (Finset.range (p-1)).image f
  have hsub : S ⊆ H := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact (hf i).2.1 (Finset.mem_range.mp hi)
  have hS : S.card = p-1 := by
    change ((Finset.range (p-1)).image f).card = _
    rw [Finset.card_image_of_injective _ (show Function.Injective f from fun i j e =>
      row_unique ((hf i).1) (e.symm ▸ (hf j).1)), Finset.card_range]
  have hE : (H \ S).card = 2 := by rw [Finset.card_sdiff_of_subset hsub,hcard,hS]; omega
  obtain ⟨a,b,_,hab⟩ := Finset.card_eq_two.mp hE
  refine ⟨⟨f,fun i => (hf i).1,fun i _ => (hf i).2.2,a,b,?_⟩⟩
  intro y hy
  by_cases hys : y ∈ S
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hys
    exact Or.inr (Or.inr ⟨i,Finset.mem_range.mp hi,he.symm⟩)
  · have h : y ∈ H \ S := Finset.mem_sdiff.mpr ⟨hy,hys⟩
    rw [hab] at h
    have hor : y = a ∨ y = b := by simpa using h
    exact hor.elim Or.inl (fun e => Or.inr (Or.inl e))

private def offsetDist (x y : ℕ) := (x-y)+(y-x)

private theorem marked_corridor {p c lo hi i : ℕ} {H : Finset ℕ} (hp : p.Prime) (h41 : 41 ≤ p)
    (hc : 1 ≤ c ∧ c ≤ p) (marks : ColumnMarks p c H)
    (known : ∀ j < p-1, lo ≤ j → j ≤ hi → j ≠ i → j*p+c ∈ H)
    (rays : ∀ d, 1 ≤ d → d ≤ p/3 → ∃ y ∈ H, (lo*p+1 ≤ y ∧ y ≤ (hi+1)*p) ∧
      ∃ t < p, y+t*d = i*p+c ∨ i*p+c+t*d = y) : i*p+c ∈ H := by
  let x := i*p+c
  have own : offsetDist x (marks.mark i) ≤ p-1 := by
    have hr := marks.row i
    rw [Nat.succ_mul] at hr
    dsimp [offsetDist,x]
    omega
  apply ThreeOffsets.mem_of_bidirectional_rays (H := (H:Set ℕ))
    (C := {y | lo*p+1 ≤ y ∧ y ≤ (hi+1)*p}) (u := offsetDist x (marks.mark i))
    (v := offsetDist x marks.extra₁) (w := offsetDist x marks.extra₂) hp h41 own rays
  intro y hy hb hdiff
  change lo*p+1 ≤ y ∧ y ≤ (hi+1)*p at hb
  change offsetDist x y = _ ∨ offsetDist x y = _ ∨ offsetDist x y = _
  rcases marks.covers y hy with h | h | ⟨j,hj,rfl⟩
  · exact Or.inr (Or.inl (congrArg (offsetDist x) h))
  · exact Or.inr (Or.inr (congrArg (offsetDist x) h))
  · by_cases hji : j = i
    · exact Or.inl (congrArg (fun r => offsetDist x (marks.mark r)) hji)
    have hrow := marks.row j
    have hlo : lo ≤ j := by
      by_contra! h
      have := Nat.mul_le_mul_right p (show j+1 ≤ lo by omega)
      omega
    have hhi : j ≤ hi := by
      by_contra! h
      have := Nat.mul_le_mul_right p (show hi+1 ≤ j by omega)
      omega
    have eq := marks.prefer j hj (known j hj hlo hhi hji)
    exfalso
    apply hdiff
    rw [eq]
    simp [Nat.add_mod]

private theorem extend_from_right {p c i : ℕ} {H : Finset ℕ} (hp : p.Prime) (h41 : 41 ≤ p)
    (hc : 1 ≤ c ∧ c ≤ p) (marks : ColumnMarks p c H)
    (hit : Hits p ((p-1)*p+3) H) (hroom : i+p/3+1 ≤ p-1)
    (known : ∀ j, i < j → j ≤ i+p/3 → j*p+c ∈ H) : i*p+c ∈ H := by
  apply marked_corridor (lo := i) (hi := i+p/3) hp h41 hc marks
    (fun j _ h₁ h₂ h₃ => known j (by omega) h₂)
  intro d hd hds
  let x := i*p+c
  have hdp := Nat.mul_le_mul_left (p-1) hds
  have hsN := Nat.mul_le_mul_right p hroom
  have hpm : p-1+1 = p := by omega
  have hwidth : (p-1)*(p/3) ≤ (p/3)*p := by
    rw [Nat.mul_comm (p/3) p]; gcongr; omega
  have hcorr : x+(p-1)*d ≤ (i+p/3+1)*p := by
    dsimp [x]; rw [Nat.succ_mul,Nat.add_mul]; omega
  obtain ⟨t,ht,hy⟩ := hit x d (by dsimp [x]; omega) hd (by omega)
  have htd := Nat.mul_le_mul_right d (show t ≤ p-1 by omega)
  refine ⟨x+t*d,hy,⟨?_,by omega⟩,t,ht,Or.inr rfl⟩
  dsimp [x]; omega

private theorem extend_from_left {p c i : ℕ} {H : Finset ℕ} (hp : p.Prime) (h41 : 41 ≤ p)
    (hc : 1 ≤ c ∧ c ≤ p) (marks : ColumnMarks p c H)
    (hit : Hits p ((p-1)*p+3) H) (hroom : p/3 ≤ i) (hx : i*p+c ≤ (p-1)*p+3)
    (known : ∀ j, i-p/3 ≤ j → j < i → j*p+c ∈ H) : i*p+c ∈ H := by
  apply marked_corridor (lo := i-p/3) (hi := i) hp h41 hc marks
    (fun j _ h₁ h₂ h₃ => known j h₁ (by omega))
  intro d hd hds
  let x := i*p+c
  let a := x-(p-1)*d
  have hdp := Nat.mul_le_mul_left (p-1) hds
  have hwidth : (p-1)*(p/3) ≤ (p/3)*p := by
    rw [Nat.mul_comm (p/3) p]; gcongr; omega
  have hsplit : (i-p/3)*p+(p/3)*p = i*p := by rw [← Nat.add_mul,Nat.sub_add_cancel hroom]
  have ha : (i-p/3)*p+1 ≤ a := by dsimp [a,x]; omega
  have hstart : a+(p-1)*d = x := by dsimp [a,x]; omega
  obtain ⟨j,hj,hy⟩ := hit a d (by omega) hd (hstart.le.trans hx)
  have hjd := Nat.mul_le_mul_right d (show j ≤ p-1 by omega)
  have htail : j*d+(p-1-j)*d = (p-1)*d := by rw [← Nat.add_mul]; congr 1; omega
  have hupper : x ≤ (i+1)*p := by dsimp [x]; rw [Nat.succ_mul]; omega
  exact ⟨_,hy,⟨by omega,by omega⟩,p-1-j,by omega,Or.inl (by dsimp [x] at *; omega)⟩

/-- A length `p/3` run forces the full column, including its site in the final partial row. -/
theorem full_column_42 {p c b : ℕ} {H : Finset ℕ} (hp : p.Prime) (h41 : 41 ≤ p)
    (hc : 1 ≤ c ∧ c ≤ p) (hcard : H.card = p+1) (hit : Hits p ((p-1)*p+3) H)
    (hseedEnd : b+p/3 ≤ p-1) (seed : ∀ j, b ≤ j → j < b+p/3 → j*p+c ∈ H) :
    ∀ j, j ≤ p-1 → j*p+c ≤ (p-1)*p+3 → j*p+c ∈ H := by
  obtain ⟨marks⟩ := choose_marks (by omega : 0 < p) hc hcard hit
  have leftward : ∀ t j : ℕ, b ≤ j+t → j < b+p/3 → j*p+c ∈ H := by
    intro t
    induction t with
    | zero => intro j h₁ h₂; exact seed j (by omega) h₂
    | succ t ih =>
      intro j h₁ h₂
      by_cases h : b ≤ j+t
      · exact ih j h h₂
      apply extend_from_right hp h41 hc marks hit (by omega)
      intro z h₃ h₄
      exact ih z (by omega) (by omega)
  have rightward : ∀ t j : ℕ, j ≤ p-1 → j < b+p/3+t → j*p+c ≤ (p-1)*p+3 → j*p+c ∈ H := by
    intro t
    induction t with
    | zero => intro j _ h _; exact leftward b j (by omega) (by omega)
    | succ t ih =>
      intro j hj h hx
      by_cases already : j < b+p/3+t
      · exact ih j hj already hx
      apply extend_from_left hp h41 hc marks hit (by omega) hx
      intro z hz hzj
      have hcN := Nat.mul_le_mul_right p (show z+1 ≤ p-1 by omega)
      rw [Nat.succ_mul] at hcN
      exact ih z (by omega) (by omega) (by omega)
  intro j hj hx
  exact rightward (p+1) j hj (by omega) hx

/-- Pointwise form of `full_column_42` on the original interval. -/
theorem residue_column_42 {p c b : ℕ} {H : Finset ℕ} (hp : p.Prime) (h41 : 41 ≤ p)
    (hc : 1 ≤ c ∧ c ≤ p) (hcard : H.card = p+1) (hit : Hits p ((p-1)*p+3) H)
    (hseedEnd : b+p/3 ≤ p-1) (seed : ∀ j, b ≤ j → j < b+p/3 → j*p+c ∈ H)
    {x : ℕ} (hx : x ∈ Finset.Icc 1 ((p-1)*p+3)) (hres : x%p = c%p) : x ∈ H := by
  obtain ⟨hx1,hxN⟩ := Finset.mem_Icc.mp hx
  have step : 1+(x-1) ≡ 1+(c-1) [MOD p] := by
    rw [show 1+(x-1)=x by omega,show 1+(c-1)=c by omega]
    exact hres
  have hr : (x-1)%p = c-1 := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show c-1 < p by omega)] using step.add_left_cancel' 1
  have hloc := Nat.mod_add_div (x-1) p
  rw [hr,Nat.mul_comm p] at hloc
  have hsite : (x-1)/p * p + c = x := by omega
  have hpp : (p-1)*p+p = p*p := by rw [← Nat.succ_mul,show (p-1).succ=p by omega]
  have hj : (x-1)/p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  exact hsite ▸ full_column_42 hp h41 hc hcard hit hseedEnd seed ((x-1)/p) (by omega) (by omega)

end Maran210

-- FinalColumn42
/- A full residue column forces at least p+2 marks at the board length in
Maran–Reddy–Sharma–Tripathi Conjecture 4.2. -/

namespace Maran42

open Finset Maran210

theorem full_column_requires_two_extra {p : ℕ} (hp : 3 < p) {H : Finset ℕ}
    (hit : Hits p ((p-1)*p+3) H) {c : ℕ} (_hc₁ : 1 ≤ c) (hcp : c ≤ p)
    (column : ∀ j, j ≤ p-1 → j*p+c ≤ (p-1)*p+3 → j*p+c ∈ H) :
    p+2 ≤ H.card := by
  classical
  let f := fun i : ℕ => i*p+c
  let P := (range (p-1)).image f
  have fmod (i : ℕ) : f i % p = c%p := by simp [f, Nat.add_mod]
  have bound {i : ℕ} (hi : i < p-1) : f i ≤ (p-1)*p := by
    have hh := Nat.mul_le_mul_right p (show i+1 ≤ p-1 by omega)
    rw [Nat.succ_mul] at hh
    dsimp [f]
    omega
  have subP : P ⊆ H := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact column i (mem_range.mp hi).le ((bound (mem_range.mp hi)).trans (by omega))
  have good (b : Fin 3) : ∃ x ∈ H, x%p=b.val+1 ∧ x ∉ P := by
    let z := b.val+1
    have hz : z < p := by dsimp [z]; omega
    have hz3 : z ≤ 3 := by dsimp [z]; omega
    by_cases eq : z = c%p
    · let x := (p-1)*p+z
      have hm : x%p = z := by simp [x,Nat.add_mod,Nat.mod_eq_of_lt hz]
      have hcpos : z = c := by
        by_cases hcp' : c=p
        · simp [hcp'] at eq
        · simpa [Nat.mod_eq_of_lt (show c<p by omega)] using eq
      have hx : x ∈ H := by
        change (p-1)*p+z ∈ H
        rw [hcpos]
        exact column _ le_rfl (by omega)
      refine ⟨x, hx, hm, ?_⟩
      rintro hx
      obtain ⟨i,hi,he⟩ := mem_image.mp hx
      have hb := bound (mem_range.mp hi)
      change f i = (p-1)*p+z at he
      dsimp [z] at he
      omega
    · obtain ⟨j,_,hj⟩ := hit z p (by dsimp [z]; omega) (by omega) (by omega)
      have hm : (z+j*p)%p=z := by simp [Nat.add_mod,Nat.mod_eq_of_lt hz]
      refine ⟨_,hj,hm,?_⟩
      rintro hx
      obtain ⟨i,_,he⟩ := mem_image.mp hx
      have hh := fmod i
      change f i = z+j*p at he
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
    change i*p+c = j*p+c at hh
    exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel hh)
  have cp : P.card = p-1 := by simp [P, card_image_of_injective _ injf]
  have cq : Q.card = 3 := by simp [Q, card_image_of_injective _ inj]
  have hc := card_le_card (union_subset subP subQ)
  rw [card_union_of_disjoint disj,cp,cq] at hc
  omega

/-- A full set of p-1 multiples and the first two sites hits the preceding board. -/
theorem preceding_board {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∃ H : Finset ℕ, H ⊆ Icc 1 ((p-1)*p+2) ∧ H.card ≤ p+1 ∧ Hits p ((p-1)*p+2) H := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let A := (Icc 1 (p-1)).image (·*p)
  let B : Finset ℕ := {1,2}
  refine ⟨A ∪ B, ?_, ?_, ?_⟩
  · intro x hx
    cases mem_union.mp hx with
    | inl ha =>
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj
      have lower := Nat.mul_le_mul_right p hlo
      have upper := Nat.mul_le_mul_right p hhi
      simp only [Nat.one_mul] at lower
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    | inr hb =>
      simp [B] at hb
      rcases hb with rfl | rfl <;> simp
  · have hc := card_union_le A B
    have cA : A.card ≤ p-1 := by
      have hh : A.card ≤ (Icc 1 (p-1)).card := card_image_le
      simpa using hh
    have cB : B.card = 2 := by decide
    omega
  · intro a d ha hd hbound
    have hdle : d ≤ p := by
      by_contra! h
      have hh := Nat.mul_le_mul_left (p-1) (show p+1 ≤ d by omega)
      rw [Nat.mul_succ] at hh
      omega
    by_cases eq : d=p
    · subst d
      refine ⟨0,by omega,?_⟩
      simp only [Nat.zero_mul,Nat.add_zero]
      apply mem_union_right
      have hsmall : a=1 ∨ a=2 := by omega
      simpa [B] using hsmall
    · have hdsmall : d<p := by omega
      have hn : (d : ZMod p) ≠ 0 := by
        intro z
        have dvd := (ZMod.natCast_eq_zero_iff d p).mp z
        exact (Nat.not_dvd_of_pos_of_lt hd hdsmall) dvd
      let j := (- (a : ZMod p) / (d : ZMod p)).val
      have hj : j < p := ZMod.val_lt _
      have modular : ((a+j*d : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add,Nat.cast_mul]
        dsimp [j]
        rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hn]
        exact add_neg_cancel _
      obtain ⟨v, hv⟩ := (ZMod.natCast_eq_zero_iff (a+j*d) p).mp modular
      refine ⟨j,hj,mem_union_left _ (mem_image.mpr ⟨v,?_,by simpa [Nat.mul_comm] using hv.symm⟩)⟩
      have hterm := Nat.mul_le_mul_right d (show j ≤ p-1 by omega)
      have vpos : 1 ≤ v := by
        by_contra! h
        have : v=0 := by omega
        simp [this] at hv
        omega
      apply mem_Icc.mpr
      refine ⟨vpos,?_⟩
      by_contra! h
      have hh := Nat.mul_le_mul_left p (show p ≤ v by omega)
      have hsplit : p*p = (p-1)*p+p := by
        calc p*p = ((p-1)+1)*p := by congr 1; omega
             _ = _ := Nat.succ_mul _ _
      omega

end Maran42

-- Conjecture42
/- Conjecture 4.2 of Maran, Reddy, Sharma and Tripathi for every prime at least 41.
The finite cases below 41 are covered by the published tables and separately replayed
unsatisfiability certificates. -/

namespace Maran42

open Finset Maran210

/-- The board can be hit by at most t marks. -/
def feasible (p n t : ℕ) : Prop :=
  ∃ H : Finset ℕ, H ⊆ Icc 1 n ∧ H.card ≤ t ∧ Hits p n H

lemma feasible_mono_board {p n m t : ℕ} (hn : n ≤ m) (h : feasible p m t) :
    feasible p n t := by
  classical
  obtain ⟨H,_,hc,hit⟩ := h
  refine ⟨H ∩ Icc 1 n, inter_subset_right, (card_le_card inter_subset_left).trans hc, ?_⟩
  intro a d ha hd hlast
  obtain ⟨j,hj,hm⟩ := hit a d ha hd (hlast.trans hn)
  refine ⟨j,hj, mem_inter.mpr ⟨hm,mem_Icc.mpr ⟨by omega,?_⟩⟩⟩
  have hh := Nat.mul_le_mul_right d (show j ≤ p-1 by omega)
  omega

/-- The first impossible board for p+1 erasures. -/
theorem first_impossible {p : ℕ} (hp : p.Prime) (h41 : 41 ≤ p) :
    IsLeast {n : ℕ | ¬ feasible p n (p+1)} ((p-1)*p+3) := by
  constructor
  · intro h
    obtain ⟨H,_,hc,hit⟩ := h
    obtain ⟨S,hs,hsz⟩ := Infinite.exists_superset_card_eq H (p+1) hc
    have lift : Hits p ((p-1)*p+3) S := by
      intro a d ha hd hl
      obtain ⟨j,hj,hh⟩ := hit a d ha hd hl
      exact ⟨j,hj,hs hh⟩
    obtain ⟨b,c,hc1,hcp,hb,seed⟩ := exists_column_seed_42 hp (by omega) hsz lift
    have column := full_column_42 hp h41 ⟨hc1,hcp⟩ hsz lift hb seed
    have tooMany := full_column_requires_two_extra (by omega : 3<p) lift hc1 hcp column
    omega
  · intro n hbad
    by_contra! hsmall
    apply hbad
    exact feasible_mono_board (show n ≤ (p-1)*p+2 by omega) (preceding_board hp (by omega))

end Maran42

#print axioms Maran42.first_impossible
