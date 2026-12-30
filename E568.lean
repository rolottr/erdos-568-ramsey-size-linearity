/- Copyright 2026 Nicolas Fernando Martini <nmartini.dev@gmail.com>
   SPDX-License-Identifier: Apache-2.0 -/
module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# A partial exponent for Erdős problem 568

The main result is `E568.erdos_568_partial`. It uses the two-color vertex Ramsey number
and the precise clique test of Erdős, Faudree, Rousseau and Schelp [EFRS93].

Daniel Seijo (palmentropyc/erdos-568-c, 0a4feea) obtained the exponent 1.499 via
Demin's sparsification, Davis's nested embedding and the Fox–Sudakov method. We use
successive multipartite homomorphism counts for the finite forbidden graph, and give
a deletion-based proof of sparsification. Bibliographic details are in README.md.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace E568

/-! ## Fourth moments of ordered 4-tuples

The graph can have repeated entries in a column. This lets two applications of the
fourth-power mean inequality count all homomorphisms from K₄,₄ exactly. -/

variable {V : Type} (F : SimpleGraph V)

abbrev Col (V : Type) := Fin 4 → V

def cols (W : Finset V) : Finset (Col V) :=
  Fintype.piFinset (fun _ : Fin 4 => W)

@[simp] theorem mem_cols {W : Finset V} {x : Col V} : x ∈ cols W ↔ ∀ i, x i ∈ W :=
  Fintype.mem_piFinset

@[simp] theorem card_cols (W : Finset V) : (cols W).card = W.card ^ 4 := by
  simp [cols, Fintype.card_piFinset]

def nbr (W : Finset V) (x : Col V) : Finset V :=
  W.filter fun v => ∀ i, F.Adj v (x i)

def adjIn (W : Finset V) (v : V) : Finset V :=
  W.filter (F.Adj v)

def ordered (W : Finset V) := ∑ v ∈ W, (adjIn F W v).card

def bicount (W : Finset V) := ∑ x ∈ cols W, (nbr F W x).card ^ 4

lemma fourth {α : Type} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 4 ≤ s.card ^ 3 * ∑ i ∈ s, (f i) ^ 4 := by
  have sq (g : α → ℕ) : (∑ i ∈ s, g i) ^ 2 ≤ s.card * ∑ i ∈ s, (g i) ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) g
  calc
    _ = ((∑ i ∈ s, f i) ^ 2) ^ 2 := by ring
    _ ≤ (s.card * ∑ i ∈ s, f i ^ 2) ^ 2 := Nat.pow_le_pow_left (sq f) _
    _ = s.card ^ 2 * (∑ i ∈ s, f i ^ 2) ^ 2 := by rw [mul_pow]
    _ ≤ s.card ^ 2 * (s.card * ∑ i ∈ s, (f i ^ 2) ^ 2) :=
      Nat.mul_le_mul_left _ (sq (fun i => f i ^ 2))
    _ = _ := by simp_rw [← pow_mul]; ring

lemma countNbr (W : Finset V) :
    ∑ x ∈ cols W, (nbr F W x).card = ∑ v ∈ W, (adjIn F W v).card ^ 4 := by
  simp only [nbr, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← card_filter, ← card_cols]
  congr 1
  ext x
  simp [adjIn, forall_and]

lemma countBound (W : Finset V) :
    ordered F W ^ 16 ≤ W.card ^ 24 * bicount F W := by
  have h := fourth W (fun v => (adjIn F W v).card)
  rw [← countNbr] at h
  have g := fourth (cols W) (fun x => (nbr F W x).card)
  rw [card_cols] at g
  calc
    _ = ((∑ v ∈ W, (adjIn F W v).card) ^ 4) ^ 4 := by unfold ordered; ring
    _ ≤ (W.card ^ 3 * ∑ x ∈ cols W, (nbr F W x).card) ^ 4 :=
      Nat.pow_le_pow_left h _
    _ = (W.card ^ 3) ^ 4 * (∑ x ∈ cols W, (nbr F W x).card) ^ 4 := by rw [mul_pow]
    _ ≤ (W.card ^ 3) ^ 4 * ((W.card ^ 4) ^ 3 * bicount F W) := Nat.mul_le_mul_left _ g
    _ = _ := by ring

def Dense (L M : ℕ) : Prop :=
  ∀ W : Finset V, L ≤ W.card → W.card ^ 3 ≤ M * ordered F W

lemma Dense.localBound {F : SimpleGraph V} {L M : ℕ} (h : Dense F L M)
    (W : Finset V) (hw : L ≤ W.card) (hp : 0 < W.card) :
    W.card ^ 24 ≤ M ^ 16 * bicount F W := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 24)
  calc
    _ = (W.card ^ 3) ^ 16 := by ring
    _ ≤ (M * ordered F W) ^ 16 := Nat.pow_le_pow_left (h W hw) _
    _ = M ^ 16 * ordered F W ^ 16 := by rw [mul_pow]
    _ ≤ M ^ 16 * (W.card ^ 24 * bicount F W) := Nat.mul_le_mul_left _ (countBound F W)
    _ = _ := by ring

end E568

end

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace E568

/-! ## Successive multipartite counts

A k-column array has every edge between different columns. Conditioning on its first
k−1 columns leaves a fourth moment for one further column and a K₄,₄ count for two.
The ratio step discards bases that have too few common neighbors for the density input. -/

variable {V : Type} [Fintype V] (F : SimpleGraph V) {k : ℕ}

abbrev Grid (V : Type) (k : ℕ) := Fin k → Col V

def grids (k : ℕ) : Finset (Grid V k) :=
  univ.filter fun A => ∀ i j, i ≠ j → ∀ u v, F.Adj (A i u) (A j v)

@[simp] lemma mem_grids (A : Grid V k) :
    A ∈ grids F k ↔ ∀ i j, i ≠ j → ∀ u v, F.Adj (A i u) (A j v) := by
  simp [grids]

def base (A : Grid V k) : Finset V :=
  univ.filter fun v => ∀ i j, F.Adj v (A i j)

@[simp] lemma mem_base {A : Grid V k} {v : V} :
    v ∈ base F A ↔ ∀ i j, F.Adj v (A i j) := by simp [base]

def prepend (x : Col V) (A : Grid V k) : Grid V (k + 1) := Fin.cons x A

omit [Fintype V] in
@[simp] lemma prepend_zero (x : Col V) (A : Grid V k) : prepend x A 0 = x := rfl
omit [Fintype V] in
@[simp] lemma prepend_succ (x : Col V) (A : Grid V k) (i : Fin k) :
    prepend x A i.succ = A i := rfl

lemma prepend_iff (x : Col V) (A : Grid V k) :
    prepend x A ∈ grids F (k+1) ↔ A ∈ grids F k ∧ x ∈ cols (base F A) := by
  rw [mem_grids, mem_grids, mem_cols]
  constructor
  · intro h
    exact ⟨fun i j ne => h i.succ j.succ (by simpa using ne),
      fun u => (mem_base F).2 fun i => h 0 i.succ (Ne.symm (Fin.succ_ne_zero i)) u⟩
  rintro ⟨h, hx⟩ i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun ne => (ne rfl).elim
  · exact fun _ u v => (mem_base F).1 (hx u) _ v
  · exact fun _ u v => ((mem_base F).1 (hx v) _ u).symm
  · exact fun ne => h _ _ (fun eq => ne (congrArg Fin.succ eq))

lemma base_prepend (x : Col V) (A : Grid V k) :
    base F (prepend x A) = nbr F (base F A) x := by
  ext v
  simp only [mem_base, nbr, mem_filter]
  constructor
  · intro h
    exact ⟨fun i => h i.succ, h 0⟩
  · rintro ⟨h, hx⟩ i
    cases i using Fin.cases
    exact hx
    exact h _

lemma sum_split (f : Grid V (k+1) → ℕ) :
    ∑ A ∈ grids F (k+1), f A =
    ∑ A ∈ grids F k, ∑ x ∈ cols (base F A), f (prepend x A) := by
  rw [sum_sigma']
  symm
  refine sum_bij' (fun p _ => prepend p.2 p.1) (fun A _ => ⟨Fin.tail A, A 0⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact (prepend_iff F _ _).2 (mem_sigma.1 hp)
  · intro A hA
    apply mem_sigma.2
    apply (prepend_iff F _ _).1
    simpa [prepend, Fin.cons_self_tail] using hA
  · intro p _
    rfl
  · intro A _
    exact Fin.cons_self_tail A
  · intro p _
    rfl

abbrev C (k : ℕ) := (grids F k).card

lemma count_one (k : ℕ) :
    C F (k+1) = ∑ A ∈ grids F k, (base F A).card ^ 4 := by
  simpa [C] using sum_split F (k := k) (fun _ => 1)

lemma count_two (k : ℕ) :
    C F (k+2) = ∑ A ∈ grids F k, bicount F (base F A) := by
  rw [count_one, sum_split]
  simp only [base_prepend, bicount]

lemma count_zero : C F 0 = 1 := by
  have he : grids F 0 = univ := eq_univ_of_forall fun A => (mem_grids F A).2 fun i => Fin.elim0 i
  simp [C, he]

lemma count_start : C F 1 = Fintype.card V ^ 4 := by
  have he : grids F 1 = univ := by ext A; simp
  simp [C, he, Grid, Col]

lemma ratio {L M a b : ℕ} (h : Dense F L M) (hM : 0 < M) (ha : 0 < a) (hL : L ≤ a)
    (step : 4*b*M^4 ≤ a^5) (prev : (2*a)^4 * C F k ≤ C F (k+1)) :
    (2*b)^4 * C F (k+1) ≤ C F (k+2) := by
  have point (W : Finset V) :
      (4*b)^4 * W.card^4 ≤ bicount F W + (4*b)^4 * a^4 := by
    rcases le_total W.card a with hsmall | hbig
    · exact le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall 4))
    apply le_add_right
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hM 16)
    calc
      _ = (4*b*M^4)^4 * W.card^4 := by ring
      _ ≤ (W.card^5)^4 * W.card^4 := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (step.trans (Nat.pow_le_pow_left hbig 5)) 4)
      _ = W.card^24 := by ring
      _ ≤ _ := h.localBound W (hL.trans hbig) (ha.trans_le hbig)
  have total : (4*b)^4 * C F (k+1) ≤ C F (k+2) + C F k * ((4*b)^4 * a^4) := by
    rw [count_one, count_two, mul_sum]
    simpa only [sum_add_distrib, sum_const, smul_eq_mul, C] using
      sum_le_sum (s := grids F k) (fun A _ => point (base F A))
  have deficit := Nat.mul_le_mul_left (b^4) prev
  linarith only [total, deficit, Nat.zero_le (b^4 * C F (k+1))]

lemma growth {L M a b c d : ℕ} (h : Dense F L M) (hM : 0 < M) (hL : 0 < L)
    (ha : L ≤ a) (hb : L ≤ b) (hc : L ≤ c)
    (n : 2*a ≤ Fintype.card V) (ab : 4*b*M^4 ≤ a^5) (bc : 4*c*M^4 ≤ b^5)
    (cd : 4*d*M^4 ≤ c^5) :
    0 < C F 3 ∧ (2*d)^4 * C F 3 ≤ C F 4 := by
  have h1 : (2*a)^4 * C F 0 ≤ C F 1 := by
    rw [count_zero, count_start, mul_one]
    exact Nat.pow_le_pow_left n _
  have pa := hL.trans_le ha
  have pb := hL.trans_le hb
  have pc := hL.trans_le hc
  have h2 := ratio F h hM pa ha ab h1
  have h3 := ratio F h hM pb hb bc h2
  have h4 := ratio F h hM pc hc cd h3
  have p0 : 0 < C F 0 := by rw [count_zero]; decide
  have p1 : 0 < C F 1 := lt_of_lt_of_le (by positivity) h1
  have p2 : 0 < C F 2 := lt_of_lt_of_le (by positivity) h2
  exact ⟨lt_of_lt_of_le (by positivity) h3, h4⟩

end E568

end

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace E568

/-! ## Bad columns

Fix all columns except i and a set of at most three vertices. A failed extension
forces the four entries of i into the same set of fewer than h vertices. Sum over
three optional vertex labels to include the empty set and all smaller sets. -/

variable {V : Type} [Fintype V] (F : SimpleGraph V) {k : ℕ}

abbrev Code (V : Type) := Fin 3 → Option V

def readCode (q : Code V) : Finset V := (univ.image q).eraseNone

omit [Fintype V] in
lemma encode (T : Finset V) (ht : T.card ≤ k) :
    ∃ q : Fin k → Option V, ∀ v, v ∈ T ↔ ∃ i, q i = some v := by
  induction k generalizing T with
  | zero =>
    have : T = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
    subst T
    exact ⟨fun _ => none, by simp⟩
  | succ k ih =>
    by_cases h : T.Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨q,hq⟩ := ih (T.erase x) (by rw [card_erase_of_mem hx]; omega)
      refine ⟨Fin.cons (some x) q, fun v => ?_⟩
      constructor
      · intro hv
        by_cases e : v = x
        · exact ⟨0, by subst v; rfl⟩
        obtain ⟨i,hi⟩ := (hq v).1 (mem_erase.mpr ⟨e,hv⟩)
        exact ⟨i.succ, hi⟩
      · rintro ⟨i,hi⟩
        cases i using Fin.cases with
        | zero =>
          have e : x = v := Option.some.inj hi
          exact e ▸ hx
        | succ i => exact (mem_erase.1 ((hq v).2 ⟨i,hi⟩)).2
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨fun _ => none, by simp⟩

omit [Fintype V] in
lemma exists_code (T : Finset V) (ht : T.card ≤ 3) : ∃ q : Code V, readCode q = T := by
  obtain ⟨q,hq⟩ := encode T ht
  exact ⟨q, by ext v; simp [readCode, hq]⟩

def part (B : Grid V 4) (i : Fin 4) := base F (i.removeNth B)

lemma part_adj {B : Grid V 4} {i j : Fin 4} {v : V} (hv : v ∈ part F B i) (hj : j ≠ i) :
    ∀ u, F.Adj v (B j u) := by
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
  exact (mem_base F).1 hv l

def choices (A : Grid V 3) (T : Finset V) :=
  (base F A).filter fun v => ∀ y ∈ T, F.Adj v y

def Rich (B : Grid V 4) (h : ℕ) : Prop :=
  ∀ (i : Fin 4) (T : Finset V), T.card ≤ 3 → (∀ y ∈ T, ∀ u, F.Adj y (B i u)) →
    h ≤ (choices F (i.removeNth B) T).card

def bad (h : ℕ) (i : Fin 4) (q : Code V) : Finset (Grid V 4) :=
  (grids F 4).filter fun B =>
    (choices F (i.removeNth B) (readCode q)).card < h ∧
    B i ∈ cols (choices F (i.removeNth B) (readCode q))

lemma bad_bound (h : ℕ) (i : Fin 4) (q : Code V) :
    (bad F h i q).card ≤ h^4 * C F 3 := by
  refine card_le_mul_card_image_of_maps_to (f := fun B : Grid V 4 => i.removeNth B)
    (t := grids F 3) ?_ _ ?_
  · intro B hB
    have hg := (mem_grids F B).1 (mem_filter.1 hB).1
    exact (mem_grids F _).2 fun j l ne => hg _ _ (Fin.succAbove_right_injective.ne ne)
  · intro A _
    let D := choices F A (readCode q)
    by_cases hd : D.card < h
    · apply le_trans _ (show (cols D).card ≤ h^4 by
        rw [card_cols]; exact Nat.pow_le_pow_left hd.le _)
      refine card_le_card_of_injOn (fun B => B i) ?_ ?_
      · intro B hB
        obtain ⟨hb,rfl⟩ := mem_filter.1 hB
        exact (mem_filter.1 hb).2.2
      · intro B hB B' hB' e
        have eq := (mem_filter.1 hB).2.trans (mem_filter.1 hB').2.symm
        exact (i.insertNth_self_removeNth B).symm.trans
          (by rw [eq, show B i = B' i from e, Fin.insertNth_self_removeNth])
    · have he : {B ∈ bad F h i q | i.removeNth B = A} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro B hb
        obtain ⟨hm,he⟩ := mem_filter.1 hb
        have hsmall := (mem_filter.1 hm).2.1
        rw [he] at hsmall
        exact hd hsmall
      rw [he, card_empty]
      exact Nat.zero_le _

lemma rich_exists (h : ℕ)
    (hc : 4 * (Fintype.card V + 1)^3 * h^4 * C F 3 < C F 4) :
    ∃ B ∈ grids F 4, Rich F B h := by
  by_contra hn
  let S := univ.biUnion fun i => univ.biUnion (bad F h i)
  have incl : grids F 4 ⊆ S := by
    intro B hB
    have hr : ¬ Rich F B h := fun hr => hn ⟨B,hB,hr⟩
    unfold Rich at hr
    push Not at hr
    obtain ⟨i,T,ht,hadj,hs⟩ := hr
    obtain ⟨q,rfl⟩ := exists_code T ht
    refine mem_biUnion.2 ⟨i,mem_univ _,mem_biUnion.2 ⟨q,mem_univ _,
      mem_filter.2 ⟨hB,hs,mem_cols.2 fun u => ?_⟩⟩⟩
    exact mem_filter.2 ⟨(mem_base F).2 fun j =>
      (mem_grids F B).1 hB i _ (i.succAbove_ne j).symm u,
      fun y hy => (hadj y hy u).symm⟩
  apply hc.not_ge
  calc
    C F 4 ≤ S.card := card_le_card incl
    _ ≤ ∑ i : Fin 4, (univ.biUnion (bad F h i)).card := card_biUnion_le
    _ ≤ ∑ _ : Fin 4, ∑ _ : Code V, h^4 * C F 3 :=
      sum_le_sum fun i _ => card_biUnion_le.trans (sum_le_sum fun q _ => bad_bound F h i q)
    _ = _ := by simp [Code, Fintype.card_option]; ring

end E568

end

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace E568

/-! ## Embedding the forbidden graph

When extending in a degeneracy order there is a column unused by the at most three
previous neighbors. Richness supplies at least as many candidates as the graph has
vertices. The columns need not give disjoint candidate sets. -/

variable {V : Type} [Fintype V] (F : SimpleGraph V)

variable {U : Type} [Fintype U] (G : SimpleGraph U)

def Degenerate (G : SimpleGraph U) : Prop :=
  ∀ S : Finset U, S.Nonempty → ∃ x ∈ S, (adjIn G S x).card ≤ 3

def PartialMap (B : Grid V 4) (S : Finset U) (f : U → V) (col : U → Fin 4) : Prop :=
  Set.InjOn f S ∧ (∀ x ∈ S, f x ∈ part F B (col x)) ∧
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → F.Adj (f x) (f y)

lemma extend_map {B : Grid V 4} (rich : Rich F B (Fintype.card U))
    (S : Finset U) (x : U) (hx : x ∉ S) (hd : (adjIn G S x).card ≤ 3)
    {f : U → V} {col : U → Fin 4} (partialMap : PartialMap F G B S f col) :
    ∃ g c, PartialMap F G B (insert x S) g c := by
  obtain ⟨inj,mem,adj⟩ := partialMap
  let T := adjIn G S x
  have hcol : (T.image col).card < (univ : Finset (Fin 4)).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (card_image_le.trans hd) (by decide)
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hcol
  have hsize := rich i (T.image f) (card_image_le.trans hd) (by
    intro v hv u
    obtain ⟨y,hy,rfl⟩ := mem_image.1 hv
    have ne : i ≠ col y := fun e => hi (mem_image.2 ⟨y,hy,e.symm⟩)
    exact part_adj F (mem y (mem_filter.1 hy).1) ne u)
  have hused : (S.image f).card < Fintype.card U :=
    lt_of_le_of_lt card_image_le (card_lt_univ_of_notMem hx)
  obtain ⟨v,hv,fresh⟩ := exists_mem_notMem_of_card_lt_card (hused.trans_le hsize)
  obtain ⟨hvbase,hvadj⟩ := mem_filter.1 hv
  have diff (y : U) (hy : y ∈ S) : f y ≠ v := fun e => fresh (mem_image.2 ⟨y,hy,e⟩)
  have old (y : U) (hy : y ∈ S) : y ≠ x := fun e => hx (e ▸ hy)
  have touch (y : U) (hy : y ∈ S) (ha : G.Adj x y) : F.Adj v (f y) :=
    hvadj _ (mem_image.2 ⟨y,mem_filter.2 ⟨hy,ha⟩,rfl⟩)
  refine ⟨Function.update f x v, Function.update col x i, ?_, ?_, ?_⟩
  · intro y hy z hz e
    rcases mem_insert.1 hy with e₁ | hy' <;> rcases mem_insert.1 hz with e₂ | hz'
    · exact e₁.trans e₂.symm
    · subst y
      rw [Function.update_self, Function.update_of_ne (old _ hz')] at e
      exact (diff _ hz' e.symm).elim
    · subst z
      rw [Function.update_of_ne (old _ hy'), Function.update_self] at e
      exact (diff _ hy' e).elim
    · rw [Function.update_of_ne (old _ hy'), Function.update_of_ne (old _ hz')] at e
      exact inj hy' hz' e
  · intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · rw [Function.update_self, Function.update_self]
      exact hvbase
    · rw [Function.update_of_ne (old _ hy), Function.update_of_ne (old _ hy)]
      exact mem y hy
  · intro y hy z hz edge
    rcases mem_insert.1 hy with e₁ | hy' <;> rcases mem_insert.1 hz with e₂ | hz'
    · exact (edge.ne (e₁.trans e₂.symm)).elim
    · subst y
      rw [Function.update_self, Function.update_of_ne (old _ hz')]
      exact touch _ hz' edge
    · subst z
      rw [Function.update_of_ne (old _ hy'), Function.update_self]
      exact (touch _ hy' edge.symm).symm
    · rw [Function.update_of_ne (old _ hy'), Function.update_of_ne (old _ hz')]
      exact adj _ hy' _ hz' edge

lemma embed [Nonempty V] {B : Grid V 4} (rich : Rich F B (Fintype.card U))
    (deg : Degenerate G) : G.IsContained F := by
  have build (S : Finset U) : ∃ f c, PartialMap F G B S f c := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hs : S.Nonempty
      · obtain ⟨x,hx,hd⟩ := deg S hs
        obtain ⟨f,c,hfc⟩ := ih (S.erase x) (erase_ssubset hx)
        have hsub : adjIn G (S.erase x) x ⊆ adjIn G S x := filter_subset_filter _ (erase_subset _ _)
        have step := extend_map F G rich _ x (notMem_erase x S) ((card_le_card hsub).trans hd) hfc
        rwa [insert_erase hx] at step
      · rw [not_nonempty_iff_eq_empty.mp hs]
        exact ⟨fun _ => Classical.arbitrary V,fun _ => 0, by simp [PartialMap]⟩
  obtain ⟨f,c,inj,_,adj⟩ := build univ
  exact ⟨⟨⟨f, fun {a b} h => adj a (mem_univ _) b (mem_univ _) h⟩,
    fun {a b} => inj (mem_univ _) (mem_univ _)⟩⟩

theorem finite_forcing {L M a b c d : ℕ} (h : Dense F L M) (hM : 0 < M) (hL : 0 < L)
    (ha : L ≤ a) (hb : L ≤ b) (hc : L ≤ c)
    (n : 2*a ≤ Fintype.card V) (ab : 4*b*M^4 ≤ a^5) (bc : 4*c*M^4 ≤ b^5)
    (cd : 4*d*M^4 ≤ c^5) (deg : Degenerate G)
    (last : 4 * (Fintype.card V + 1)^3 * (Fintype.card U)^4 < (2*d)^4) :
    G.IsContained F := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p3,g4⟩ := growth F h hM hL ha hb hc n ab bc cd
  obtain ⟨B,_,rich⟩ := rich_exists F (Fintype.card U)
    ((Nat.mul_lt_mul_of_pos_right last p3).trans_le g4)
  exact embed F G rich deg

end E568

end

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace E568

/-! ## Integer exponents

With q = k^10, take 2 q^497000 host vertices for up to q^332000 target edges.
The four comparison scales are q raised to 497000, 492995, 472970 and 372845.
The final comparison uses 4 · 372845 > 3 · 497000 + 5. The assumption Threshold
introduced here is proved below in threshold_of_test. -/

variable {V : Type} [Fintype V] (F : SimpleGraph V)

variable {U : Type} [Fintype U] (G : SimpleGraph U)

lemma block_step {q a b : ℕ} (hq : 4 ≤ q) (e : 1 + b + 498001*4 ≤ a*5) :
    4 * q^b * (q^498001)^4 ≤ (q^a)^5 := by
  calc
    _ ≤ q^1 * q^b * (q^498001)^4 := by
        rw [pow_one]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq)
    _ = q^(1+b+498001*4) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ q^(a*5) := Nat.pow_le_pow_right (by omega) e
    _ = _ := pow_mul _ _ _

lemma block_end {q h : ℕ} (hq : 128 ≤ q) (hh : h ≤ q) :
    4 * (2*q^497000 + 1)^3 * h^4 < (2*q^372845)^4 := by
  have hp : 1 < q := by omega
  have hone := Nat.one_le_pow 497000 q (by omega)
  calc
    _ ≤ 4 * (3*q^497000)^3 * q^4 := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)) (Nat.pow_le_pow_left hh 4)
    _ = 108 * q^(497000*3) * q^4 := by rw [mul_pow, pow_mul]; ring
    _ ≤ q^1 * q^(497000*3) * q^4 := by
      rw [pow_one]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = q^(1+497000*3+4) := by rw [← pow_add, ← pow_add]
    _ < q^(372845*4) := Nat.pow_lt_pow_right hp (by decide)
    _ ≤ (2*q^372845)^4 := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _

theorem power_forcing {q : ℕ} (hq : 128 ≤ q) (hh : Fintype.card U ≤ q)
    (n : Fintype.card V = 2*q^497000) (h : Dense F (8*q^340000) (q^498001))
    (deg : Degenerate G) : G.IsContained F := by
  have hp : 0 < q := by omega
  have hw (a : ℕ) (ha : 340001 ≤ a) : 8*q^340000 ≤ q^a := by
    calc
      _ ≤ q^1 * q^340000 := by rw [pow_one]; exact Nat.mul_le_mul_right _ (by omega)
      _ = q^340001 := (pow_add q 1 340000).symm
      _ ≤ q^a := Nat.pow_le_pow_right hp ha
  have h4 : 4 ≤ q := by omega
  exact finite_forcing F G (a := q^497000) (b := q^492995) (c := q^472970) (d := q^372845)
    h (by positivity) (by positivity) (hw _ (by decide)) (hw _ (by decide)) (hw _ (by decide))
    n.ge (block_step h4 (by decide)) (block_step h4 (by decide)) (block_step h4 (by decide))
    deg (by rw [n]; exact block_end hq hh)

def Threshold (G : SimpleGraph U) (t : ℕ) : Prop :=
  ∀ (k : ℕ), t ≤ k → ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    (∀ v, 0 < H.degree v) → H.edgeSet.ncard ≤ (k^10)^332000 →
    ∀ F : SimpleGraph (Fin (2*(k^10)^497000)), ¬ G.IsContained F → ¬ H.IsContained Fᶜ →
      Dense F (8*(k^10)^340000) ((k^10)^498001)

lemma scale_bound {t k : ℕ} (ht : Threshold G t) (hk : t ≤ k) (hk' : 128 ≤ k)
    (hu : Fintype.card U ≤ k) (deg : Degenerate G)
    {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hd : ∀ v, 0 < H.degree v) (he : H.edgeSet.ncard ≤ (k^10)^332000) :
    graphRamsey G H ≤ 2*(k^10)^497000 := by
  apply Nat.sInf_le
  intro F
  by_contra hn
  obtain ⟨hg,hh⟩ := not_or.mp hn
  have hpow := Nat.le_self_pow (n := 10) (by decide) k
  exact hg (power_forcing F G (hk'.trans hpow) (hu.trans hpow) (Fintype.card_fin _)
    (ht k hk n H hd he F hg hh) deg)

def Bound (G : SimpleGraph U) : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    (∀ v, 0 < H.degree v) → 0 < H.edgeSet.ncard →
    (graphRamsey G H)^332 ≤ K * H.edgeSet.ncard^497

theorem improved (deg : Degenerate G) {t : ℕ} (ht : Threshold G t) : Bound G := by
  let r := t + 128 + Fintype.card U
  refine ⟨2^332 * (r^3320000)^497, ?_⟩
  intro n H inst hd he
  let m := H.edgeSet.ncard
  have hm : 0 < m := he
  have hr : 2 ≤ r := by unfold r; omega
  have hex : ∃ k : ℕ, r ≤ k ∧ m ≤ k^3320000 :=
    ⟨r + m, by omega, (Nat.le_add_left _ _).trans (Nat.le_self_pow (by decide) _)⟩
  let k := Nat.find hex
  obtain ⟨hkr,hkm⟩ : r ≤ k ∧ m ≤ k^3320000 := Nat.find_spec hex
  have bound : k^3320000 ≤ r^3320000 * m := by
    by_cases h : k = r
    · rw [h]; exact Nat.le_mul_of_pos_right _ hm
    have low : (k-1)^3320000 < m := by
      by_contra! hlow
      exact Nat.find_min hex (m := k-1) (show k-1 < k by omega) ⟨by omega,hlow⟩
    calc
      _ ≤ (r*(k-1))^3320000 := Nat.pow_le_pow_left
        (le_trans (show k ≤ 2*(k-1) by omega) (Nat.mul_le_mul_right _ hr)) _
      _ = r^3320000 * (k-1)^3320000 := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ low.le
  have scale := scale_bound G ht (k := k) (by unfold r at hkr; omega)
    (by unfold r at hkr; omega) (by unfold r at hkr; omega) deg H hd
    (by rw [← pow_mul]; exact hkm)
  calc
    _ ≤ (2*(k^10)^497000)^332 := Nat.pow_le_pow_left scale _
    _ = 2^332 * (k^3320000)^497 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    _ ≤ 2^332 * (r^3320000 * m)^497 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = _ := by rw [mul_pow, ← mul_assoc]

end E568

end

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace E568

/-! ## Independent tuples by deletion

Count injective tuples of length x. Summing over single-vertex deletions counts each
tuple exactly |S|−x times. For the upper estimate, either the tuple avoids v or it
uses v at one of its positions and avoids all its neighbors. This yields a polynomial
potential and avoids explicit estimates on the sizes of families of containers. -/

variable {V : Type} [Fintype V] (F : SimpleGraph V) {k : ℕ}

def independent (S : Finset V) : Prop := ∀ v ∈ S, ∀ w ∈ S, ¬ F.Adj v w

def Supply (s x : ℕ) : Prop :=
  ∀ S : Finset V, s ≤ S.card → ∃ A ⊆ S, 2*x ≤ A.card ∧ independent F A

def ind (S : Finset V) (x : ℕ) : Finset (Fin x → V) :=
  univ.filter fun p => Function.Injective p ∧ (∀ i, p i ∈ S) ∧ ∀ i j, ¬ F.Adj (p i) (p j)

@[simp] lemma mem_ind {S : Finset V} {x : ℕ} {p : Fin x → V} :
    p ∈ ind F S x ↔ Function.Injective p ∧ (∀ i, p i ∈ S) ∧ ∀ i j, ¬ F.Adj (p i) (p j) := by
  simp [ind]

lemma ind_le (S : Finset V) (x : ℕ) : (ind F S x).card ≤ S.card^x := by
  have sub : ind F S x ⊆ Fintype.piFinset (fun _ : Fin x => S) :=
    fun p hp => Fintype.mem_piFinset.2 (((mem_ind F).1 hp).2.1)
  simpa [Fintype.card_piFinset] using card_le_card sub

lemma ind_base {S A : Finset V} (ha : A ⊆ S) (hi : independent F A)
    (x : ℕ) (hx : 2*x ≤ A.card) : x^x ≤ (ind F S x).card := by
  let f (p : Fin x ↪ A) : Fin x → V := fun i => p i
  calc
    _ ≤ (A.card+1-x)^x := Nat.pow_le_pow_left (by omega) _
    _ ≤ A.card.descFactorial x := Nat.pow_sub_le_descFactorial _ _
    _ = (univ : Finset (Fin x ↪ A)).card := by
      rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
    _ ≤ _ := by
      refine card_le_card_of_injOn f ?_ ?_
      · intro p _
        exact (mem_ind F).2 ⟨fun _ _ h => p.injective (Subtype.ext h),
          fun i => ha (p i).property, fun i j => hi _ (p i).property _ (p j).property⟩
      · intro p _ q _ e
        ext i
        exact congrFun e i

lemma sum_erase (S : Finset V) (x : ℕ) :
    ∑ v ∈ S, (ind F (S.erase v) x).card = (ind F S x).card * (S.card-x) := by
  have sub (v : V) :
      ind F (S.erase v) x = (ind F S x).filter (fun p => v ∉ univ.image p) := by
    ext p
    simp [forall_and, ne_eq, and_assoc, and_left_comm, and_comm]
  simp_rw [sub, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _p ∈ ind F S x, (S.card - x) := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨inj,mem,_⟩ := (mem_ind F).1 hp
      have hsub : univ.image p ⊆ S := image_subset_iff.2 fun i _ => mem i
      rw [← card_filter]
      have he : {v ∈ S | v ∉ univ.image p} = S \ univ.image p := by ext v; simp
      rw [he, card_sdiff_of_subset hsub, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    _ = _ := by simp

lemma bern (n x : ℕ) (hn : 1 ≤ n) :
    (n-x)*n^x ≤ n*(n-1)^x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [pow_succ, pow_succ]
    have h : (n-(x+1))*n ≤ (n-x)*(n-1) := by
      by_cases h : x < n
      · rw [show n-x = n-(x+1)+1 by omega, add_mul, one_mul]
        nlinarith [show n-(x+1) ≤ n-1 by omega, show n-1+1=n by omega]
      · rw [show n-(x+1)=0 by omega, zero_mul]; exact Nat.zero_le _
    calc
      _ = ((n-(x+1))*n)*n^x := by ring
      _ ≤ ((n-x)*(n-1))*n^x := Nat.mul_le_mul_right _ h
      _ = (n-x)*n^x*(n-1) := by ring
      _ ≤ n*(n-1)^x*(n-1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

lemma ind_lower {s x : ℕ} (sup : Supply F s x) (sx : x ≤ s) (S : Finset V)
    (hs : s ≤ S.card) : (S.card*x)^x ≤ (ind F S x).card * s^x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : s = S.card
    · obtain ⟨A,ha,hx,hi⟩ := sup S hs
      rw [mul_comm S.card, mul_pow, ← h]
      exact Nat.mul_le_mul_right _ (ind_base F ha hi x hx)
    have hlt : s < S.card := by omega
    have e : S.card * ((S.card-1)*x)^x ≤ ((ind F S x).card * (S.card-x)) * s^x := by
      rw [← sum_erase, sum_mul]
      simpa only [sum_const, smul_eq_mul] using sum_le_sum (s := S) (f := fun _ => ((S.card-1)*x)^x)
        (g := fun v => (ind F (S.erase v) x).card * s^x) (fun v hv => by
          have step := ih (S.erase v) (erase_ssubset hv) (by rw [card_erase_of_mem hv]; omega)
          rwa [card_erase_of_mem hv] at step)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < S.card-x by omega)
    calc
      _ = ((S.card-x)*S.card^x)*x^x := by rw [mul_pow]; ring
      _ ≤ (S.card*(S.card-1)^x)*x^x := Nat.mul_le_mul_right _ (bern _ _ (by omega))
      _ = S.card * ((S.card-1)*x)^x := by rw [mul_pow]; ring
      _ ≤ _ := e
      _ = _ := by ring

lemma split_ind (S : Finset V) (x : ℕ) (v : V) :
    (ind F S (x+1)).card ≤ (ind F (S.erase v) (x+1)).card +
      (x+1) * (ind F (S \ adjIn F S v) x).card := by
  let pieces := fun i : Fin (x+1) => (ind F S (x+1)).filter (fun p => p i = v)
  have incl : ind F S (x+1) ⊆ ind F (S.erase v) (x+1) ∪ univ.biUnion pieces := by
    intro p hp
    obtain ⟨inj,mem,adj⟩ := (mem_ind F).1 hp
    by_cases h : ∃ i, p i = v
    · obtain ⟨i,hi⟩ := h
      exact mem_union.2 (.inr (mem_biUnion.2 ⟨i,mem_univ _,mem_filter.2 ⟨hp,hi⟩⟩))
    · exact mem_union.2 (.inl ((mem_ind F).2 ⟨inj,
        fun i => mem_erase.mpr ⟨fun e => h ⟨i,e⟩,mem i⟩, adj⟩))
  have piece (i : Fin (x+1)) :
      (pieces i).card ≤ (ind F (S \ adjIn F S v) x).card := by
    refine card_le_card_of_injOn (fun p : Fin (x+1) → V => i.removeNth p) ?_ ?_
    · intro p hp
      obtain ⟨hm,he⟩ := mem_filter.1 hp
      obtain ⟨inj,mem,adj⟩ := (mem_ind F).1 hm
      apply (mem_ind F).2
      refine ⟨inj.comp Fin.succAbove_right_injective, fun j => mem_sdiff.2 ⟨mem _,?_⟩,
        fun j l => adj _ _⟩
      intro h
      exact adj i (i.succAbove j) (he.symm ▸ (mem_filter.1 h).2)
    · intro p hp q hq e
      have eq := (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
      exact (i.insertNth_self_removeNth p).symm.trans
        (by rw [show i.removeNth p = i.removeNth q from e, eq, Fin.insertNth_self_removeNth])
  refine (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := univ) (fun i _ => piece i)

def Sparse (d : ℕ) (S : Finset V) := ∀ v ∈ S, d * (adjIn F S v).card ≤ S.card

lemma decay {d n m r : ℕ} (dpos : 0 < d) (h : d*m+n ≤ d*n) :
    (d+r)*m^r ≤ d*n^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have mn : m ≤ n := by
      exact Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) h) (by omega)
    rw [pow_succ, pow_succ]
    calc
      _ = ((d+(r+1))*m)*m^r := by ring
      _ ≤ ((d+r)*n)*m^r := Nat.mul_le_mul_right _ (by nlinarith)
      _ = ((d+r)*m^r)*n := by ring
      _ ≤ d*n^r*n := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

lemma inc_potential {n t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    (n-1)^t*n + n^t ≤ n^t*n := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [pow_succ (n-1), pow_succ n]
  have h := Nat.pow_le_pow_left (show n-1 ≤ n by omega) u
  calc
    _ ≤ n^u * (n-1) * n + n^u * n :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) _
    _ = n^u * n * (n-1+1) := by ring
    _ = _ := by rw [Nat.sub_add_cancel hn]

lemma ind_upper {Z : Finset V} {P d t x : ℕ} (ht : 0 < t)
    (loss : ∀ n m : ℕ, d*m+n ≤ d*n → x*P*m^t ≤ n^t)
    (bad : ∀ S ⊆ Z, Z.card ≤ S.card * P → ¬ Sparse F d S)
    (S : Finset V) (ns : 0 < S.card) (sub : S ⊆ Z) (j : ℕ) (hj : j ≤ x) :
    (ind F S j).card * P^j ≤ S.card^t * Z.card^j := by
  induction S using Finset.strongInductionOn generalizing j with
  | _ S ih =>
    by_cases sm : S.card * P < Z.card
    · calc
        _ ≤ S.card^j * P^j := Nat.mul_le_mul_right _ (ind_le F S j)
        _ ≤ Z.card^j := by rw [← mul_pow]; exact Nat.pow_le_pow_left sm.le _
        _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.pow_pos ns)
    have bg := bad S sub (le_of_not_gt sm)
    unfold Sparse at bg
    push Not at bg
    obtain ⟨v,hv,hd⟩ := bg
    have dz := card_le_card sub
    cases j with
    | zero => simpa using (ind_le F S 0).trans (by simpa using Nat.one_le_pow t _ ns)
    | succ j =>
      let W := S \ adjIn F S v
      have wcard : W.card = S.card - (adjIn F S v).card :=
        card_sdiff_of_subset (filter_subset _ _)
      have deg := card_le_card (show adjIn F S v ⊆ S from filter_subset _ _)
      have eq : W.card + (adjIn F S v).card = S.card := by omega
      have pos : 0 < (adjIn F S v).card := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h, mul_zero] at hd
        omega
      have wp : 0 < W.card := card_pos.mpr ⟨v, mem_sdiff.2 ⟨hv,
        fun h => ((mem_filter.1 h).2).ne rfl⟩⟩
      have decr : W ⊂ S := ⟨sdiff_subset, fun h => by have := card_le_card h; omega⟩
      have hdecay : (j+1)*P*W.card^t ≤ S.card^t := by
        apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right P hj))
        exact loss _ _ (by nlinarith [congrArg (d * ·) eq])
      have a := ih (S.erase v) (erase_ssubset hv) (by rw [card_erase_of_mem hv]; omega) ((erase_subset _ _).trans sub) _ hj
      rw [card_erase_of_mem hv] at a
      have b := ih W decr wp (decr.1.trans sub) j (by omega)
      have c : (j+1)*(ind F W j).card * P^(j+1) ≤ S.card^t * Z.card^j := by
        calc
          _ = (j+1)*P*((ind F W j).card * P^j) := by rw [pow_succ]; ring
          _ ≤ (j+1)*P*(W.card^t * Z.card^j) := Nat.mul_le_mul_left _ b
          _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hdecay
      calc
        _ ≤ ((ind F (S.erase v) (j+1)).card + (j+1)*(ind F W j).card) * P^(j+1) :=
          Nat.mul_le_mul_right _ (split_ind F S j v)
        _ ≤ (S.card-1)^t * Z.card^(j+1) + S.card^t * Z.card^j :=
          by rw [add_mul]; exact Nat.add_le_add a c
        _ ≤ _ := by
          have hinc := inc_potential ns ht
          have hpow := Nat.pow_le_pow_left (show S.card-1 ≤ S.card by omega) t
          have : (S.card-1)^t * Z.card + S.card^t ≤ S.card^t * Z.card := by
            nlinarith
          rw [pow_succ]
          exact (by convert Nat.mul_le_mul_right (Z.card^j) this using 1 <;> ring)

end E568

end

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace E568

/-! ## Sparsification

For Z as below, if every subset of size at least |Z|/k^1660006 has a vertex of
relative degree above k^(-1660001), the upper potential contradicts the supply of
independent tuples guaranteed by the clique bound. -/

variable {V : Type} [Fintype V] (F : SimpleGraph V) {k : ℕ}

lemma decay_scale (hk : 3320010 ≤ k) (n m : ℕ) (hm : k^1660001*m+n ≤ k^1660001*n) :
    k^1660004*k^1660006*m^(k^1660003) ≤ n^(k^1660003) := by
  have hp : 0 < k := by omega
  have hd : 0 < k^1660001 := pow_pos hp _
  have aux : k*m^(k^1660001*k) ≤ n^(k^1660001*k) := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (decay hd hm)
  have he : k^1660001*k*k = k^1660003 := by rw [← pow_succ, ← pow_succ]
  have hs := Nat.pow_le_pow_left aux k
  rw [mul_pow, ← pow_mul, ← pow_mul, he] at hs
  rw [← pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp hk)).trans hs

lemma sparse_set (hk : 6000000 ≤ k)
    (sup : Supply F (k^3320009) (k^1660004)) (Z : Finset V)
    (hz : k^3320009 ≤ Z.card) (hu : Z.card ≤ k^4970001) :
    ∃ S ⊆ Z, Z.card ≤ S.card * k^1660006 ∧ Sparse F (k^1660001) S := by
  by_contra hn
  push Not at hn
  have hp : 1 < k := by omega
  have hp' : 0 < k := by omega
  have nz : 0 < Z.card := (pow_pos hp' _).trans_le hz
  have upper := ind_upper F (P := k^1660006) (x := k^1660004) (pow_pos hp' 1660003)
    (decay_scale (by omega)) hn Z nz (Subset.refl _) _ le_rfl
  have lower := ind_lower F sup (Nat.pow_le_pow_right hp' (by decide)) Z hz
  have eq : k^1660004*k^1660006 = k^3320009*k := by rw [← pow_add, ← pow_succ]
  have comp : Z.card ^ (k^1660004) * k^(k^1660004) ≤ Z.card^(k^1660003) * Z.card^(k^1660004) := by
    calc
      _ = (Z.card*k^1660004)^(k^1660004) * (k^1660006)^(k^1660004) / (k^3320009)^(k^1660004) := by
        symm
        rw [← mul_pow, mul_assoc, eq, mul_comm (k^3320009), ← mul_assoc, mul_pow]
        rw [Nat.mul_div_cancel _ (pow_pos (pow_pos hp' _) _), mul_pow]
      _ ≤ ((ind F Z (k^1660004)).card * (k^3320009)^(k^1660004) * (k^1660006)^(k^1660004)) /
          (k^3320009)^(k^1660004) := Nat.div_le_div_right (Nat.mul_le_mul_right _ lower)
      _ = (ind F Z (k^1660004)).card * (k^1660006)^(k^1660004) := by
        rw [mul_right_comm, Nat.mul_div_cancel _ (pow_pos (pow_pos hp' _) _)]
      _ ≤ _ := upper
  have bound : k^(k^1660004) ≤ Z.card^(k^1660003) :=
    Nat.le_of_mul_le_mul_left (by rw [mul_comm (Z.card^(k^1660003))] at comp; exact comp)
      (pow_pos nz _)
  have lt : 4970001 * k^1660003 < k^1660004 := by
    rw [show (1660004 : ℕ) = 1660003+1 by rfl, pow_succ k 1660003, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hp' _)
  exact (Nat.pow_lt_pow_right hp lt).not_ge
    (by rw [pow_mul]; exact bound.trans (Nat.pow_le_pow_left hu _))

end E568

end

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace E568

/-! ## Embedding the target

Each target vertex gets a pool of host vertices. For a low-degree target vertex use
Z, and for a high-degree target vertex use a sparser subset S. The induction deletes
low-degree vertices first and finishes with a degeneracy estimate on the high group. -/

variable {V : Type} [Fintype V] (F : SimpleGraph V)

variable {U : Type} [Fintype U] (H : SimpleGraph U)

def Pools (X : U → Finset V) : Prop :=
  ∀ R : Finset U, R.Nonempty → ∃ x ∈ R,
    (∀ y ∈ R, X y ⊆ X x) ∧ 4 * R.card ≤ (X x).card ∧
    ∀ v ∈ X x, 4 * (adjIn H R x).card * (adjIn F (X x) v).card ≤ (X x).card

def Placed (X : U → Finset V) (R : Finset U) (f : U → V) : Prop :=
  Set.InjOn f R ∧ (∀ y ∈ R, f y ∈ X y) ∧
  ∀ y ∈ R, ∀ z ∈ R, H.Adj y z → Fᶜ.Adj (f y) (f z)

omit [Fintype V] in
lemma pools_embed [Nonempty V] (X : U → Finset V) (p : Pools F H X) : H.IsContained Fᶜ := by
  have build (R : Finset U) : ∃ f, Placed F H X R f := by
    induction R using Finset.strongInductionOn with
    | _ R ih =>
      by_cases hr : R.Nonempty
      · obtain ⟨x,hx,sub,hsize,deg⟩ := p R hr
        let T := R.erase x
        obtain ⟨f,inj,mem,adj⟩ := ih T (erase_ssubset hx)
        have pos := card_pos.mpr hr
        have xp : (X x).Nonempty := card_pos.mp (by omega)
        obtain ⟨v,hv,mx⟩ := exists_max_image (X x) (fun u => (adjIn F (X x) u).card) xp
        let N := adjIn H T x
        let B := N.biUnion fun y => adjIn F (X x) (f y)
        have bsize : B.card ≤ N.card * (adjIn F (X x) v).card := by
          apply card_biUnion_le.trans
          apply sum_le_card_nsmul
          intro y hy
          have ht : y ∈ T := (mem_filter.1 hy).1
          exact mx _ (sub y (mem_erase.1 ht).2 (mem y ht))
        have bn : N.card ≤ (adjIn H R x).card := card_le_card (filter_subset_filter _ (erase_subset _ _))
        have b4 : 4 * B.card ≤ (X x).card := by
          apply le_trans (Nat.mul_le_mul_left _ bsize)
          rw [← mul_assoc]
          exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bn)).trans (deg v hv)
        have u : (T.image f ∪ B).card < (X x).card := by
          have small := (card_image_le (f := f) (s := T)).trans (card_le_card (erase_subset x R))
          exact (card_union_le _ _).trans_lt (by omega)
        obtain ⟨a,ha,avoid⟩ := exists_mem_notMem_of_card_lt_card u
        have fresh (y) (hy : y ∈ T) : f y ≠ a :=
          fun e => avoid (mem_union.2 (.inl (mem_image.2 ⟨y,hy,e⟩)))
        have touch (y) (hy : y ∈ T) (e : H.Adj x y) : Fᶜ.Adj a (f y) := by
          refine ⟨(fresh y hy).symm,fun h => avoid (mem_union.2 (.inr ?_))⟩
          exact mem_biUnion.2 ⟨y,mem_filter.2 ⟨hy,e⟩,mem_filter.2 ⟨ha,h.symm⟩⟩
        have old (y) (hy : y ∈ R) (ne : y ≠ x) : y ∈ T := mem_erase.mpr ⟨ne,hy⟩
        refine ⟨Function.update f x a, ?_, ?_, ?_⟩
        · intro y hy z hz e
          by_cases ey : y = x <;> by_cases ez : z = x
          · exact ey.trans ez.symm
          · rw [ey,Function.update_self,Function.update_of_ne ez] at e
            exact (fresh z (old _ hz ez) e.symm).elim
          · rw [ez,Function.update_self,Function.update_of_ne ey] at e
            exact (fresh y (old _ hy ey) e).elim
          · rw [Function.update_of_ne ey,Function.update_of_ne ez] at e
            exact inj (old _ hy ey) (old _ hz ez) e
        · intro y hy
          by_cases ey : y = x
          · rw [ey,Function.update_self]; exact ha
          rw [Function.update_of_ne ey]
          exact mem _ (old _ hy ey)
        · intro y hy z hz e
          by_cases ey : y = x <;> by_cases ez : z = x
          · exact (e.ne (ey.trans ez.symm)).elim
          · rw [ey,Function.update_self,Function.update_of_ne ez]
            exact touch z (old _ hz ez) (ey ▸ e)
          · rw [ez,Function.update_self,Function.update_of_ne ey]
            exact (touch y (old _ hy ey) (ez ▸ e.symm)).symm
          · rw [Function.update_of_ne ey,Function.update_of_ne ez]
            exact adj _ (old _ hy ey) _ (old _ hz ez) e
      · rw [not_nonempty_iff_eq_empty.mp hr]
        exact ⟨fun _ => Classical.arbitrary V,by simp [Placed]⟩
  obtain ⟨f,inj,_,adj⟩ := build univ
  exact ⟨⟨⟨f, fun {a b} h => adj a (mem_univ _) b (mem_univ _) h⟩,
    fun {a b} => inj (mem_univ _) (mem_univ _)⟩⟩

omit [Fintype U] in
lemma adj_in_le (R : Finset U) (x : U) : adjIn H R x ⊆ R := filter_subset _ _
omit [Fintype U] in
lemma adj_in_adj {R : Finset U} {x y : U} (h : y ∈ adjIn H R x) : H.Adj x y := (mem_filter.1 h).2

variable [DecidableRel H.Adj]

lemma degree_sub (R : Finset U) (x : U) : (adjIn H R x).card ≤ H.degree x := by
  rw [← H.card_neighborFinset_eq_degree x]
  exact card_le_card fun y hy => (H.mem_neighborFinset _ _).2 (adj_in_adj H hy)

lemma sum_deg_le (R : Finset U) : ∑ x ∈ R, H.degree x ≤ 2 * H.edgeSet.ncard := by
  have e : H.edgeFinset.card = H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, H.coe_edgeFinset]
  rw [← e, ← H.sum_degrees_eq_twice_card_edges]
  exact sum_le_sum_of_subset (subset_univ _)

/-- Recomputing this minimum after each deletion gives a square-root degeneracy
order even when the high-degree target set is very unbalanced. -/
lemma few_neighbors (R : Finset U) (hr : R.Nonempty) :
    ∃ x ∈ R, (adjIn H R x).card ^ 2 ≤ 2 * H.edgeSet.ncard := by
  obtain ⟨x,hx,mn⟩ := exists_min_image R (fun y => (adjIn H R y).card) hr
  refine ⟨x,hx,?_⟩
  have mass : R.card * (adjIn H R x).card ≤ 2 * H.edgeSet.ncard := by
    have low := sum_le_sum (s := R) (fun y hy => (mn y hy).trans (degree_sub H R y))
    simpa only [sum_const, smul_eq_mul] using low.trans (sum_deg_le H R)
  rw [sq]
  exact (Nat.mul_le_mul_right _ (card_le_card (adj_in_le H R x))).trans mass

omit [Fintype V] in
lemma two_scale [Nonempty V] {Z S : Finset V} {D m : ℕ} (sub : S ⊆ Z)
    (hd : ∀ v, 0 < H.degree v) (hm : H.edgeSet.ncard ≤ m^2) (hp : 0 < m)
    (big : 8*m^2 ≤ Z.card) (budget : 32*m^2*D ≤ Z.card*S.card)
    (lo : ∀ v ∈ Z, (adjIn F Z v).card ≤ D)
    (hi : Sparse F (8*m) S) : H.IsContained Fᶜ := by
  let A := univ.filter (fun x => Z.card ≤ 4 * H.degree x * D)
  let X := fun x => if x ∈ A then S else Z
  have ha : 4*A.card ≤ S.card := by
    have mass : A.card * Z.card ≤ 4 * (2*m^2) * D := by
      calc
        _ = ∑ _x ∈ A, Z.card := by simp
        _ ≤ ∑ x ∈ A, 4 * H.degree x * D := sum_le_sum fun x hx => (mem_filter.1 hx).2
        _ = 4 * (∑ x ∈ A, H.degree x) * D := by rw [← sum_mul, ← mul_sum]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          ((sum_deg_le H A).trans (Nat.mul_le_mul_left _ hm)))
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Z.card from lt_of_lt_of_le (by positivity) big)
    linarith only [mass,budget]
  apply pools_embed F H X
  intro R hr
  by_cases h : R ⊆ A
  · obtain ⟨x,hx,de⟩ := few_neighbors H R hr
    refine ⟨x,hx,?_ ,?_,?_⟩
    · intro y hy
      simp [X,h hx,h hy]
    · simpa only [X,h hx, ↓reduceIte] using (Nat.mul_le_mul_left 4 (card_le_card h)).trans ha
    · simp only [X,h hx, ↓reduceIte]
      intro v hv
      exact (Nat.mul_le_mul_right _ (show 4*(adjIn H R x).card ≤ 8*m by nlinarith)).trans (hi v hv)
  · obtain ⟨x,hx,hxa⟩ := not_subset.1 h
    have ex : X x = Z := by simp [X,hxa]
    refine ⟨x,hx,?_,?_,?_⟩
    · intro y _
      rw [ex]
      unfold X
      split
      · exact sub
      · exact Subset.refl _
    · rw [ex]
      have hR : R.card ≤ 2*m^2 := by
        simpa using (sum_le_sum (s := R) (fun y _ => hd y)).trans
          ((sum_deg_le H R).trans (Nat.mul_le_mul_left _ hm))
      omega
    · rw [ex]
      intro v hv
      have low : 4 * H.degree x * D < Z.card := lt_of_not_ge
        (fun h => hxa (mem_filter.2 ⟨mem_univ _,h⟩))
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (degree_sub H R x)) (lo v hv)).trans low.le

end E568

end

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace E568

/-! ## Density from failure of the blue embedding

Trim vertices of high red degree. If the initial set has too few edges, the sparse
subset of the trimmed set meets both size and degree bounds in two_scale. -/

variable {V : Type} [Fintype V] (F : SimpleGraph V) {k : ℕ}

omit [Fintype V] in
lemma trim (W : Finset V) {M : ℕ} (hm : 0 < M) (small : M * ordered F W < W.card ^ 3) :
    ∃ Z ⊆ W, W.card ≤ 2*Z.card ∧ ∃ D : ℕ, M*D ≤ 2*W.card^2 ∧
      ∀ v ∈ Z, (adjIn F Z v).card ≤ D := by
  let Z := W.filter (fun v => M * (adjIn F W v).card ≤ 2 * W.card^2)
  have size : W.card ≤ 2*Z.card := by
    by_contra! h
    have low : (W \ Z).card * (2*W.card^2) ≤ M * ordered F W := by
      calc
        _ = ∑ _v ∈ W \ Z, 2*W.card^2 := by simp
        _ ≤ ∑ v ∈ W \ Z, M * (adjIn F W v).card := by
          apply sum_le_sum
          intro v hv
          obtain ⟨mem,ne⟩ := mem_sdiff.1 hv
          exact (lt_of_not_ge (fun e => ne (mem_filter.2 ⟨mem,e⟩))).le
        _ ≤ _ := by
          rw [← mul_sum]
          exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset sdiff_subset)
    rw [card_sdiff_of_subset (show Z ⊆ W from filter_subset _ _)] at low
    have h' : W.card ≤ 2*(W.card-Z.card) := by omega
    exact small.not_ge (le_trans (by
      convert Nat.mul_le_mul_right (W.card^2) h' using 1 <;> ring) low)
  refine ⟨Z,filter_subset _ _,size,2*W.card^2 / M,Nat.mul_div_le _ _,?_⟩
  intro v hv
  apply le_trans (card_le_card (show adjIn F Z v ⊆ adjIn F W v from
    filter_subset_filter _ (filter_subset _ _)))
  exact (Nat.le_div_iff_mul_le hm).2 (by rw [mul_comm]; exact (mem_filter.1 hv).2)

lemma transfer_budget {z w s m D P M : ℕ} (p : 0 < P) (h : w ≤ 2*z) (hw : M*D ≤ 2*w^2)
    (hs : z ≤ s*P) (gap : 256 * m^2 * P ≤ M) :
    32*m^2*D ≤ z*s := by
  apply Nat.le_of_mul_le_mul_right _ p
  apply Nat.le_of_mul_le_mul_left _ (show (0:ℕ) < 8 by decide)
  calc
    _ = (256*m^2*P)*D := by ring
    _ ≤ M*D := Nat.mul_le_mul_right _ gap
    _ ≤ 2*w^2 := hw
    _ ≤ 2*(2*z)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = 8*(z*z) := by ring
    _ ≤ 8*(z*(s*P)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ = _ := by ring

theorem host_density [Nonempty V] (hk : 6000000 ≤ k) (nv : Fintype.card V = 2*(k^10)^497000)
    (sup : Supply F (k^3320009) (k^1660004))
    {U : Type} [Fintype U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (hd : ∀ v, 0 < H.degree v) (he : H.edgeSet.ncard ≤ (k^10)^332000)
    (no : ¬ H.IsContained Fᶜ) : Dense F (8*(k^10)^340000) ((k^10)^498001) := by
  intro W hw
  by_contra! h
  have hp : 0 < k := by omega
  obtain ⟨Z,sub,size,D,dd,lo⟩ := trim F W (by positivity) h
  have zl : k^3320009 ≤ Z.card := by
    have hpow : k^3320009 ≤ (k^10)^340000 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hp (by decide)
    omega
  have zu : Z.card ≤ k^4970001 := by
    apply (card_le_univ Z).trans
    rw [nv, ← pow_mul, pow_succ k 4970000, mul_comm _ k]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨S,ss,sz,hi⟩ := sparse_set F hk sup Z zl zu
  apply no
  apply two_scale F H (D := D) (m := k^1660000) ss hd
  · rw [← pow_mul] at he
    rw [← pow_mul]
    exact he
  · positivity
  · have hpow : 8*(k^1660000)^2 ≤ k^3320009 := by
      calc
        _ ≤ k^1 * (k^1660000)^2 := by rw [pow_one]; exact Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right hp (by decide)
    exact hpow.trans zl
  · refine transfer_budget (pow_pos hp _) size dd sz ?_
    calc
      _ ≤ k^1 * (k^1660000)^2 * k^1660006 := by
        rw [pow_one]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
        exact Nat.pow_le_pow_right hp (by decide)
  · exact lo
  · intro v hv
    have hk8 : 8*k^1660000 ≤ k^1660001 := by
      rw [pow_succ k 1660000, mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    exact (Nat.mul_le_mul_right _ hk8).trans (hi v hv)

end E568

end

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace E568

/-! ## The clique test and the infimum

A finite Ramsey argument first makes the defining set of the infimum nonempty.
Then any sufficiently large subset in a G-free graph contains the required independent
set. This proves Threshold and discharges the first structural input. -/

variable {V : Type} [Fintype V] (F : SimpleGraph V) {k : ℕ}

def mono (S : Finset V) (a : ℕ) :=
  ∃ A ⊆ S, a ≤ A.card ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → F.Adj x y

omit [Fintype V] in
lemma mono_zero (S : Finset V) : mono F S 0 := ⟨∅,empty_subset _,by simp⟩

omit [Fintype V] in
lemma mono_weaken {S T : Finset V} (h : T ⊆ S) {a} (p : mono F T a) : mono F S a := by
  obtain ⟨A,ha,r⟩ := p
  exact ⟨A,ha.trans h,r⟩

omit [Fintype V] in
lemma mono_step {S T : Finset V} {v : V} (hv : v ∈ S) (h : T ⊆ S)
    (star : ∀ y ∈ T, F.Adj v y) {a} (p : mono F T a) : mono F S (a+1) := by
  obtain ⟨A,ha,hc,cl⟩ := p
  have ne : v ∉ A := fun m => (star _ (ha m)).ne rfl
  refine ⟨insert v A,insert_subset hv (ha.trans h),by rw [card_insert_of_notMem ne]; omega,?_⟩
  intro x hx y hy d
  rcases mem_insert.1 hx with ex|mx <;> rcases mem_insert.1 hy with ey|my
  · exact (d (ex.trans ey.symm)).elim
  · exact ex.symm ▸ star _ (ha my)
  · exact ey.symm ▸ (star _ (ha mx)).symm
  · exact cl _ mx _ my d

omit [Fintype V] in
lemma finite_ramsey (a b : ℕ) (S : Finset V) (hs : 2^(a+b) ≤ S.card) :
    mono F S a ∨ mono Fᶜ S b := by
  induction a generalizing b S with
  | zero => exact Or.inl (mono_zero _ _)
  | succ a iha =>
    induction b generalizing S with
    | zero => exact Or.inr (mono_zero _ _)
    | succ b ihb =>
      obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hs)
      let T := S.erase v
      let R := T.filter (F.Adj v)
      let B := T.filter (fun y => ¬ F.Adj v y)
      have card : R.card + B.card = S.card - 1 :=
        (card_filter_add_card_filter_not (s := T) (F.Adj v)).trans (card_erase_of_mem hv)
      have sr : R ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
      have sb : B ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
      by_cases good : 2^(a+(b+1)) ≤ R.card
      · rcases iha (b+1) R good with cl|cl
        · exact Or.inl (mono_step F hv sr (fun y hy => (mem_filter.1 hy).2) cl)
        · exact Or.inr (mono_weaken _ sr cl)
      · have hb : 2^(a+1+b) ≤ B.card := by
          rw [show a+1+(b+1) = a+(b+1)+1 by omega, pow_succ] at hs
          rw [show a+1+b = a+(b+1) by omega]
          omega
        rcases ihb B hb with cl|cl
        · exact Or.inl (mono_weaken _ sb cl)
        · exact Or.inr (mono_step Fᶜ hv sb (fun y hy =>
            ⟨(mem_erase.1 (mem_filter.1 hy).1).1.symm,(mem_filter.1 hy).2⟩) cl)

variable {U : Type} [Fintype U] (G : SimpleGraph U)

omit [Fintype V] in
lemma mono_copy {S : Finset V} (cl : mono F S (Fintype.card U)) : G.IsContained F := by
  obtain ⟨A,_,hc,adj⟩ := cl
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card U ≤ Fintype.card A by simpa using hc)
  let g : U → V := fun x => f x
  have inj : Function.Injective g := fun _ _ e => f.injective (Subtype.ext e)
  exact ⟨⟨⟨g,fun {x y} e => adj _ (f x).property _ (f y).property (inj.ne e.ne)⟩,inj⟩⟩

lemma ramsey_at (H : SimpleGraph V) :
    ∀ C : SimpleGraph (Fin (graphRamsey G H)), G.IsContained C ∨ H.IsContained Cᶜ := by
  apply Nat.sInf_mem (s := {n | ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ})
  refine ⟨2^(Fintype.card U + Fintype.card V), ?_⟩
  intro C
  rcases finite_ramsey C (Fintype.card U) (Fintype.card V) univ (by simp) with cl|cl
  · exact Or.inl (mono_copy _ _ cl)
  · exact Or.inr (mono_copy _ _ cl)

def CliqueTest (G : SimpleGraph U) : Prop :=
  ∃ c₂ > (0 : ℝ), ∀ (n : ℕ),
      (SimpleGraph.graphRamsey G (SimpleGraph.completeGraph (Fin n)) : ℝ) ≤ c₂ * (n : ℝ) ^ 2

def SupplyAll (A : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (F : SimpleGraph V), ¬ G.IsContained F →
    ∀ (t : ℕ) (S : Finset V), A*t^2 ≤ S.card →
    ∃ B ⊆ S, t ≤ B.card ∧ independent F B

lemma from_clique (test : CliqueTest G) : ∃ A : ℕ, 0 < A ∧ SupplyAll G A := by
  obtain ⟨c,hc,bound⟩ := test
  obtain ⟨A,hA⟩ := exists_nat_gt c
  refine ⟨A,by exact_mod_cast hc.trans hA,?_⟩
  intro V inst F free t S hs
  let R := graphRamsey G (completeGraph (Fin t))
  have hr : R ≤ A*t^2 := by
    have h := (bound t).trans (mul_le_mul_of_nonneg_right hA.le (sq_nonneg _))
    exact_mod_cast h
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin R) ≤ Fintype.card S by simpa using hr.trans hs)
  let f : Fin R → V := fun x => i x
  have inj : Function.Injective f := fun _ _ e => i.injective (Subtype.ext e)
  let C := F.comap f
  rcases ramsey_at G (completeGraph (Fin t)) C with gg | gg
  · obtain ⟨g⟩ := gg
    exact (free ⟨⟨⟨fun x => f (g x), fun {x y} e => g.toHom.map_adj e⟩,
      inj.comp g.injective'⟩⟩).elim
  · obtain ⟨g⟩ := gg
    let j : Fin t → V := fun x => f (g x)
    refine ⟨univ.image j, image_subset_iff.2 (fun x _ => (i (g x)).property),
      by rw [card_image_of_injective _ (show Function.Injective j from inj.comp g.injective'),card_univ,Fintype.card_fin],?_⟩
    intro x hx y hy
    obtain ⟨u,_,rfl⟩ := mem_image.1 hx
    obtain ⟨v,_,rfl⟩ := mem_image.1 hy
    by_cases h : u = v
    · subst v; exact fun e => e.ne rfl
    · exact (g.toHom.map_adj ((top_adj _ _).2 h)).2

theorem threshold_of_test (test : CliqueTest G) : ∃ t, Threshold G t := by
  obtain ⟨A,_,supply⟩ := from_clique G test
  refine ⟨6000000 + 4*A, ?_⟩
  intro k hk n H inst hd he F free no
  have kp : 0 < k := by omega
  have : Nonempty (Fin (2*(k^10)^497000)) := Fin.pos_iff_nonempty.mp (by positivity)
  refine host_density F (by omega) (Fintype.card_fin _) ?_ H hd he no
  intro S hs
  apply supply _ F free _ S
  apply le_trans _ hs
  calc
    _ = (4*A)*k^(1660004*2) := by rw [mul_pow, pow_mul]; ring
    _ ≤ k^1*k^(1660004*2) := by rw [pow_one]; exact Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← pow_add]

theorem improved_degenerate (test : CliqueTest G) (deg : Degenerate G) : Bound G := by
  obtain ⟨_,ht⟩ := threshold_of_test G test
  exact improved G deg ht

end E568

end

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace E568

/-! ## Degeneracy by finite counting

Use one distinguished color out of r independently assigned to each unordered pair.
Count placements and colorings in either order. Removing one vertex per red placement
preserves enough vertices for the clique bound and contradicts the blue count.
Apply this to each nonempty induced subgraph of the fixed forbidden graph. -/

variable {V : Type} [Fintype V] (F : SimpleGraph V) {k : ℕ}

abbrev Painting (X : Type) (r : ℕ) := Sym2 X → Fin r

variable {X : Type} [Fintype X] {r : ℕ}

def hits (c : Painting X r) (P : Finset (Fin r)) : Finset (V → X) :=
  univ.filter fun f => Function.Injective f ∧ ∀ x y, F.Adj x y → c s(f x, f y) ∈ P

lemma hit_of (c : Painting X r) (P : Finset (Fin r)) (f : V → X)
    (inj : Function.Injective f) (h : ∀ x y, F.Adj x y → c s(f x, f y) ∈ P) :
    f ∈ hits F c P := mem_filter.2 ⟨mem_univ _,inj,h⟩

def edges (G : SimpleGraph V) := G.edgeSet.ncard

lemma card_edges : F.edgeFinset.card = edges F := by
  unfold edges
  rw [← Set.ncard_coe_finset, F.coe_edgeFinset]

lemma palette (D : Finset (Sym2 X)) (P : Finset (Fin r)) :
    (Fintype.piFinset (fun e => if e ∈ D then P else univ)).card * r ^ D.card =
    P.card ^ D.card * Fintype.card (Painting X r) := by
  rw [Fintype.card_piFinset]
  have sub : D ⊆ univ := subset_univ _
  have g : (univ.filter fun e => e ∉ D) = univ \ D := by ext; simp
  simp only [apply_ite Finset.card, card_univ, Fintype.card_fin, Painting, Fintype.card_fun]
  rw [prod_ite (fun _ => P.card) (fun _ => r), filter_mem_eq_inter, univ_inter, g,
    prod_const, prod_const, mul_assoc, ← pow_add, card_sdiff_of_subset sub,
    Nat.sub_add_cancel (card_le_card sub), card_univ]

lemma event_bound (P : Finset (Fin r)) (f : V → X) :
    (univ.filter fun c : Painting X r => f ∈ hits F c P).card * r ^ edges F ≤
      P.card ^ edges F * Fintype.card (Painting X r) := by
  by_cases inj : Function.Injective f
  · let D := F.edgeFinset.image (Sym2.map f)
    have d : D.card = edges F := (card_image_of_injective _ (Sym2.map.injective inj)).trans
      (card_edges F)
    rw [← d, ← palette D P]
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro c hc
    have hg := (mem_filter.1 (mem_filter.1 hc).2).2.2
    apply Fintype.mem_piFinset.2
    intro e
    by_cases h : e ∈ D
    · simp only [h, ↓reduceIte]
      obtain ⟨p,hp,rfl⟩ := mem_image.1 h
      induction p using Sym2.inductionOn with
      | _ x y => exact hg x y ((F.mem_edgeSet).1 (mem_edgeFinset.1 hp))
    · simp only [h, ↓reduceIte]; exact mem_univ _
  · have e : (univ.filter fun c : Painting X r => f ∈ hits F c P) = ∅ := by
      exact eq_empty_of_forall_notMem fun c h => inj (mem_filter.1 (mem_filter.1 h).2).2.1
    rw [e, card_empty, zero_mul]
    exact Nat.zero_le _

lemma expectation (P : Finset (Fin r)) :
    (∑ c : Painting X r, (hits F c P).card) * r ^ edges F ≤
      Fintype.card X ^ Fintype.card V * (P.card ^ edges F * Fintype.card (Painting X r)) := by
  have double :
      (∑ c : Painting X r, (hits F c P).card) =
      ∑ f : V → X, (univ.filter fun c : Painting X r => f ∈ hits F c P).card := by
    have filter_mem (T : Finset (V → X)) : (univ.filter fun p => p ∈ T) = T := by ext; simp
    conv_lhs => arg 2; ext c; rw [← filter_mem (hits F c P)]
    simp_rw [card_filter]
    rw [sum_comm]
  rw [double,sum_mul]
  simpa only [sum_const, smul_eq_mul,card_univ,Fintype.card_fun] using
    sum_le_sum (s := (univ : Finset (V → X))) (fun f _ => event_bound F P f)

lemma fraction (P : Finset (Fin r)) (L : ℕ) (hr : 0 < r)
    (test : 4 * (Fintype.card X)^Fintype.card V * P.card^edges F ≤ L * r ^ edges F) :
    4 * (∑ c : Painting X r, (hits F c P).card) ≤ L * Fintype.card (Painting X r) := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hr (edges F))
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left 4 (expectation F (X := X) P)).trans
  convert Nat.mul_le_mul_right (Fintype.card (Painting X r)) test using 1 <;> ring

def red (c : Painting X r) (p : Fin r) : SimpleGraph X where
  Adj x y := x ≠ y ∧ c s(x,y) = p
  symm := by constructor; intro x y h; exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma eliminate {A n k : ℕ} (h : SupplyAll F A) (v : V)
    (hp : A*k^2 ≤ n) (c : Painting X r) (nx : Fintype.card X = 2*n) (p : Fin r)
    (few : (hits F c {p}).card < n) :
    0 < (hits (completeGraph (Fin k)) c (univ.erase p)).card := by
  let R := red c p
  let S := univ \ ((hits F c {p}).image (fun f => f v))
  have hs : n ≤ S.card := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_univ,nx]
    have h' := card_image_le (s := hits F c {p}) (f := fun f => f v)
    omega
  let J := R.induce (↑S : Set X)
  have free : ¬ F.IsContained J := by
    rintro ⟨g⟩
    let f : V → X := fun x => g x
    have hit : f ∈ hits F c {p} := by
      refine hit_of F c _ f (fun _ _ he => g.injective' (Subtype.ext he)) ?_
      intro x y he
      have edge : R.Adj (f x) (f y) := g.toHom.map_adj he
      exact mem_singleton.mpr edge.2
    exact (mem_sdiff.1 (g v).property).2 (mem_image.2 ⟨f,hit,rfl⟩)
  obtain ⟨B,_,bc,bi⟩ := h _ J free k univ (by simpa using hp.trans hs)
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card B by simpa using bc)
  let f : Fin k → X := fun x => (i x).val.val
  have inj : Function.Injective f := fun _ _ he => i.injective (Subtype.ext (Subtype.ext he))
  refine card_pos.mpr ⟨f,hit_of _ _ _ f inj ?_⟩
  intro x y e
  exact mem_erase.mpr ⟨fun eq => bi _ (i x).property _ (i y).property ⟨inj.ne e.ne,eq⟩,mem_univ _⟩

lemma clique_edges (k : ℕ) : edges (completeGraph (Fin k)) = k * (k-1) / 2 := by
  change (⊤ : SimpleGraph (Fin k)).edgeSet.ncard = _
  have h := Set.ncard_coe_finset (⊤ : SimpleGraph (Fin k)).edgeFinset
  rw [coe_edgeFinset,card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    Nat.choose_two_right] at h
  exact h

lemma deletion {A n k : ℕ} (nx : Fintype.card X = 2*n) (sup : SupplyAll F A) (v : V)
    (hp : A*k^2 ≤ n) (hn : 0 < n) (hr : 0 < r)
    (redbd : 4 * (2*n)^(Fintype.card V) ≤ n * r^edges F)
    (bluebd : 4 * (2*n)^k * (r-1)^(k*(k-1)/2) ≤ r^(k*(k-1)/2)) : False := by
  let p : Fin r := ⟨0, hr⟩
  let T := Painting X r
  let a := fun c : T => (hits F c {p}).card
  let b := fun c : T => (hits (completeGraph (Fin k)) c (univ.erase p)).card
  have ra : 4 * (∑ c, a c) ≤ n * Fintype.card T := by
    refine fraction F (X := X) {p} n hr ?_
    simpa [nx] using redbd
  have rb : 4 * (∑ c, b c) ≤ 1 * Fintype.card T := by
    refine fraction (completeGraph (Fin k)) (X := X) (univ.erase p) 1 hr ?_
    simpa only [nx, Fintype.card_fin,clique_edges, card_erase_of_mem (mem_univ p),
      card_univ,one_mul] using bluebd
  have all (c : T) : n ≤ a c + n*b c := by
    by_cases small : a c < n
    · exact le_add_left (Nat.le_mul_of_pos_right _ (eliminate F sup v hp c nx p small))
    exact le_add_right (le_of_not_gt small)
  have low : Fintype.card T * n ≤ (∑ c, a c) + n * ∑ c, b c := by
    simpa only [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← mul_sum] using
      sum_le_sum (s := univ) (fun c _ => all c)
  have pos : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨fun _ => p⟩
  linarith only [low,ra,Nat.mul_le_mul_left n rb, Nat.mul_pos pos hn]

lemma random_red {A t e z r k n : ℕ} (a : 0 < A) (zz : 128*A ≤ z)
    (rr : r = z^(4*t)) (kk : k = 4*(r*z*z)) (nn : n = A*k^2) (de : 2*t ≤ e) :
    4 * (2*n)^t ≤ n*r^e := by
  have zp : 0 < z := by omega
  have rp : 0 < r := by rw [rr]; positivity
  have id : 2*n = (32*A)*z^4*r^2 := by rw [nn,kk]; ring
  have low : 4*r^2 ≤ n := by
    have rk : 2*r ≤ k := by
      rw [kk]
      have h := Nat.le_mul_of_pos_right r zp
      have g := Nat.le_mul_of_pos_right (r*z) zp
      omega
    calc
      _ = (2*r)^2 := by ring
      _ ≤ k^2 := Nat.pow_le_pow_left rk 2
      _ ≤ n := by rw [nn]; exact Nat.le_mul_of_pos_left _ a
  calc
    _ = 4*((32*A)^t * z^(4*t)) * r^(2*t) := by
      rw [id, mul_pow, mul_pow, pow_mul, pow_mul]; simp only [mul_assoc]
    _ ≤ 4*(z^t * z^(4*t)) * r^(2*t) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))
    _ ≤ 4*r^2 * r^(2*t) := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      rw [rr, ← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right zp (by omega)
    _ ≤ n*r^e := Nat.mul_le_mul low (Nat.pow_le_pow_right rp de)

lemma random_blue {A t z r k n : ℕ} (_a : 0 < A) (zz : 128*A ≤ z) (zt : 8*t+5 ≤ z)
    (rr : r = z^(4*t)) (kk : k = 4*(r*z*z)) (nn : n = A*k^2) :
    4*(2*n)^k*(r-1)^(k*(k-1)/2) ≤ r^(k*(k-1)/2) := by
  have zp : 0 < z := by omega
  have rp : 0 < r := by rw [rr]; positivity
  have kp : 0 < k := by rw [kk]; positivity
  have upper : 8*n ≤ z^z := by
    calc
      _ = 128*A * (r^2*z^4) := by rw [nn,kk]; ring
      _ ≤ z^1 * (r^2*z^4) := by rw [pow_one]; exact Nat.mul_le_mul_right _ zz
      _ ≤ z^z := by
        rw [rr, ← pow_mul, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right zp (by omega)
  have short : z*(r-1)^(r*z) ≤ r^(r*z) := by
    apply Nat.le_of_mul_le_mul_left _ rp
    rw [← mul_assoc]
    have loss : r*(r-1) + r ≤ r*r := by
      rw [← Nat.mul_succ, show (r-1).succ = r by omega]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (decay rp loss)
  let b := r*z*z
  have block : 8*n*(r-1)^b ≤ r^b := by
    apply (Nat.mul_le_mul_right _ upper).trans
    have h := Nat.pow_le_pow_left short z
    rwa [mul_pow, ← pow_mul, ← pow_mul] at h
  have le : b*k ≤ k*(k-1)/2 := by
    have bz : 0 < b := by unfold b; positivity
    have k4 : k = 4*b := kk
    apply Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.2
    rw [mul_right_comm]
    exact le_trans (Nat.mul_le_mul_right _ (show b*2 ≤ k-1 by omega)) (mul_comm _ _).le
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le le
  have hpow : 4*(2*n)^k ≤ (8*n)^k := by
    rw [show 8*n = 4*(2*n) by ring, mul_pow 4 (2*n)]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow kp.ne' _)
  rw [hl, pow_add, pow_add, ← mul_assoc]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (Nat.sub_le _ _) l)
  apply (Nat.mul_le_mul_right _ hpow).trans
  rw [pow_mul (r-1) b k, pow_mul r b k, ← mul_pow]
  exact Nat.pow_le_pow_left block _

lemma edge_limit {A : ℕ} (a : 0 < A) (sup : SupplyAll F A) (v : V) :
    edges F < 2 * Fintype.card V := by
  by_contra! h
  let t := Fintype.card V
  let z := 128*A + 8*t + 5
  let r := z^(4*t)
  let k := 4*(r*z*z)
  let n := A*k^2
  have zp : 0 < z := by unfold z; omega
  have rp : 0 < r := pow_pos zp _
  have kp : 0 < k := by unfold k; positivity
  have np : 0 < n := by unfold n; positivity
  have zz : 128*A ≤ z := by unfold z; omega
  have zt : 8*t+5 ≤ z := by unfold z; omega
  exact deletion F (Fintype.card_fin (2*n)) sup v (k := k) le_rfl np rp
    (random_red a zz rfl rfl rfl h) (random_blue a zz zt rfl rfl rfl)

omit [Fintype V] in
lemma from_induced (S : Finset V) {A : ℕ} (sup : SupplyAll F A) :
    SupplyAll (F.induce (↑S : Set V)) A := by
  intro X i H free
  apply sup X H
  rintro ⟨g⟩
  apply free
  exact ⟨⟨⟨fun x => g x.val,fun {_ _} h => g.toHom.map_adj (induce_adj.mp h)⟩,
    fun {_ _} h => Subtype.ext (g.injective' h)⟩⟩

omit [Fintype V] in
lemma degree_induced (S : Finset V) (x : S) :
    (adjIn F S x.val).card ≤ (F.induce (↑S : Set V)).degree x := by
  let J := F.induce (↑S : Set V)
  change _ ≤ J.degree x
  rw [← J.card_neighborFinset_eq_degree x]
  apply card_le_card_of_surjOn (fun y : S => y.val)
  intro z hz
  obtain ⟨mem,adj⟩ := mem_filter.1 hz
  exact ⟨⟨z,mem⟩,(J.mem_neighborFinset _ _).2 (induce_adj.2 adj),rfl⟩

theorem degeneracy (test : CliqueTest F) : Degenerate F := by
  obtain ⟨A,a,sup⟩ := from_clique F test
  intro S hs
  obtain ⟨v,hv⟩ := hs
  let J := F.induce (↑S : Set V)
  have limit := edge_limit J a (from_induced F S sup) ⟨v,hv⟩
  by_contra! h
  have large (x : S) : 4 ≤ J.degree x := (h x.val x.property).trans_le (degree_induced F S x)
  have mass : Fintype.card S * 4 ≤ 2 * edges J := by
    have low := sum_le_sum (s := univ) (fun x _ => large x)
    rw [sum_const,card_univ,smul_eq_mul] at low
    exact low.trans (sum_deg_le J univ)
  change edges J < 2 * Fintype.card S at limit
  omega

/-- A power saving in the Ramsey size problem under just the upstream clique test. -/
theorem erdos568_power (test : CliqueTest F) : Bound F :=
  improved_degenerate F test (degeneracy F test)

/-- The resulting exponent is 497/332. Both sides are raised to the
same power to keep all bounds in natural-number arithmetic. -/
theorem erdos_568_partial (V : Type) [Fintype V] (G : SimpleGraph V)
    (test : ∃ c₂ > (0 : ℝ), ∀ (n : ℕ),
      (SimpleGraph.graphRamsey G (SimpleGraph.completeGraph (Fin n)) : ℝ) ≤ c₂ * (n : ℝ)^2) :
    ∃ K > (0 : ℕ), ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      (∀ v, 0 < H.degree v) → (graphRamsey G H)^332 ≤ K * H.edgeSet.ncard^497 := by
  obtain ⟨K,b⟩ := erdos568_power G test
  refine ⟨K+1, Nat.succ_pos _, ?_⟩
  intro n H inst hd
  by_cases pos : 0 < H.edgeSet.ncard
  · exact (b n H hd pos).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have small : n ≤ 2 * H.edgeSet.ncard := by
    simpa using (sum_le_sum (s := univ) (fun v _ => hd v)).trans (sum_deg_le H univ)
  have he : n = 0 := by omega
  subst n
  have zero : graphRamsey G H ≤ 0 := by
    apply Nat.sInf_le
    intro C
    exact Or.inr ⟨⟨⟨id,fun {x _} _ => Fin.elim0 x⟩,Function.injective_id⟩⟩
  rw [Nat.eq_zero_of_le_zero zero,zero_pow (by decide : (332 : ℕ) ≠ 0)]
  exact Nat.zero_le _

/-! ## A sufficient two-scale condition for the linear conclusion

For hosts of square order n², ask for a constant proportion Z and a subset S of Z
with size at least a constant times the maximum degree on Z. The allowed relative
maximum degree on S is c/n. This condition is not established by the clique test. -/

def TwoScaleCondition {U : Type} (G : SimpleGraph U) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ F : SimpleGraph (Fin (n^2)),
    ¬ G.IsContained F → ∃ (Z S : Finset (Fin (n^2))) (D : ℕ), S ⊆ Z ∧
      n^2 ≤ c * Z.card ∧ D ≤ c * S.card ∧
      (∀ v ∈ Z, (adjIn F Z v).card ≤ D) ∧
      (∀ v ∈ S, n * (adjIn F S v).card ≤ c * S.card)

theorem linear_of_two_scale {U : Type} [Fintype U] (G : SimpleGraph U)
    (ts : TwoScaleCondition G) : G.IsRamseySizeLinear := by
  obtain ⟨c,hc,ts⟩ := ts
  refine ⟨(↑((8*c)^2*4 : ℕ) : ℝ),by positivity,?_⟩
  intro n H inst hd
  suffices b : graphRamsey G H ≤ (8*c)^2*4*H.edgeSet.ncard by exact_mod_cast b
  let m := H.edgeSet.ncard
  by_cases hp : 0 < m
  · have ex : ∃ t : ℕ, m ≤ t^2 := ⟨m, Nat.le_self_pow (by decide) _⟩
    let t := Nat.find ex
    have hm : m ≤ t^2 := Nat.find_spec ex
    have tp : 0 < t := Nat.pos_of_ne_zero (fun e => by rw [e] at hm; simp at hm; omega)
    have bound : t^2 ≤ 4*m := by
      have lt : (t-1)^2 < m := lt_of_not_ge (Nat.find_min ex (show t - 1 < t by omega))
      have e : t = (t-1)+1 := by omega
      have sq : t^2 = ((t-1)+1)^2 := congrArg (· ^ 2) e
      nlinarith only [sq,lt,Nat.le_self_pow (by decide : 2 ≠ 0) (t-1)]
    apply le_trans (b := (8*c*t)^2)
    · apply Nat.sInf_le
      intro F
      by_cases existsG : G.IsContained F
      · exact Or.inl existsG
      obtain ⟨Z,S,D,sub,z,d,lo,hi⟩ := ts (8*c*t) (by positivity) F existsG
      have : Nonempty (Fin ((8*c*t)^2)) := Fin.pos_iff_nonempty.mp (by positivity)
      have size : 64*t^2*c ≤ Z.card := by
        apply Nat.le_of_mul_le_mul_left _ hc
        convert z using 1
        ring
      have big : 8*t^2 ≤ Z.card := by
        have h := Nat.mul_le_mul_left (64*t^2) (show 1 ≤ c from hc)
        omega
      refine Or.inr (two_scale F H sub hd hm tp big ?_ lo ?_)
      · calc
          _ ≤ 32*t^2*(c*S.card) := Nat.mul_le_mul_left _ d
          _ = 32*t^2*c*S.card := by ring
          _ ≤ Z.card*S.card := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right c (by omega)).trans size)
      · intro v hv
        apply Nat.le_of_mul_le_mul_left _ hc
        convert hi v hv using 1
        ring
    · rw [mul_pow, mul_assoc]
      exact Nat.mul_le_mul_left _ bound
  · have small : n ≤ 2*m := by
      simpa [m] using (sum_le_sum (s := univ) (fun v _ => hd v)).trans (sum_deg_le H univ)
    have he : n = 0 := by omega
    subst n
    apply le_trans (b := 0) _ (Nat.zero_le _)
    apply Nat.sInf_le
    intro F
    exact Or.inr ⟨⟨⟨id,fun {x _} _ => Fin.elim0 x⟩,Function.injective_id⟩⟩

end E568

end
