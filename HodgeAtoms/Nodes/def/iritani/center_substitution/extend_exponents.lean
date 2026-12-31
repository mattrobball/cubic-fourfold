module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Finset.Image

public noncomputable section

open scoped Classical
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- The map on raw-term index tuples induced by a function `e` on the exponent group. -/
def liftExponentTuple {D I L L' J : Type*} (e : L → L')
    (t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ)))) :
    D × ℕ × I × (L' × (J →₀ ℕ)) × List (I × (L' × (J →₀ ℕ))) :=
  (t.1, t.2.1, t.2.2.1, (e t.2.2.2.1.1, t.2.2.2.1.2),
    t.2.2.2.2.map fun x => (x.1, (e x.2.1, x.2.2)))

section

variable {A H D I L L' J : Type*}
  [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
  [Zero D] [LinearOrder I] [AddCommMonoid L] [AddCommMonoid L'] [LinearOrder J]

/-- Lifting a raw-term index tuple along an additive map `e` matches the raw term with
`e`-transported exponents at target `e l` against the raw term with composed input functions
at target `l`. -/
theorem ordinaryFourierSolutionRawTerm_lift_apply
    (bulkDegree : J → ℤ) (exponent : D → L) (e : L →+ L') (he : Function.Injective e)
    (character : D → A)
    (b : Module.Basis I A H) (deg : I → ℕ)
    (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H)
    (τ' : L' → (J →₀ ℕ) → H) (v' : L' → (J →₀ ℕ) → Polynomial H)
    (l : L) (m : J →₀ ℕ) (z : ℤ)
    (t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ)))) :
    ordinaryFourierSolutionRawTerm bulkDegree (fun d => e (exponent d)) character b deg B cor τ' v'
        (e l) m z (liftExponentTuple e t) =
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor (τ' ∘ e) (v' ∘ e)
        l m z t := by
  rcases t with ⟨d, k, a, vIndex, factors⟩
  have hpos :
      (factors.map (fun x : I × (L × (J →₀ ℕ)) => (x.1, (e x.2.1, x.2.2)))).map Prod.snd
        = (factors.map Prod.snd).map (fun y : L × (J →₀ ℕ) => (e y.1, y.2)) := by
    simp only [List.map_map]
    rfl
  have hlabels :
      (factors.map (fun x : I × (L × (J →₀ ℕ)) => (x.1, (e x.2.1, x.2.2)))).map Prod.fst
        = factors.map Prod.fst := by
    simp only [List.map_map]
    rfl
  have hcomp_snd :
      (Prod.snd ∘ ((fun y : L × (J →₀ ℕ) => (e y.1, y.2)) ∘
          (Prod.snd : I × (L × (J →₀ ℕ)) → L × (J →₀ ℕ))))
        = (Prod.snd ∘ (Prod.snd : I × (L × (J →₀ ℕ)) → L × (J →₀ ℕ))) := by
    funext x
    rcases x with ⟨i, q, m⟩
    rfl
  have hblocks_snd :
      (((e vIndex.1, vIndex.2) : L' × (J →₀ ℕ)) ::
        (factors.map (fun x : I × (L × (J →₀ ℕ)) => (x.1, (e x.2.1, x.2.2)))).map Prod.snd).map
          Prod.snd
        = (vIndex :: factors.map Prod.snd).map Prod.snd := by
    rw [hpos]
    simp only [List.map_cons, List.map_map, hcomp_snd]
  have hmap_fst_lift : ∀ (xs : List (L × (J →₀ ℕ))),
      ((xs.map (fun y : L × (J →₀ ℕ) => (e y.1, y.2))).map Prod.fst).sum
        = e ((xs.map Prod.fst).sum) := by
    intro xs
    rw [List.map_map]
    have hfun :
        (Prod.fst ∘ (fun y : L × (J →₀ ℕ) => (e y.1, y.2))) = (e ∘ Prod.fst) := by
      funext y
      rcases y with ⟨l, m⟩
      rfl
    rw [hfun]
    exact List.sum_map_hom xs Prod.fst e
  have hblocks_fst :
      ((((e vIndex.1, vIndex.2) : L' × (J →₀ ℕ)) ::
        (factors.map (fun x : I × (L × (J →₀ ℕ)) => (x.1, (e x.2.1, x.2.2)))).map
          Prod.snd).map Prod.fst).sum
        = e (((vIndex :: factors.map Prod.snd).map Prod.fst).sum) := by
    rw [hpos]
    simp only [List.map_cons, List.sum_cons]
    rw [hmap_fst_lift (factors.map Prod.snd), map_add]
  have hflat_map_L' : ∀ (l : List (L' × (J →₀ ℕ))),
      l.flatMap (fun x => x.2.toMultiset.sort) =
        (l.map Prod.snd).flatMap (fun y : J →₀ ℕ => y.toMultiset.sort) := by
    intro l
    rw [List.flatMap_map]
  have hflat_map_L : ∀ (l : List (L × (J →₀ ℕ))),
      l.flatMap (fun x => x.2.toMultiset.sort) =
        (l.map Prod.snd).flatMap (fun y : J →₀ ℕ => y.toMultiset.sort) := by
    intro l
    rw [List.flatMap_map]
  have hword :
      ((((e vIndex.1, vIndex.2) : L' × (J →₀ ℕ)) ::
        (factors.map (fun x : I × (L × (J →₀ ℕ)) => (x.1, (e x.2.1, x.2.2)))).map
          Prod.snd).flatMap (fun x => x.2.toMultiset.sort))
        = (vIndex :: factors.map Prod.snd).flatMap (fun x => x.2.toMultiset.sort) := by
    rw [hflat_map_L' (((e vIndex.1, vIndex.2) : L' × (J →₀ ℕ)) ::
      (factors.map (fun x : I × (L × (J →₀ ℕ)) => (x.1, (e x.2.1, x.2.2)))).map Prod.snd),
      hflat_map_L (vIndex :: factors.map Prod.snd), hblocks_snd]
  have hsign :
      bulkKoszulSign bulkDegree
          ((((e vIndex.1, vIndex.2) : L' × (J →₀ ℕ)) ::
            (factors.map (fun x : I × (L × (J →₀ ℕ)) => (x.1, (e x.2.1, x.2.2)))).map
              Prod.snd).flatMap (fun x => x.2.toMultiset.sort)).get
        = bulkKoszulSign bulkDegree
          ((vIndex :: factors.map Prod.snd).flatMap (fun x => x.2.toMultiset.sort)).get :=
    congrArg (fun w : List J => bulkKoszulSign bulkDegree w.get) hword
  have hfactorList :
      ((factors.map (fun x : I × (L × (J →₀ ℕ)) => (x.1, (e x.2.1, x.2.2)))).map
        (fun x : I × (L' × (J →₀ ℕ)) => b.repr (τ' x.2.1 x.2.2) x.1))
        = factors.map
          (fun x : I × (L × (J →₀ ℕ)) => b.repr ((τ' ∘ e) x.2.1 x.2.2) x.1) := by
    simp only [List.map_map]
    rfl
  rw [ordinaryFourierSolutionRawTerm_def, ordinaryFourierSolutionRawTerm_def]
  dsimp only [liftExponentTuple]
  have hP1 :
      e (exponent d) +
        (((((e vIndex.1, vIndex.2) : L' × (J →₀ ℕ)) ::
          (factors.map
            (fun x : I × (L × (J →₀ ℕ)) => (x.1, (e x.2.1, x.2.2)))).map
              Prod.snd).map Prod.fst).sum)
        ≠ e l
      ↔ exponent d + (((vIndex :: factors.map Prod.snd).map Prod.fst).sum) ≠ l := by
    rw [hblocks_fst, ← map_add]
    exact not_congr he.eq_iff
  simp only [hP1, hblocks_snd, hlabels, hsign, hfactorList, Function.comp_apply]

/-- A raw term with transported exponent vanishes at target `l'` outside the range of `e`
when evaluated on a lifted index tuple. -/
theorem ordinaryFourierSolutionRawTerm_lift_target_not_mem_range
    (bulkDegree : J → ℤ) (exponent : D → L) (e : L →+ L')
    (character : D → A)
    (b : Module.Basis I A H) (deg : I → ℕ)
    (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H)
    (τ' : L' → (J →₀ ℕ) → H) (v' : L' → (J →₀ ℕ) → Polynomial H)
    (l' : L') (hl' : l' ∉ Set.range e) (m : J →₀ ℕ) (z : ℤ)
    (t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ)))) :
    ordinaryFourierSolutionRawTerm bulkDegree (fun d => e (exponent d)) character b deg B cor τ' v'
        l' m z (liftExponentTuple e t) = 0 := by
  rcases t with ⟨d, k, a, vIndex, factors⟩
  have hpos :
      (factors.map (fun x : I × (L × (J →₀ ℕ)) => (x.1, (e x.2.1, x.2.2)))).map Prod.snd
        = (factors.map Prod.snd).map (fun y : L × (J →₀ ℕ) => (e y.1, y.2)) := by
    simp only [List.map_map]
    rfl
  have hmap_fst_lift : ∀ (xs : List (L × (J →₀ ℕ))),
      ((xs.map (fun y : L × (J →₀ ℕ) => (e y.1, y.2))).map Prod.fst).sum
        = e ((xs.map Prod.fst).sum) := by
    intro xs
    rw [List.map_map]
    have hfun :
        (Prod.fst ∘ (fun y : L × (J →₀ ℕ) => (e y.1, y.2))) = (e ∘ Prod.fst) := by
      funext y
      rcases y with ⟨l, m⟩
      rfl
    rw [hfun]
    exact List.sum_map_hom xs Prod.fst e
  have hblocks_fst :
      ((((e vIndex.1, vIndex.2) : L' × (J →₀ ℕ)) ::
        (factors.map (fun x : I × (L × (J →₀ ℕ)) => (x.1, (e x.2.1, x.2.2)))).map
          Prod.snd).map Prod.fst).sum
        = e (((vIndex :: factors.map Prod.snd).map Prod.fst).sum) := by
    rw [hpos]
    simp only [List.map_cons, List.sum_cons]
    rw [hmap_fst_lift (factors.map Prod.snd), map_add]
  rw [ordinaryFourierSolutionRawTerm_def]
  dsimp only [liftExponentTuple]
  have hguard :
      e (exponent d) +
        (((((e vIndex.1, vIndex.2) : L' × (J →₀ ℕ)) ::
          (factors.map
            (fun x : I × (L × (J →₀ ℕ)) => (x.1, (e x.2.1, x.2.2)))).map
              Prod.snd).map Prod.fst).sum)
        ≠ l' := by
    intro heq
    apply hl'
    refine ⟨exponent d + (((vIndex :: factors.map Prod.snd).map Prod.fst).sum), ?_⟩
    rw [map_add, ← hblocks_fst]
    exact heq
  split_ifs with hg
  · rfl
  · exact absurd (Or.inl hguard) hg

end

section

variable {A H D I L L' J : Type*}
  [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
  [Zero D] [LinearOrder I] [AddCommMonoid L] [AddCommMonoid L'] [LinearOrder J]

/-- A raw term with transported exponent vanishes at any tuple outside the image of the
index-tuple lift, provided the input `τ'` and `v'` vanish outside the range of `e`. -/
theorem ordinaryFourierSolutionRawTerm_lift_eq_zero
    (bulkDegree : J → ℤ) (exponent : D → L) (e : L →+ L')
    (character : D → A)
    (b : Module.Basis I A H) (deg : I → ℕ)
    (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H)
    (τ' : L' → (J →₀ ℕ) → H) (v' : L' → (J →₀ ℕ) → Polynomial H)
    (ht : ∀ l', l' ∉ Set.range e → τ' l' = 0)
    (hv : ∀ l', l' ∉ Set.range e → v' l' = 0)
    (l' : L') (m : J →₀ ℕ) (z : ℤ)
    (t' : D × ℕ × I × (L' × (J →₀ ℕ)) × List (I × (L' × (J →₀ ℕ))))
    (hout : ∀ t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ))),
      liftExponentTuple e t ≠ t') :
    ordinaryFourierSolutionRawTerm bulkDegree (fun d => e (exponent d)) character b deg B cor τ' v'
        l' m z t' = 0 := by
  rcases t' with ⟨d, k, a, vIndex, factors⟩
  rcases vIndex with ⟨vq, vmm⟩
  have hlift_exists :
      (∀ x ∈ factors, x.2.1 ∈ Set.range e) → vq ∈ Set.range e →
        ∃ t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ))),
          liftExponentTuple e t = (d, k, a, (vq, vmm), factors) := by
    intro hall hvIn
    obtain ⟨vpre, hvpre⟩ := hvIn
    have hlist : ∀ (fs : List (I × (L' × (J →₀ ℕ)))),
        (∀ x ∈ fs, x.2.1 ∈ Set.range e) →
        ∃ fsPre : List (I × (L × (J →₀ ℕ))),
          fsPre.map (fun x => (x.1, (e x.2.1, x.2.2))) = fs := by
      intro fs
      induction fs with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons x xs ih =>
          intro hfs
          rcases x with ⟨i, q, mm⟩
          obtain ⟨l0, hl0⟩ := hfs (i, q, mm) (by simp)
          obtain ⟨pre, hpre⟩ := ih (fun y hy => hfs y (by simp [hy]))
          refine ⟨(i, (l0, mm)) :: pre, ?_⟩
          simp only [List.map_cons]
          rw [hpre, hl0]
    obtain ⟨fsPre, hfsPre⟩ := hlist factors hall
    refine ⟨(d, k, a, (vpre, vmm), fsPre), ?_⟩
    simp only [liftExponentTuple]
    rw [hvpre, hfsPre]
  have hbad : ¬ (vq ∈ Set.range e ∧ ∀ x ∈ factors, x.2.1 ∈ Set.range e) := by
    rintro ⟨hvIn, hall⟩
    obtain ⟨t, ht_eq⟩ := hlift_exists hall hvIn
    exact hout t ht_eq
  rw [ordinaryFourierSolutionRawTerm_def]
  dsimp only
  by_cases hvIn : vq ∈ Set.range e
  · have hbad_factor : ∃ x ∈ factors, x.2.1 ∉ Set.range e := by
      by_contra hcon
      exact hbad ⟨hvIn, fun x hx => by
        by_contra hxn
        exact hcon ⟨x, hx, hxn⟩⟩
    obtain ⟨x, hxmem, hxnot⟩ := hbad_factor
    have hzero : b.repr (τ' x.2.1 x.2.2) x.1 = 0 := by
      rw [ht x.2.1 hxnot]
      simp
    have hmem : (0 : A) ∈ (factors.map fun y => b.repr (τ' y.2.1 y.2.2) y.1) :=
      List.mem_map.mpr ⟨x, hxmem, hzero⟩
    have hprod0 : (factors.map fun y => b.repr (τ' y.2.1 y.2.2) y.1).prod = 0 :=
      List.prod_eq_zero hmem
    split_ifs with hg
    · rfl
    · simp [hprod0]
  · have hvzero : (v' vq vmm).coeff k = 0 := by
      rw [hv vq hvIn]
      simp
    split_ifs with hg
    · rfl
    · simp [hvzero]

end

section

variable {A H D I L L' J : Type*}
  [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
  [Zero D] [LinearOrder I] [AddCommMonoid L] [AddCommMonoid L'] [LinearOrder J]

/-- Reindexing the raw-term summation along the injective additive map `e` preserves finite
support and the finite sum, for inputs `τ'`, `v'` vanishing outside the range of `e`. -/
theorem ordinaryFourierSolutionRawTerm_lift_finsum
    (bulkDegree : J → ℤ) (exponent : D → L) (e : L →+ L') (he : Function.Injective e)
    (character : D → A)
    (b : Module.Basis I A H) (deg : I → ℕ)
    (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H)
    (τ' : L' → (J →₀ ℕ) → H) (v' : L' → (J →₀ ℕ) → Polynomial H)
    (ht : ∀ l', l' ∉ Set.range e → τ' l' = 0)
    (hv : ∀ l', l' ∉ Set.range e → v' l' = 0)
    (l : L) (m : J →₀ ℕ) (z : ℤ) :
    let term := ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor
      (τ' ∘ e) (v' ∘ e) l m z
    let term' := ordinaryFourierSolutionRawTerm bulkDegree (fun d => e (exponent d)) character
      b deg B cor τ' v' (e l) m z
    ((Function.support term).Finite ↔ (Function.support term').Finite) ∧
      ((Function.support term).Finite → ∑ᶠ t', term' t' = ∑ᶠ t, term t) := by
  dsimp only
  have hpt : ∀ t, ordinaryFourierSolutionRawTerm bulkDegree (fun d => e (exponent d)) character
      b deg B cor τ' v' (e l) m z (liftExponentTuple e t) =
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor (τ' ∘ e) (v' ∘ e)
        l m z t := by
    intro t
    exact ordinaryFourierSolutionRawTerm_lift_apply (bulkDegree := bulkDegree)
      (exponent := exponent) (e := e) (he := he) (character := character) (b := b) (deg := deg)
      (B := B) (cor := cor) (τ' := τ') (v' := v') (l := l) (m := m) (z := z) (t := t)
  have hzero : ∀ t', (∀ t, liftExponentTuple e t ≠ t') →
      ordinaryFourierSolutionRawTerm bulkDegree (fun d => e (exponent d)) character b deg B cor
        τ' v' (e l) m z t' = 0 := by
    intro t' ht'
    exact ordinaryFourierSolutionRawTerm_lift_eq_zero (bulkDegree := bulkDegree)
      (exponent := exponent) (e := e) (character := character) (b := b) (deg := deg)
      (B := B) (cor := cor) (τ' := τ') (v' := v') (ht := ht) (hv := hv)
      (l' := e l) (m := m) (z := z) (t' := t') ht'
  have hinj : Function.Injective (liftExponentTuple (D := D) (I := I) (J := J) (L' := L') e) := by
    rintro ⟨d₁, k₁, a₁, v₁, fs₁⟩ ⟨d₂, k₂, a₂, v₂, fs₂⟩ h
    simp only [liftExponentTuple, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, hvEq, hfsEq⟩
    have hv : v₁ = v₂ := by
      rcases v₁ with ⟨q₁, m₁⟩
      rcases v₂ with ⟨q₂, m₂⟩
      simp only at hvEq
      rcases hvEq with ⟨hq, hm⟩
      rw [he hq, hm]
    have hmapInj :
        Function.Injective
          (fun x : I × (L × (J →₀ ℕ)) => (x.1, (e x.2.1, x.2.2))) := by
      rintro ⟨i₁, q₁, m₁⟩ ⟨i₂, q₂, m₂⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, hq, hm⟩
      rw [he hq, hm]
    have hfs : fs₁ = fs₂ := (List.map_injective_iff.mpr hmapInj) hfsEq
    rw [hv, hfs]
  have hsupp :
      Function.support
          (ordinaryFourierSolutionRawTerm bulkDegree (fun d => e (exponent d)) character b deg B
            cor τ' v' (e l) m z)
        = liftExponentTuple e ''
            Function.support
              (ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor
                (τ' ∘ e) (v' ∘ e) l m z) := by
    ext t'
    constructor
    · intro ht'
      rw [Function.mem_support] at ht'
      by_contra hnot
      have hnot' : ∀ t, liftExponentTuple e t ≠ t' := by
        intro t hteq
        apply hnot
        refine ⟨t, ?_, hteq⟩
        rw [Function.mem_support]
        intro hzeroT
        apply ht'
        rw [← hteq, hpt t]
        exact hzeroT
      exact ht' (hzero t' hnot')
    · rintro ⟨t, htmem, rfl⟩
      rw [Function.mem_support] at htmem ⊢
      rw [hpt t]
      exact htmem
  have hsuppFin :
      (Function.support
          (ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor
            (τ' ∘ e) (v' ∘ e) l m z)).Finite ↔
        (Function.support
          (ordinaryFourierSolutionRawTerm bulkDegree (fun d => e (exponent d)) character b deg B
            cor τ' v' (e l) m z)).Finite := by
    constructor
    · intro hf
      rw [hsupp]
      exact hf.image _
    · intro hf'
      have himage :
          (liftExponentTuple e ''
            Function.support
              (ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor
                (τ' ∘ e) (v' ∘ e) l m z)).Finite := by
        rw [← hsupp]
        exact hf'
      exact Set.Finite.of_finite_image himage hinj.injOn
  refine ⟨hsuppFin, ?_⟩
  intro hf
  let S := hf.toFinset
  have hsub_orig :
      Function.support
          (ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor
            (τ' ∘ e) (v' ∘ e) l m z) ⊆ ↑S := by
    intro t htmem
    exact hf.mem_toFinset.mpr htmem
  have hsub_ext :
      Function.support
          (ordinaryFourierSolutionRawTerm bulkDegree (fun d => e (exponent d)) character b deg B
            cor τ' v' (e l) m z) ⊆ ↑(S.image (liftExponentTuple e)) := by
    intro t' ht'
    rw [Finset.mem_coe, Finset.mem_image]
    have htmem' :
        t' ∈ liftExponentTuple e ''
          Function.support
            (ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor
              (τ' ∘ e) (v' ∘ e) l m z) := by
      rw [← hsupp]
      exact ht'
    obtain ⟨t, ht, rfl⟩ := htmem'
    exact ⟨t, hf.mem_toFinset.mpr ht, rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hsub_ext]
  rw [Finset.sum_image (f := fun t' => ordinaryFourierSolutionRawTerm bulkDegree
      (fun d => e (exponent d)) character b deg B cor τ' v' (e l) m z t')
    (s := S) (g := liftExponentTuple e) (fun x _ y _ h => hinj h)]
  have hcongr :
      ∑ t ∈ S, ordinaryFourierSolutionRawTerm bulkDegree (fun d => e (exponent d)) character
          b deg B cor τ' v' (e l) m z (liftExponentTuple e t)
        = ∑ t ∈ S, ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor
          (τ' ∘ e) (v' ∘ e) l m z t := by
    apply Finset.sum_congr rfl
    intro t ht
    exact hpt t
  rw [hcongr]
  rw [← finsum_eq_sum_of_support_subset _ hsub_orig]

end

/-- Changing the exponent group along an injective additive monoid homomorphism pushes a
Fourier solution value forward, extending `τ`, `v` and `out` by zero off its range. -/
theorem ordinaryFourierSolutionValue_extend
    (Y : SmoothProjectiveComplexVariety)
    {L L' J : Type} [AddCommMonoid L] [AddCommMonoid L'] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (e : L →+ L') (he : Function.Injective e)
    {τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    {v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    {out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out) :
    OrdinaryFourierSolutionValue Y bulkDegree (fun d => e (exponent d)) character
      (Function.extend (e : L → L') τ 0) (Function.extend (e : L → L') v 0)
      (Function.extend (e : L → L') out 0) := by
  classical
  have hh := (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ v out).mp h
  dsimp only at hh
  rcases hh with ⟨B, cor, hBC, hterms⟩
  rw [ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree (fun d => e (exponent d)) character
    (Function.extend (e : L → L') τ 0) (Function.extend (e : L → L') v 0)
    (Function.extend (e : L → L') out 0)]
  dsimp only
  refine ⟨B, cor, hBC, ?_⟩
  intro N b deg hdeg l' m z
  have ht_ext : ∀ x : L', x ∉ Set.range e → Function.extend (e : L → L') τ 0 x = 0 := by
    intro x hx
    have hx' : ¬ ∃ l : L, e l = x := by
      intro hex
      exact hx hex
    rw [Function.extend_apply' (f := (e : L → L')) (g := τ)
      (e' := (0 : L' → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (b := x) hx']
    simp
  have hv_ext : ∀ x : L', x ∉ Set.range e → Function.extend (e : L → L') v 0 x = 0 := by
    intro x hx
    have hx' : ¬ ∃ l : L, e l = x := by
      intro hex
      exact hx hex
    rw [Function.extend_apply' (f := (e : L → L')) (g := v)
      (e' := (0 : L' → (J →₀ ℕ) →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))) (b := x) hx']
    simp
  by_cases hl' : l' ∈ Set.range e
  · obtain ⟨l, hl⟩ := hl'
    rw [← hl]
    have hterm := hterms N b deg hdeg l m z
    have hτcomp : (Function.extend (e : L → L') τ 0) ∘ e = τ :=
      Function.extend_comp (f := (e : L → L')) he τ 0
    have hvcomp : (Function.extend (e : L → L') v 0) ∘ e = v :=
      Function.extend_comp (f := (e : L → L')) he v 0
    have hfs := ordinaryFourierSolutionRawTerm_lift_finsum (bulkDegree := bulkDegree)
      (exponent := exponent) (e := e) (he := he) (character := character)
      (b := b) (deg := deg) (B := B) (cor := cor)
      (τ' := Function.extend (e : L → L') τ 0)
      (v' := Function.extend (e : L → L') v 0) (ht := ht_ext) (hv := hv_ext)
      (l := l) (m := m) (z := z)
    dsimp only at hfs
    rw [hτcomp, hvcomp] at hfs
    have hout_ext : Function.extend (e : L → L') out 0 (e l) = out l :=
      Function.Injective.extend_apply he out 0 l
    refine ⟨(hfs.1).mp hterm.1, ?_⟩
    rw [hout_ext, hterm.2]
    exact (hfs.2 hterm.1).symm
  · have hl'neg : ¬ ∃ l : L, e l = l' := by
      intro hex
      exact hl' hex
    have hout0 : Function.extend (e : L → L') out 0 l' = 0 := by
      rw [Function.extend_apply' (f := (e : L → L')) (g := out)
        (e' := (0 : L' → (J →₀ ℕ) → ℤ →
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) (b := l') hl'neg]
      simp
    have hzero_term : ∀ t', ordinaryFourierSolutionRawTerm bulkDegree
        (fun d => e (exponent d)) character b deg B cor
        (Function.extend (e : L → L') τ 0) (Function.extend (e : L → L') v 0)
        l' m z t' = 0 := by
      intro t'
      by_cases htr : ∃ t, liftExponentTuple e t = t'
      · obtain ⟨t, rfl⟩ := htr
        exact ordinaryFourierSolutionRawTerm_lift_target_not_mem_range
          (bulkDegree := bulkDegree) (exponent := exponent) (e := e)
          (character := character) (b := b) (deg := deg) (B := B) (cor := cor)
          (τ' := Function.extend (e : L → L') τ 0)
          (v' := Function.extend (e : L → L') v 0) (l' := l') (hl' := hl')
          (m := m) (z := z) (t := t)
      · have ht' : ∀ t, liftExponentTuple e t ≠ t' := by
          intro t hteq
          exact htr ⟨t, hteq⟩
        exact ordinaryFourierSolutionRawTerm_lift_eq_zero (bulkDegree := bulkDegree)
          (exponent := exponent) (e := e) (character := character) (b := b) (deg := deg)
          (B := B) (cor := cor)
          (τ' := Function.extend (e : L → L') τ 0)
          (v' := Function.extend (e : L → L') v 0) (ht := ht_ext) (hv := hv_ext)
          (l' := l') (m := m) (z := z) (t' := t') ht'
    have hsupp0 : Function.support
        (ordinaryFourierSolutionRawTerm bulkDegree (fun d => e (exponent d)) character b deg B
          cor (Function.extend (e : L → L') τ 0) (Function.extend (e : L → L') v 0)
          l' m z) = ∅ := by
      ext t'
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ht'
      rw [Function.mem_support] at ht'
      exact ht' (hzero_term t')
    refine ⟨?_, ?_⟩
    · rw [hsupp0]
      exact Set.finite_empty
    · have hsum0 : ∑ᶠ t', ordinaryFourierSolutionRawTerm bulkDegree
          (fun d => e (exponent d)) character b deg B cor
          (Function.extend (e : L → L') τ 0) (Function.extend (e : L → L') v 0)
          l' m z t' = 0 := by
        apply finsum_eq_zero_of_forall_eq_zero
        intro t'
        exact hzero_term t'
      rw [hsum0, hout0]
      simp

/-- A Fourier solution value for `e`-transported exponents pulls back along an injective
additive monoid homomorphism `e`, restricting `τ'`, `v'` and `out'` to the range of `e`,
provided `τ'` and `v'` vanish off its range. -/
theorem ordinaryFourierSolutionValue_restrict
    (Y : SmoothProjectiveComplexVariety)
    {L L' J : Type} [AddCommMonoid L] [AddCommMonoid L'] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (e : L →+ L') (he : Function.Injective e)
    {τ' : L' → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    {v' : L' → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    {out' : L' → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (ht : ∀ l', l' ∉ Set.range e → τ' l' = 0)
    (hv : ∀ l', l' ∉ Set.range e → v' l' = 0)
    (h : OrdinaryFourierSolutionValue Y bulkDegree (fun d => e (exponent d)) character τ' v' out') :
    OrdinaryFourierSolutionValue Y bulkDegree exponent character (τ' ∘ e) (v' ∘ e) (out' ∘ e) := by
  classical
  have hh := (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree (fun d => e (exponent d))
    character τ' v' out').mp h
  dsimp only at hh
  rcases hh with ⟨B, cor, hBC, hterms⟩
  rw [ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character
    (τ' ∘ e) (v' ∘ e) (out' ∘ e)]
  dsimp only
  refine ⟨B, cor, hBC, ?_⟩
  intro N b deg hdeg l m z
  have hterm' := hterms N b deg hdeg (e l) m z
  have hfs := ordinaryFourierSolutionRawTerm_lift_finsum (bulkDegree := bulkDegree)
    (exponent := exponent) (e := e) (he := he) (character := character)
    (b := b) (deg := deg) (B := B) (cor := cor) (τ' := τ') (v' := v')
    (ht := ht) (hv := hv) (l := l) (m := m) (z := z)
  dsimp only at hfs
  refine ⟨hfs.1.mpr hterm'.1, ?_⟩
  rw [Function.comp_apply, hterm'.2]
  exact hfs.2 (hfs.1.mpr hterm'.1)

end HodgeAtoms
