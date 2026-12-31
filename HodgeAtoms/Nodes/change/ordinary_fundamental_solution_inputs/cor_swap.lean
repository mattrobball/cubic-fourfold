module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.insert
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_swap
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.repeat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.quantum_product_constants_expansion
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Data.Finsupp.Multiset
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

public section

namespace HodgeAtoms

/-- The graded sign endomorphism acts on a homogeneous basis class by the sign of its
degree component. -/
theorem gradedSign_basis (Y : SmoothProjectiveComplexVariety) {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (P : ℕ → Prop) [DecidablePred P] (t : Fin N) :
    gradedSign P (b t) = (if P (deg t) then (-1 : ℂ) else 1) • b t := by
  obtain ⟨x, hx⟩ := hb t
  rw [hx]
  by_cases hP : P (deg t)
  · rw [if_pos hP]
    have h := @gradedSign_of_pos ℕ _
      (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (fun r => inferInstance) P _ (deg t) hP x
    rw [h]
    simp
  · rw [if_neg hP]
    have h := @gradedSign_of_zero ℕ _
      (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (fun r => inferInstance) P _ (deg t) hP x
    rw [h, one_smul]

/-- The odd degree of a monomial for the parity labelling `odd` is the number of odd
letters in its sorted word, counted with multiplicity. -/
theorem oddDegree_eq_countP {N : ℕ} (odd : Fin N → Bool) (mm : Fin N →₀ ℕ) :
    TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) mm =
      mm.toMultiset.toList.countP odd := by
  classical
  have hcountP : mm.toMultiset.toList.countP odd =
      Multiset.countP (fun i => odd i = true) mm.toMultiset := by
    conv_rhs => rw [← Multiset.coe_toList (s := mm.toMultiset)]
    rw [Multiset.coe_countP]
    apply List.countP_congr
    intro a _
    simp
  rw [TauCeti.oddDegree_apply, hcountP, Finsupp.toMultiset_apply,
    ← Multiset.coe_countPAddMonoidHom, map_finsuppSum]
  apply Finsupp.sum_congr
  intro q _
  have hsingle : ∀ (n : ℕ) (q : Fin N),
      Multiset.countP (fun i => odd i = true) (n • ({q} : Multiset (Fin N))) =
        if odd q = true then n else 0 := by
    intro n q
    induction n with
    | zero => simp
    | succ n ih =>
      have hsing : Multiset.countP (fun i => odd i = true) ({q} : Multiset (Fin N)) =
          if odd q = true then 1 else 0 := by
        rw [show ({q} : Multiset (Fin N)) = q ::ₘ 0 from rfl, Multiset.countP_cons,
          Multiset.countP_zero]
        by_cases h1 : odd q = true <;> simp [h1]
      rw [succ_nsmul, Multiset.countP_add, ih, hsing]
      by_cases h1 : odd q = true <;> simp [h1] <;> omega
  show (if (if odd q = true then (1 : ZMod 2) else 0) = 1 then mm q else 0) =
    Multiset.countPAddMonoidHom (fun i => odd i = true) ((mm q) • ({q} : Multiset (Fin N)))
  rw [Multiset.coe_countPAddMonoidHom, hsingle]
  by_cases hq : odd q = true <;> simp [hq]

/-- Updating the entry of a list at the position after a prefix, in `List.get` form,
is the list with that entry replaced. -/
theorem list_ofFn_update_get_append {α : Type*} (l₁ l₂ : List α) (x v : α) :
    List.ofFn (Function.update (l₁ ++ x :: l₂).get
      ⟨l₁.length, by simp⟩ v) = l₁ ++ v :: l₂ := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_cons, Nat.add_assoc]
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    by_cases hi : i = l₁.length
    · subst hi
      rw [Function.update_self]
      simp
    · have hne : ∀ h : i < (l₁ ++ x :: l₂).length,
          (⟨i, h⟩ : Fin (l₁ ++ x :: l₂).length) ≠ ⟨l₁.length, by simp⟩ :=
        fun h hh => hi (congrArg Fin.val hh)
      rw [Function.update_of_ne (hne _)]
      by_cases hlt : i < l₁.length
      · simp [List.get_eq_getElem, hlt]
      · have hge : l₁.length ≤ i := le_of_not_gt hlt
        have hgt : l₁.length + 1 ≤ i := by omega
        obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = l₁.length + 1 + j :=
          ⟨i - l₁.length - 1, by omega⟩
        simp only [List.get_eq_getElem, List.getElem_append_right hge,
          show l₁.length + 1 + j - l₁.length = j + 1 from by omega]
        simp

/-- The identified correlator in tuple form is multilinear in each insertion: scaling
one insertion scales the value. -/
theorem ordinaryCor_smul_update (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) {n : ℕ}
    (xs : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (p : Fin n) (c : ℂ)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    cor d k (List.ofFn (Function.update xs p (c • x))) y =
      c • cor d k (List.ofFn (Function.update xs p x)) y := by
  rw [ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d k _
      (Function.update xs p (c • x)) y,
    ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d k _
      (Function.update xs p x) y]
  have hupd : ∀ v : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
      Fin.snoc (Function.update xs p v) y =
        Function.update (Fin.snoc (α := fun _ : Fin (n + 1) =>
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs y) p.castSucc v := by
    intro v
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_lt_last p).ne.symm]
    · intro q
      simp only [Fin.snoc_castSucc]
      by_cases hq : q = p
      · subst hq
        simp only [Function.update_self]
      · rw [Function.update_of_ne
            (show q.castSucc ≠ p.castSucc from fun h => hq (Fin.castSucc_inj.mp h)),
          Function.update_of_ne hq, Fin.snoc_castSucc]
  rw [hupd (c • x), hupd x, MultilinearMap.map_update_smul]
  simp only [RingHom.id_apply]

/-- The identified correlator in tuple form is multilinear in each insertion: adding
two insertions adds the values. -/
theorem ordinaryCor_add_update (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) {n : ℕ}
    (xs : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (p : Fin n)
    (x₁ x₂ : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    cor d k (List.ofFn (Function.update xs p (x₁ + x₂))) y =
      cor d k (List.ofFn (Function.update xs p x₁)) y +
        cor d k (List.ofFn (Function.update xs p x₂)) y := by
  rw [ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d k _
      (Function.update xs p (x₁ + x₂)) y,
    ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d k _
      (Function.update xs p x₁) y,
    ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d k _
      (Function.update xs p x₂) y]
  have hupd : ∀ v : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
      Fin.snoc (Function.update xs p v) y =
        Function.update (Fin.snoc (α := fun _ : Fin (n + 1) =>
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs y) p.castSucc v := by
    intro v
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_lt_last p).ne.symm]
    · intro q
      simp only [Fin.snoc_castSucc]
      by_cases hq : q = p
      · subst hq
        simp only [Function.update_self]
      · rw [Function.update_of_ne
            (show q.castSucc ≠ p.castSucc from fun h => hq (Fin.castSucc_inj.mp h)),
          Function.update_of_ne hq, Fin.snoc_castSucc]
  rw [hupd (x₁ + x₂), hupd x₁, hupd x₂, MultilinearMap.map_update_add]

/-- The identified correlator is multilinear in each insertion: scaling one insertion
scales the value. -/
theorem ordinaryCor_smul_insert (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
    (l₁ l₂ : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) (c : ℂ)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    cor d k (l₁ ++ (c • x) :: l₂) = c • cor d k (l₁ ++ x :: l₂) := by
  classical
  apply LinearMap.ext
  intro y
  have htup := ordinaryCor_smul_update Y B cor hIn d k (l₁ ++ x :: l₂).get y
    ⟨l₁.length, by simp⟩ c x
  simp only [list_ofFn_update_get_append] at htup
  rw [htup]
  simp only [LinearMap.smul_apply, smul_eq_mul]

/-- The identified correlator is multilinear in each insertion: adding two insertions
adds the values. -/
theorem ordinaryCor_add_insert (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
    (l₁ l₂ : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (x y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    cor d k (l₁ ++ (x + y) :: l₂) = cor d k (l₁ ++ x :: l₂) + cor d k (l₁ ++ y :: l₂) := by
  classical
  apply LinearMap.ext
  intro z
  have htup := ordinaryCor_add_update Y B cor hIn d k (l₁ ++ x :: l₂).get z
    ⟨l₁.length, by simp⟩ x y
  simp only [list_ofFn_update_get_append] at htup
  rw [htup]
  simp only [LinearMap.add_apply]

/-- Swapping two adjacent homogeneous insertions of the identified correlator at
cotangent power zero, in tuple form, multiplies the value by the Koszul sign of the
adjacent transposition. -/
theorem ordinaryCor_adjacent_swap_tuple (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (n : ℕ)
    (xs : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (r : Fin (n + 1) → ℕ)
    (γ : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r i)))
    (hγ : ∀ i, (Fin.snoc (α := fun _ : Fin (n + 1) =>
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs y) i =
        DirectSum.of _ (r i) (γ i))
    (p : Fin n) :
    cor d 0 (List.ofFn (fun i => (Fin.snoc (α := fun _ : Fin (n + 1) =>
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs y)
        ((Equiv.swap p.castSucc p.succ) i.castSucc)))
        ((Fin.snoc (α := fun _ : Fin (n + 1) =>
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs y)
          ((Equiv.swap p.castSucc p.succ) (Fin.last n))) =
      ((bulkKoszulSign (fun i => (r i : ℤ)) (Equiv.swap p.castSucc p.succ) : ℂ)) •
        cor d 0 (List.ofFn xs) y := by
  classical
  have hpow : (Fin.snoc (fun _ : Fin n => (0 : ℕ)) 0) = (fun _ : Fin (n + 1) => 0) := by
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
  have hσ : (Fin.snoc (fun i => (Fin.snoc (α := fun _ : Fin (n + 1) =>
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs y)
        ((Equiv.swap p.castSucc p.succ) i.castSucc))
      ((Fin.snoc (α := fun _ : Fin (n + 1) =>
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs y)
        ((Equiv.swap p.castSucc p.succ) (Fin.last n)))) =
      fun i => DirectSum.of (fun s : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) s)) (r ((Equiv.swap p.castSucc p.succ) i))
        (γ ((Equiv.swap p.castSucc p.succ) i)) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last, hγ]
    · intro q
      simp only [Fin.snoc_castSucc]
      exact hγ _
  have hw : (Fin.snoc (α := fun _ : Fin (n + 1) =>
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs y) =
      fun i => DirectSum.of _ (r i) (γ i) := funext hγ
  rw [ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d 0 n _ _,
    ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d 0 n xs y, hpow, hσ, hw,
    complexDescendantCorrelator_perm_homogeneous Y (n + 1) d
      (Equiv.swap p.castSucc p.succ) r γ, smul_eq_mul]

/-- Graded symmetry of the identified correlator at cotangent power zero under
swapping adjacent homogeneous basis insertions. -/
theorem ordinaryCor_adjacent_swap (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (l₁ : List (Fin N)) (x y : Fin N) (l₂ : List (Fin N)) :
    cor d 0 ((l₁ ++ x :: y :: l₂).map ⇑b) =
      ((-1 : ℂ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
        cor d 0 ((l₁ ++ y :: x :: l₂).map ⇑b) := by
  classical
  choose γOf hγOf using hb
  set L := l₁ ++ x :: y :: l₂ with hL
  have hLlen : L.length = l₁.length + l₂.length + 2 := by
    simp only [hL, List.length_append, List.length_cons]
    omega
  apply b.ext
  intro o
  simp only [LinearMap.smul_apply]
  set xs : Fin L.length → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    fun i => b (L.get i) with hxsdef
  set p : Fin L.length := ⟨l₁.length, by omega⟩ with hpdef
  set γ : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ((fun j : Fin (L.length + 1) => if hj : j.val < L.length then deg (L.get ⟨j.val, hj⟩) else deg o) i)) :=
    fun j => if hj : j.val < L.length then
        cast (by simp only [dif_pos hj]) (γOf (L.get ⟨j.val, hj⟩))
      else cast (by simp only [dif_neg hj]) (γOf o) with hγdef
  have hofcast : ∀ {ι : Type} [DecidableEq ι] {β : ι → Type} [∀ i, AddCommMonoid (β i)]
      {i j : ι}
      (h : i = j) (x : β i), DirectSum.of β j (cast (congrArg β h) x) =
        DirectSum.of β i x := by
    intro ι _ β _ i j h x
    subst h
    rfl
  have hγ : ∀ j, (Fin.snoc (α := fun _ : Fin (L.length + 1) => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs (b o)) j =
      DirectSum.of (fun s : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) s))
        ((fun j : Fin (L.length + 1) => if hj : j.val < L.length then deg (L.get ⟨j.val, hj⟩) else deg o) j) (γ j) := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · have hneg : ¬ ((Fin.last L.length).val < L.length) := by simp
      have hd : (if hj : (Fin.last L.length).val < L.length then
          deg (L.get ⟨(Fin.last L.length).val, hj⟩) else deg o) = deg o :=
        dif_neg hneg
      simp only [hγdef, dif_neg hneg, Fin.snoc_last, hγOf o]
      exact (hofcast (β := fun s : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) s)) hd.symm (γOf o)).symm
    · intro q
      have hpos : q.castSucc.val < L.length := q.isLt
      have hd : (if hj : q.castSucc.val < L.length then
          deg (L.get ⟨q.castSucc.val, hj⟩) else deg o) =
          deg (L.get ⟨q.castSucc.val, hpos⟩) := dif_pos hpos
      simp only [hγdef, dif_pos hpos, Fin.snoc_castSucc, hxsdef, hγOf]
      exact (hofcast (β := fun s : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) s)) hd.symm
        (γOf (L.get ⟨q.castSucc.val, hpos⟩))).symm
  have htup := ordinaryCor_adjacent_swap_tuple Y B cor hIn d L.length xs (b o)
    (fun j : Fin (L.length + 1) => if hj : j.val < L.length then deg (L.get ⟨j.val, hj⟩) else deg o) γ hγ p
  have hswaplast : (Equiv.swap p.castSucc p.succ) (Fin.last L.length) =
      Fin.last L.length := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_last, show (p.castSucc).val = l₁.length from rfl, hLlen] at hv
      omega
    · intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_last, show (p.succ).val = l₁.length + 1 from rfl, hLlen] at hv
      omega
  have hlast : (Fin.snoc (α := fun _ : Fin (L.length + 1) => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs (b o)) ((Equiv.swap p.castSucc p.succ) (Fin.last L.length)) =
      b o := by
    rw [hswaplast]
    simp
  have hxs : List.ofFn xs = L.map ⇑b := by
    apply List.ext_getElem
    · simp [hxsdef]
    · intro i h1 h2
      simp [hxsdef, List.get_eq_getElem]
  have hswapped : List.ofFn (fun i => (Fin.snoc (α := fun _ : Fin (L.length + 1) => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) xs (b o))
        ((Equiv.swap p.castSucc p.succ) i.castSucc)) =
      (l₁ ++ y :: x :: l₂).map ⇑b := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_map, hL, List.length_append,
        List.length_cons]
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map]
      have hiLen : i < L.length := by
        have hh := h1
        simp only [List.length_ofFn] at hh
        exact hh
      by_cases h1eq : i = l₁.length
      · have hi' : (⟨i, by omega⟩ : Fin L.length) = p := Fin.ext h1eq
        rw [hi']
        rw [show (Equiv.swap p.castSucc p.succ) p.castSucc = p.succ from
          Equiv.swap_apply_left _ _]
        have hcast : p.succ = (⟨l₁.length + 1, by omega⟩ : Fin L.length).castSucc :=
          Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
        simp only [hxsdef]
        congr 1
        simp [hL, List.get_eq_getElem, h1eq]
      · by_cases h2eq : i = l₁.length + 1
        · have hi' : (⟨i, by omega⟩ : Fin L.length).castSucc = p.succ := Fin.ext h2eq
          rw [hi', Equiv.swap_apply_right, Fin.snoc_castSucc]
          simp only [hxsdef]
          congr 1
          simp [hL, List.get_eq_getElem, hpdef, h2eq]
        · have e1 : (Equiv.swap p.castSucc p.succ) (⟨i, by omega⟩ : Fin L.length).castSucc =
              (⟨i, by omega⟩ : Fin L.length).castSucc := by
            apply Equiv.swap_apply_of_ne_of_ne
            · intro h
              apply h1eq
              have hv := congrArg Fin.val h
              simpa [hpdef] using hv
            · intro h
              apply h2eq
              have hv := congrArg Fin.val h
              simpa [hpdef] using hv
          rw [e1, Fin.snoc_castSucc]
          simp only [hxsdef]
          congr 1
          by_cases hlt : i < l₁.length
          · simp [hL, List.get_eq_getElem, hlt]
          · have hge : l₁.length + 2 ≤ i := by omega
            obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = l₁.length + (j + 1 + 1) :=
              ⟨i - l₁.length - 2, by omega⟩
            have hsub : l₁.length + (j + 1 + 1) - l₁.length = j + 1 + 1 :=
              Nat.add_sub_cancel_left _ _
            simp only [hL, List.get_eq_getElem]
            rw [List.getElem_append_right
                  (show l₁.length ≤ l₁.length + (j + 1 + 1) by omega),
                List.getElem_append_right
                  (show l₁.length ≤ l₁.length + (j + 1 + 1) by omega)]
            simp only [hsub, List.getElem_cons_succ]
  rw [hswapped, hlast, hxs] at htup
  have hr1 : (fun j : Fin (L.length + 1) => if hj : j.val < L.length then deg (L.get ⟨j.val, hj⟩) else deg o) p.castSucc = deg x := by
    show (if h : p.castSucc.val < L.length then deg (L.get ⟨p.castSucc.val, h⟩)
      else deg o) = deg x
    rw [dif_pos (show p.castSucc.val < L.length from p.isLt)]
    simp [hpdef, hL, List.get_eq_getElem]
  have hr2 : (fun j : Fin (L.length + 1) => if hj : j.val < L.length then deg (L.get ⟨j.val, hj⟩) else deg o) p.succ = deg y := by
    show (if h : p.succ.val < L.length then deg (L.get ⟨p.succ.val, h⟩)
      else deg o) = deg y
    rw [dif_pos (show p.succ.val < L.length by
      rw [show (p.succ).val = l₁.length + 1 from rfl]; omega)]
    simp [hpdef, hL, List.get_eq_getElem]
  rw [bulkKoszulSign_swap_adjacent (fun i =>
    (((fun j : Fin (L.length + 1) => if hj : j.val < L.length then deg (L.get ⟨j.val, hj⟩) else deg o) i : ℕ) : ℤ)) p.castSucc p.succ rfl] at htup
  by_cases hxy : odd x = true ∧ odd y = true
  · have hdx : Odd (deg x) := by
      rw [Nat.odd_iff]
      have h := hxy.1
      rw [hodd x] at h
      exact of_decide_eq_true h
    have hdy : Odd (deg y) := by
      rw [Nat.odd_iff]
      have h := hxy.2
      rw [hodd y] at h
      exact of_decide_eq_true h
    have hodd' : Odd (((fun j : Fin (L.length + 1) => if hj : j.val < L.length then deg (L.get ⟨j.val, hj⟩) else deg o) p.castSucc : ℕ) : ℤ) ∧
        Odd (((fun j : Fin (L.length + 1) => if hj : j.val < L.length then deg (L.get ⟨j.val, hj⟩) else deg o) p.succ : ℕ) : ℤ) := by
      rw [hr1, hr2]
      exact ⟨(Int.odd_natCast _).mpr hdx, (Int.odd_natCast _).mpr hdy⟩
    simp only [hodd', if_true, Int.cast_neg, Int.cast_one] at htup
    simp only [hxy, if_true, pow_one]
    rw [htup, smul_smul]
    simp
  · have hodd' : ¬ (Odd (((fun j : Fin (L.length + 1) => if hj : j.val < L.length then deg (L.get ⟨j.val, hj⟩) else deg o) p.castSucc : ℕ) : ℤ) ∧
        Odd (((fun j : Fin (L.length + 1) => if hj : j.val < L.length then deg (L.get ⟨j.val, hj⟩) else deg o) p.succ : ℕ) : ℤ)) := by
      rintro ⟨h1, h2⟩
      rw [hr1] at h1
      rw [hr2] at h2
      apply hxy
      constructor
      · rw [hodd x]
        simp [Nat.odd_iff.mp ((Int.odd_natCast _).mp h1)]
      · rw [hodd y]
        simp [Nat.odd_iff.mp ((Int.odd_natCast _).mp h2)]
    simp only [hodd', if_false, Int.cast_one, one_smul] at htup
    simp only [hxy, if_false, pow_zero, one_smul]
    exact htup.symm

/-- At cotangent power zero, the identified correlator vanishes when the bulk word
already contains the odd basis letter `i` and the leading insertion is `b i` again. -/
theorem ordinaryCor_eq_zero_of_odd_repeat (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (i t : Fin N)
    (P : ℕ → Prop) [DecidablePred P] (word : List (Fin N))
    (hword : i ∈ word) (hi : odd i = true) :
    cor d 0 (b i :: (gradedSign P (b t)) :: word.map (⇑b)) = 0 := by
  classical
  have hgs : gradedSign P (b t) =
      (if P (deg t) then (-1 : ℂ) else 1) • b t :=
    gradedSign_basis Y b deg hb P t
  have hrep : ∀ (pre mid post : List (Fin N)),
      cor d 0 ((pre ++ i :: mid ++ i :: post).map ⇑b) = 0 := by
    intro pre mid
    induction mid generalizing pre with
    | nil =>
      intro post
      have hg : (pre ++ [i] ++ i :: post) = pre ++ i :: i :: post := by
        simp [List.append_assoc]
      rw [hg]
      have h := ordinaryCor_adjacent_swap Y b deg odd hodd hb B cor hIn d pre i i post
      simp only [hi, and_self, ↓reduceIte, pow_one] at h
      have h2 : (2 : ℂ) • cor d 0 ((pre ++ i :: i :: post).map ⇑b) = 0 := by
        rw [two_smul]
        have hc := congrArg (fun y => cor d 0 ((pre ++ i :: i :: post).map ⇑b) + y) h
        simpa using hc
      calc cor d 0 ((pre ++ i :: i :: post).map ⇑b) =
            (2 : ℂ)⁻¹ • ((2 : ℂ) • cor d 0 ((pre ++ i :: i :: post).map ⇑b)) := by
            rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
        _ = 0 := by rw [h2, smul_zero]
    | cons a mid ih =>
      intro post
      have hg : (pre ++ i :: a :: mid ++ i :: post) =
          pre ++ i :: a :: (mid ++ i :: post) := by
        simp [List.append_assoc]
      rw [hg, ordinaryCor_adjacent_swap Y b deg odd hodd hb B cor hIn d pre i a
        (mid ++ i :: post)]
      have hpre : (pre ++ a :: i :: (mid ++ i :: post)) =
          (pre ++ [a]) ++ i :: mid ++ i :: post := by
        simp [List.append_assoc]
      rw [hpre, ih, smul_zero]
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hword
  rw [hgs, hl]
  have hlist : b i :: ((if P (deg t) then (-1 : ℂ) else 1) • b t) ::
        (l₁ ++ i :: l₂).map ⇑b =
      [b i] ++ ((if P (deg t) then (-1 : ℂ) else 1) • b t) ::
        (l₁ ++ i :: l₂).map ⇑b := rfl
  rw [hlist, ordinaryCor_smul_insert Y B cor hIn d 0 [b i] ((l₁ ++ i :: l₂).map ⇑b)]
  have hlist2 : ([b i] ++ b t :: (l₁ ++ i :: l₂).map ⇑b) =
      (([] : List (Fin N)) ++ i :: (t :: l₁) ++ i :: l₂).map ⇑b := by
    simp [List.map_append]
  rw [hlist2, hrep, smul_zero]

/-- The cotangent-power-zero insert identity for the identified correlator: the
left-derivative coefficient at `m + e_i` against insertions starting with `b t` equals
the signed bulk coefficient at `m` against insertions starting with `b i` and the
graded-signed `b t`. -/
theorem ordinaryCor_insert_identity (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (i t : Fin N) (m : Fin N →₀ ℕ)
    (hsq : ∀ j, odd j = true → m j ≤ 1) (hnot : ¬ (odd i = true ∧ 1 ≤ m i)) :
    (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : ℂ)) •
        (((-1 : ℂ) ^ (if odd t = true then
            (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) •
          descendantBulkCoefficient odd (m + Finsupp.single i 1)
            (fun word => cor d 0 (b t :: word.map (⇑b)))) =
      ((-1 : ℤ) ^ (if odd i = true then
          TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m else 0)) •
        descendantBulkCoefficient odd m (fun word => cor d 0 (b i ::
          (gradedSign (fun k => Odd k ∧
            Odd ((TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0)) m))
            (b t)) :: word.map (⇑b))) := by
  classical
  have hsymC : ∀ (l₁ : List (Fin N)) (x y : Fin N) (l₂ : List (Fin N)),
      (fun w => cor d 0 (b t :: w.map ⇑b)) (l₁ ++ x :: y :: l₂) =
        ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          (fun w => cor d 0 (b t :: w.map ⇑b)) (l₁ ++ y :: x :: l₂) := by
    intro l₁ x y l₂
    show cor d 0 (b t :: (l₁ ++ x :: y :: l₂).map ⇑b) =
      ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
        cor d 0 (b t :: (l₁ ++ y :: x :: l₂).map ⇑b)
    have hswap := ordinaryCor_adjacent_swap Y b deg odd hodd hb B cor hIn d
      (t :: l₁) x y l₂
    simp only [List.cons_append, List.map_cons] at hswap
    rw [hswap]
    by_cases hxy : odd x = true ∧ odd y = true <;> simp [hxy]
  have habs := fourierLeft_insert_descendantBulkCoefficient (I := Fin N)
    (R := Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    odd (fun w => cor d 0 (b t :: w.map ⇑b)) hsymC i m
  simp only [List.map_cons] at habs
  have hcountGen : ∀ mm : Fin N →₀ ℕ, mm.toMultiset.countP (fun j => odd j = true) =
      mm.toMultiset.toList.countP odd := by
    intro mm
    conv_lhs => rw [← Multiset.coe_toList (s := mm.toMultiset), Multiset.coe_countP]
    apply List.countP_congr
    intro a _
    cases ha : odd a <;> simp [ha]
  have hcount : m.toMultiset.countP (fun j => odd j = true) =
      m.toMultiset.toList.countP odd := hcountGen m
  have hEi : (if odd i = true then m.toMultiset.countP (fun j => odd j = true) else 0) =
      (if odd i = true then m.toMultiset.toList.countP odd else 0) := by
    by_cases hi : odd i = true <;> simp [hi, hcount]
  have hEod : TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m =
      m.toMultiset.toList.countP odd := oddDegree_eq_countP odd m
  have hmoncount : (m + Finsupp.single i 1).toMultiset.toList.countP odd =
      m.toMultiset.toList.countP odd + (if odd i = true then 1 else 0) := by
    have hms : (m + Finsupp.single i 1).toMultiset = i ::ₘ m.toMultiset := by
      rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single]
      simp [add_comm]
    rw [← hcountGen (m + Finsupp.single i 1), hms, Multiset.countP_cons, hcount]
  have hEt : (if odd t = true then
        (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0) =
      (if odd t = true then
        m.toMultiset.toList.countP odd + (if odd i = true then 1 else 0) else 0) := by
    by_cases ht : odd t = true
    · rw [if_pos ht, if_pos ht]
      exact hmoncount
    · simp [ht]
  set q : ℚ := (if Odd (deg t) ∧
      Odd (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m)
      then (-1 : ℚ) else 1) *
    ((-1 : ℚ) ^ (if odd i = true ∧ odd t = true then 1 else 0)) with hqdef
  have heval : ∀ w : List (Fin N),
      cor d 0 (b i ::
        (gradedSign (fun k => Odd k ∧
          Odd ((TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0)) m))
          (b t)) :: w.map ⇑b) =
        q • cor d 0 (b t :: b i :: w.map ⇑b) := by
    intro w
    have hgs := gradedSign_basis Y b deg hb
      (fun k => Odd k ∧
        Odd ((TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0)) m)) t
    rw [hgs]
    show cor d 0 ([b i] ++ ((if Odd (deg t) ∧
        Odd (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m)
        then (-1 : ℂ) else 1) • b t) :: w.map ⇑b) =
      q • cor d 0 (b t :: b i :: w.map ⇑b)
    rw [ordinaryCor_smul_insert Y B cor hIn d 0 [b i] (w.map ⇑b)]
    have hswap := ordinaryCor_adjacent_swap Y b deg odd hodd hb B cor hIn d [] i t w
    simp only [List.nil_append, List.map_cons] at hswap
    rw [show ([b i] ++ b t :: w.map ⇑b) = (b i :: b t :: w.map ⇑b) from rfl, hswap,
      smul_smul]
    have hcast : ((if Odd (deg t) ∧
          Odd (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m)
          then (-1 : ℂ) else 1) *
        ((-1 : ℂ) ^ (if odd i = true ∧ odd t = true then 1 else 0))) =
        ((q : ℚ) : ℂ) := by
      rw [hqdef]
      push_cast; by_cases hP : Odd (deg t) ∧
          Odd (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m) <;>
        simp [hP]
    rw [hcast, Rat.cast_smul_eq_qsmul]
  have hDBCeq : descendantBulkCoefficient odd m (fun w => cor d 0 (b i ::
        (gradedSign (fun k => Odd k ∧
          Odd ((TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0)) m))
          (b t)) :: w.map ⇑b)) =
      q • descendantBulkCoefficient odd m
        (fun w => cor d 0 (b t :: b i :: w.map ⇑b)) := by
    have hmap := descendantBulkCoefficient_map
      (q • (LinearMap.id :
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →ₗ[ℚ]
          Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)))
      odd m (fun w => cor d 0 (b t :: b i :: w.map ⇑b))
    calc descendantBulkCoefficient odd m (fun w => cor d 0 (b i ::
            (gradedSign (fun k => Odd k ∧
              Odd ((TauCeti.oddDegree
                (fun t => if odd t = true then (1 : ZMod 2) else 0)) m))
              (b t)) :: w.map ⇑b)) =
          descendantBulkCoefficient odd m (fun w =>
            (q • (LinearMap.id :
              Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →ₗ[ℚ]
                Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)))
              (cor d 0 (b t :: b i :: w.map ⇑b))) := by
          congr 1
          funext w
          simp only [LinearMap.smul_apply, LinearMap.id_apply]
          exact heval w
      _ = (q • (LinearMap.id :
            Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →ₗ[ℚ]
              Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)))
            (descendantBulkCoefficient odd m
              (fun w => cor d 0 (b t :: b i :: w.map ⇑b))) := hmap.symm
      _ = q • descendantBulkCoefficient odd m
            (fun w => cor d 0 (b t :: b i :: w.map ⇑b)) := by simp
  have hLHS : (((fourierLeftBulkCoefficient
        (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : ℂ)) •
        (((-1 : ℂ) ^ (if odd t = true then
            (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) •
          descendantBulkCoefficient odd (m + Finsupp.single i 1)
            (fun word => cor d 0 (b t :: word.map (⇑b)))) =
      (((-1 : ℚ) ^ (if odd t = true then
            (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) *
        ((-1 : ℚ) ^ (if odd i = true then
            m.toMultiset.countP (fun j => odd j = true) else 0))) •
        descendantBulkCoefficient odd m
          (fun w => cor d 0 (b t :: b i :: w.map ⇑b)) := by
    have hcast : (((fourierLeftBulkCoefficient
          (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : ℂ) *
        ((-1 : ℂ) ^ (if odd t = true then
            (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0))) =
        ((((fourierLeftBulkCoefficient
          (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : ℚ) *
          ((-1 : ℚ) ^ (if odd t = true then
            (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) : ℚ) : ℂ) := by
      by_cases ht : odd t = true <;> simp [ht]
    rw [smul_smul, hcast, Rat.cast_smul_eq_qsmul]
    conv_lhs => rw [mul_comm]
    rw [← smul_smul, habs, smul_smul]
  have hRHS : (((-1 : ℤ) ^ (if odd i = true then
          TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m
          else 0)) •
        descendantBulkCoefficient odd m (fun word => cor d 0 (b i ::
          (gradedSign (fun k => Odd k ∧
            Odd ((TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0)) m))
            (b t)) :: word.map (⇑b)))) =
      (((-1 : ℚ) ^ (if odd i = true then
            TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m
            else 0)) * q) •
        descendantBulkCoefficient odd m
          (fun w => cor d 0 (b t :: b i :: w.map ⇑b)) := by
    rw [hDBCeq, ← Rat.cast_smul_eq_qsmul ℂ q]
    have hz : (((-1 : ℤ) ^ (if odd i = true then
            TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m
            else 0)) • (((q : ℚ) : ℂ) •
          descendantBulkCoefficient odd m
            (fun w => cor d 0 (b t :: b i :: w.map ⇑b)))) =
        ((-1 : ℂ) ^ (if odd i = true then
            TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m
            else 0)) • (((q : ℚ) : ℂ) •
          descendantBulkCoefficient odd m
            (fun w => cor d 0 (b t :: b i :: w.map ⇑b))) := by
      rw [← Int.cast_smul_eq_zsmul (R := ℂ)]
      simp
    rw [hz, smul_smul]
    have hcast2 : (((-1 : ℂ) ^ (if odd i = true then
            TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m
            else 0)) * ((q : ℚ) : ℂ)) =
        (((((-1 : ℚ) ^ (if odd i = true then
            TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m
            else 0)) * q : ℚ) : ℂ)) := by
      by_cases hi : odd i = true <;> simp [hi]
    rw [hcast2, Rat.cast_smul_eq_qsmul]
  have hscalar : (((-1 : ℚ) ^ (if odd t = true then
          (m + Finsupp.single i 1).toMultiset.toList.countP odd else 0)) *
        ((-1 : ℚ) ^ (if odd i = true then
            m.toMultiset.countP (fun j => odd j = true) else 0))) =
      (((-1 : ℚ) ^ (if odd i = true then
            TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m
            else 0)) * q) := by
    have hqpow : q = (-1 : ℚ) ^ ((if Odd (deg t) ∧
          Odd (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m)
          then 1 else 0) +
        (if odd i = true ∧ odd t = true then 1 else 0)) := by
      rw [hqdef, pow_add]
      by_cases hP : Odd (deg t) ∧
          Odd (TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m) <;>
        simp [hP]
    rw [hqpow, ← pow_add, ← pow_add]
    have hpar : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℚ) ^ a = (-1 : ℚ) ^ b := by
      intro a b hab
      rcases Nat.even_or_odd a with ha | ha
      · have hb : Even b := by
          rw [Nat.even_iff] at ha ⊢
          omega
        rw [ha.neg_one_pow, hb.neg_one_pow]
      · have hb : Odd b := by
          rw [Nat.odd_iff] at ha ⊢
          omega
        rw [ha.neg_one_pow, hb.neg_one_pow]
    apply hpar
    have hEod' : (if odd i = true then
          TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) m else 0) =
        (if odd i = true then m.toMultiset.toList.countP odd else 0) := by
      by_cases hi : odd i = true <;> simp [hi, hEod]
    rw [hEt, hEi, hEod']
    have hdegOdd : Odd (deg t) ↔ odd t = true := by
      simp [hodd t, Nat.odd_iff]
    have hoddE : Odd (TauCeti.oddDegree
          (fun t => if odd t = true then (1 : ZMod 2) else 0) m) ↔
        Odd (m.toMultiset.toList.countP odd) := by
      rw [hEod]
    by_cases hi : odd i = true <;> by_cases ht : odd t = true <;>
      by_cases hLc : Odd (m.toMultiset.toList.countP odd) <;>
      simp only [hi, ht, hdegOdd, hoddE, hLc, hEod, eq_self_iff_true, ite_true,
        ite_false, and_true, true_and, and_false, false_and, not_true_eq_false,
        not_false_eq_true, Bool.false_eq_true] <;>
      first
        | (rcases hLc with ⟨k, hk⟩; omega)
        | (rcases Nat.not_odd_iff_even.mp hLc with ⟨k, hk⟩; omega)
        | omega
  rw [hLHS, hRHS, hscalar]

end HodgeAtoms
