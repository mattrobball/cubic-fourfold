module

public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import Mathlib.Algebra.Algebra.Bilinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cohomology_multilinear_ext
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.degree_zero_three_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.degree_zero_three_marked_cotangent_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Data.Rat.BigOperators

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open scoped DirectSum

namespace HodgeAtoms

/-- In curve class zero with cotangent power zero, the three-point ordinary descendant
correlator of `u, v, y` equals the Poincaré pairing of `u * v` and `y`. -/
theorem ordinaryCor_zero_three_zero
    (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (u v y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    cor 0 0 [u, v] y = B (u * v) y := by
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let Hq := OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
  let change : Hq →+ H :=
    DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
  let L : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 => H) ℂ :=
    complexDescendantCorrelator Y 3 (Fin.snoc (fun _ : Fin 2 => 0) 0) 0
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  let R : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 => H) ℂ :=
    { toFun := fun w => B (w 0 * w 1) (w 2)
      map_update_add' := fun w i a b => by
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
            Function.update_of_ne h20, add_mul, map_add, LinearMap.add_apply]
        · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
            Function.update_of_ne h21, mul_add, map_add, LinearMap.add_apply]
        · simp only [Fin.reduceFinMk, Function.update_self, Function.update_of_ne h02,
            Function.update_of_ne h12, map_add]
      map_update_smul' := fun w i c a => by
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
            Function.update_of_ne h20, smul_mul_assoc, map_smul, LinearMap.smul_apply,
            RingHom.id_apply]
        · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
            Function.update_of_ne h21, mul_smul_comm, map_smul, LinearMap.smul_apply,
            RingHom.id_apply]
        · simp only [Fin.reduceFinMk, Function.update_self, Function.update_of_ne h02,
            Function.update_of_ne h12, map_smul, RingHom.id_apply] }
  have hpow0 : Fin.snoc (fun _ : Fin 2 => (0 : ℕ)) 0 = fun _ : Fin 3 => 0 := by
    funext i
    fin_cases i <;> rfl
  have hLR : L = R := by
    apply ordinaryCohomology_multilinear_ext Y 3
    intro w
    have hL : L (change ∘ w) = ((descendantCorrelators Y 3 (fun _ => 0)).1 0 w : ℚ) := by
      dsimp only [L]
      rw [complexDescendantCorrelator_rational, hpow0, descendantNumericalCorrelator_zero]
    have hR : R (change ∘ w) =
        ((descendantCorrelators Y 3 (fun _ => 0)).1 0 ![w 0 * w 1, w 2, 1] : ℚ) := by
      change B (change (w 0) * change (w 1)) (change (w 2)) = _
      rw [← rationalToComplexMap_mul, hIn.1, descendantNumericalCorrelator_zero]
    rw [hL, hR]
    congr 1
    rw [degreeZero_descendantCorrelators_three_zero Y w,
      degreeZero_descendantCorrelators_three_zero Y ![w 0 * w 1, w 2, 1]]
    congr 1
    have hw : List.ofFn w = [w 0, w 1, w 2] := rfl
    have hw' : List.ofFn ![w 0 * w 1, w 2, 1] = [w 0 * w 1, w 2, 1] := rfl
    rw [hw, hw']
    simp [mul_assoc]
  have hlist : ([u, v] : List H) = List.ofFn ![u, v] := rfl
  rw [hlist, ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn 0 0 2 ![u, v] y]
  change L (Fin.snoc ![u, v] y) = B (u * v) y
  rw [hLR]
  rfl

/-- In curve class zero with positive cotangent power at the last marking, the three-point
ordinary descendant correlator vanishes. -/
theorem ordinaryCor_zero_three_succ
    (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (k : ℕ) (u v y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    cor 0 (k + 1) [u, v] y = 0 := by
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let b : Fin 3 → ℕ := Fin.snoc (fun _ : Fin 2 => 0) (k + 1)
  let L : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 => H) ℂ :=
    complexDescendantCorrelator Y 3 b 0
  have hL0 : L = 0 := by
    apply ordinaryCohomology_multilinear_ext Y 3
    intro w
    dsimp only [L]
    rw [complexDescendantCorrelator_rational, descendantNumericalCorrelator_zero, zero_apply]
    have hb : b = fun i => if i = Fin.last 2 then k + 1 else 0 := by
      funext i
      show Fin.snoc (α := fun _ : Fin 3 => ℕ) (fun _ : Fin 2 => 0) (k + 1) i =
        if i = Fin.last 2 then k + 1 else 0
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · rw [ite_eq_right (Fin.castSucc_ne_last j)]
        exact Fin.snoc_castSucc _ _ j
      · rw [ite_eq_left rfl]
        exact Fin.snoc_last _ _
    have hw : w = Fin.cons (w 0) (Fin.snoc (fun _ => w 1) (w 2)) := by
      funext i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · fin_cases j <;> rfl
      · rfl
    have hdeg : (descendantCorrelators Y 3
        (fun i => if i = Fin.last 2 then k + 1 else 0)).1 0
        (Fin.cons (w 0) (Fin.snoc (fun _ => w 1) (w 2))) = 0 :=
      (degreeZero_descendantCorrelators_single_power_unconditional Y 1 (le_refl 1) (k + 1)
        (fun _ => w 1) (w 0) (w 2)).trans
        (ite_eq_right (show ¬ (k + 1 = 1 - 1) by omega))
    rw [hb, hw, hdeg, Rat.cast_zero]
  have hlist : ([u, v] : List H) = List.ofFn ![u, v] := rfl
  rw [hlist, ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn 0 (k + 1) 2 ![u, v] y]
  change L (Fin.snoc ![u, v] y) = 0
  rw [hL0, zero_apply]

/-- The pairing from `OrdinaryFundamentalSolutionInputs` satisfies the Frobenius associativity
identity `B (u * v) w = B u (v * w)`. -/
theorem ordinaryPairing_mul_assoc
    (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (u v w : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    B (u * v) w = B u (v * w) := by
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let Hq := OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
  let change : Hq →+ H :=
    DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  let L : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 => H) ℂ :=
    { toFun := fun x => B (x 0 * x 1) (x 2)
      map_update_add' := fun x i a b => by
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
            Function.update_of_ne h20, add_mul, map_add, LinearMap.add_apply]
        · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
            Function.update_of_ne h21, mul_add, map_add, LinearMap.add_apply]
        · simp only [Fin.reduceFinMk, Function.update_self, Function.update_of_ne h02,
            Function.update_of_ne h12, map_add]
      map_update_smul' := fun x i c a => by
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
            Function.update_of_ne h20, smul_mul_assoc, map_smul, LinearMap.smul_apply,
            RingHom.id_apply]
        · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
            Function.update_of_ne h21, mul_smul_comm, map_smul, LinearMap.smul_apply,
            RingHom.id_apply]
        · simp only [Fin.reduceFinMk, Function.update_self, Function.update_of_ne h02,
            Function.update_of_ne h12, map_smul, RingHom.id_apply] }
  let R : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 => H) ℂ :=
    { toFun := fun x => B (x 0) (x 1 * x 2)
      map_update_add' := fun x i a b => by
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
            Function.update_of_ne h20, map_add, LinearMap.add_apply]
        · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
            Function.update_of_ne h21, add_mul, map_add]
        · simp only [Fin.reduceFinMk, Function.update_self, Function.update_of_ne h02,
            Function.update_of_ne h12, mul_add, map_add]
      map_update_smul' := fun x i c a => by
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
            Function.update_of_ne h20, map_smul, LinearMap.smul_apply, RingHom.id_apply]
        · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
            Function.update_of_ne h21, smul_mul_assoc, map_smul, RingHom.id_apply]
        · simp only [Fin.reduceFinMk, Function.update_self, Function.update_of_ne h02,
            Function.update_of_ne h12, mul_smul_comm, map_smul, RingHom.id_apply] }
  have hLR : L = R := by
    apply ordinaryCohomology_multilinear_ext Y 3
    intro q
    have hL : L (change ∘ q) =
        ((descendantCorrelators Y 3 (fun _ => 0)).1 0 ![q 0 * q 1, q 2, 1] : ℚ) := by
      change B (change (q 0) * change (q 1)) (change (q 2)) = _
      rw [← rationalToComplexMap_mul, hIn.1, descendantNumericalCorrelator_zero]
    have hR : R (change ∘ q) =
        ((descendantCorrelators Y 3 (fun _ => 0)).1 0 ![q 0, q 1 * q 2, 1] : ℚ) := by
      change B (change (q 0)) (change (q 1) * change (q 2)) = _
      rw [← rationalToComplexMap_mul, hIn.1, descendantNumericalCorrelator_zero]
    rw [hL, hR]
    congr 1
    rw [degreeZero_descendantCorrelators_three_zero Y ![q 0 * q 1, q 2, 1],
      degreeZero_descendantCorrelators_three_zero Y ![q 0, q 1 * q 2, 1]]
    congr 1
    have h1 : List.ofFn ![q 0 * q 1, q 2, 1] = [q 0 * q 1, q 2, 1] := rfl
    have h2 : List.ofFn ![q 0, q 1 * q 2, 1] = [q 0, q 1 * q 2, 1] := rfl
    rw [h1, h2]
    simp [mul_assoc]
  exact congrArg (fun M => M ![u, v, w]) hLR

/-- Left multiplication by a homogeneous class of even degree is self-adjoint with respect to
the pairing from `OrdinaryFundamentalSolutionInputs`. -/
theorem ordinaryPairing_even_mul_left
    (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    {q : ℕ} (hq : Even q)
    (ξ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q))
    (u v : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    B (DirectSum.of _ q ξ * u) v = B u (DirectSum.of _ q ξ * v) := by
  rw [(ordinaryCohomologyRing_commute_of_even (ComplexPoint Y.over) hq ξ u).symm.eq]
  exact ordinaryPairing_mul_assoc Y B cor hIn u (DirectSum.of _ q ξ) v

/-- Pulling back a covector by left multiplication by a homogeneous class of even degree
corresponds under `B.symm` to left multiplication by that class. -/
theorem ordinaryPairing_symm_comp_mulLeft
    (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    {q : ℕ} (hq : Even q)
    (ξ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q))
    (G : Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) :
    B.symm (G.comp (LinearMap.mulLeft ℂ (DirectSum.of _ q ξ))) =
      DirectSum.of _ q ξ * B.symm G := by
  apply B.injective
  rw [LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro y
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply,
    ordinaryPairing_even_mul_left Y B cor hIn hq ξ (B.symm G) y,
    LinearEquiv.apply_symm_apply]

/-- An integral homology class represented by a genus-zero stable map of nonzero effective
numerical curve class is nonzero. -/
theorem represented_homology_ne_zero_of_ne_zero
    (Y : SmoothProjectiveComplexVariety)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ∈ representedStableMapHomologyClasses Y.over d)
    (hd : d ≠ 0) :
    β ≠ 0 := by
  intro hβ0
  subst hβ0
  have : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  obtain ⟨n, F, hF⟩ := hβ
  let hr := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  have : SmoothOfRelativeDimension hr.choose Y.over.hom := hr.choose_spec
  have : T2Space (ComplexPoint Y.over) := IsProjective.complexPoint_t2Space
  have : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  have hpair0 : ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
      oneCyclePairing Y.over.hom L (markedMapPointImageCycle Y.over.hom F.toStableMap.obj) = 0 := by
    intro L
    have h := stableMapPointImageCycle_pairing Y.over hr.choose L F
    exact h.trans (by simp)
  have hmem0 : markedMapPointImageCycle Y.over.hom F.toStableMap.obj ∈
      ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
        (oneCyclePairing Y.over.hom L).ker := by
    rw [AddSubgroup.mem_iInf]
    intro L
    rw [AddMonoidHom.mem_ker]
    exact hpair0 L
  have hmk0 : QuotientAddGroup.mk (markedMapPointImageCycle Y.over.hom F.toStableMap.obj) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem0
  have hd1 : d.1 = 0 := hF.symm.trans hmk0
  exact hd (Subtype.ext hd1)

/-- The string equation for the ordinary descendant correlator identified by
`OrdinaryFundamentalSolutionInputs`: in the stable range (`d ≠ 0` or `2 ≤ xs.length`),
inserting `1` at the front lowers a positive cotangent power at the last mark by one and
kills cotangent power zero. -/
theorem ordinaryCor_string
    (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
    (xs : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hst : d ≠ 0 ∨ 2 ≤ xs.length) :
    cor d (k + 1) (1 :: xs) = cor d k xs ∧ cor d 0 (1 :: xs) = 0 := by
  classical
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let Hq := OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
  let change : Hq →+ H :=
    DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
  let n := xs.length
  let b : ℕ → Fin (n + 1) → ℕ := fun m => Fin.snoc (α := fun _ => ℕ) (fun _ : Fin n => 0) m
  have hbcons : ∀ m,
      Fin.snoc (α := fun _ => ℕ) (fun _ : Fin (n + 1) => 0) m =
        Fin.cons (α := fun _ => ℕ) 0 (b m) := by
    intro m
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
    · rw [Fin.cons_succ]
      refine Fin.lastCases ?_ (fun r => ?_) j
      · have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
        rw [hlast, Fin.snoc_last, show b m (Fin.last n) = m from Fin.snoc_last _ _]
      · have hcast : r.castSucc.succ = r.succ.castSucc := rfl
        rw [hcast, Fin.snoc_castSucc, show b m r.castSucc = 0 from Fin.snoc_castSucc _ _ _]
  have hcons_rat : ∀ w : Fin (n + 1) → Hq,
      Fin.cons (α := fun _ => H) (1 : H) (change ∘ w) =
        change ∘ Fin.cons (α := fun _ => Hq) (1 : Hq) w := by
    intro w
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, Function.comp_apply]
      exact (rationalToComplexMap_one (ComplexPoint Y.over)).symm
    · simp only [Fin.cons_succ, Function.comp_apply]
  have hstab : ∀ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
      β ≠ 0 ∨ 3 ≤ n + 1 := by
    intro β hβ
    rcases hst with hd | hn
    · exact Or.inl (represented_homology_ne_zero_of_ne_zero Y d β
        ((Set.Finite.mem_toFinset _).mp hβ) hd)
    · exact Or.inr (by omega)
  have hML1 :
      (complexDescendantCorrelator Y (n + 2)
        (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin (n + 1) => 0) (k + 1)) d).curryLeft 1 =
      complexDescendantCorrelator Y (n + 1) (b k) d := by
    apply ordinaryCohomology_multilinear_ext Y (n + 1)
    intro w
    change complexDescendantCorrelator Y (n + 2)
        (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin (n + 1) => 0) (k + 1)) d
        (Fin.cons (α := fun _ => H) (1 : H) (change ∘ w)) =
      complexDescendantCorrelator Y (n + 1) (b k) d (change ∘ w)
    rw [hcons_rat, complexDescendantCorrelator_rational, complexDescendantCorrelator_rational,
      hbcons (k + 1), descendantNumericalCorrelator_eq_sum, descendantNumericalCorrelator_eq_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro β hβ
    rw [(descendantString Y (n + 1) β (hstab β hβ) (b (k + 1)) w).1, Fin.sum_univ_castSucc]
    have hzero : (∑ j : Fin n,
        if b (k + 1) j.castSucc = 0 then (0 : ℚ) else
          (descendantCorrelators Y (n + 1)
            (Function.update (b (k + 1)) j.castSucc (b (k + 1) j.castSucc - 1))).1 β w) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hj : b (k + 1) j.castSucc = 0 := Fin.snoc_castSucc _ _ _
      simp [hj]
    rw [hzero, zero_add]
    have hlast : b (k + 1) (Fin.last n) = k + 1 := Fin.snoc_last _ _
    rw [hlast]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hupd : Function.update (b (k + 1)) (Fin.last n) k = b k := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Function.update_self, b]
      · rw [Function.update_of_ne (Fin.castSucc_ne_last j)]
        simp [b]
    rw [hupd]
  have hML0 :
      (complexDescendantCorrelator Y (n + 2)
        (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin (n + 1) => 0) 0) d).curryLeft 1 = 0 := by
    apply ordinaryCohomology_multilinear_ext Y (n + 1)
    intro w
    change complexDescendantCorrelator Y (n + 2)
        (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin (n + 1) => 0) 0) d
        (Fin.cons (α := fun _ => H) (1 : H) (change ∘ w)) = 0
    rw [hcons_rat, complexDescendantCorrelator_rational, hbcons 0,
      descendantNumericalCorrelator_eq_sum]
    have hsum0 : ∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
        (descendantCorrelators Y (n + 2) (Fin.cons (α := fun _ => ℕ) 0 (b 0))).1 β
          (Fin.cons (α := fun _ => Hq) 1 w) = 0 := by
      apply Finset.sum_eq_zero
      intro β hβ
      rw [(descendantString Y (n + 1) β (hstab β hβ) (b 0) w).1]
      apply Finset.sum_eq_zero
      intro i _
      have hi : b 0 i = 0 := by
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [b]
      simp [hi]
    rw [hsum0, Rat.cast_zero]
  have hsnoc_cons : ∀ y : H,
      Fin.snoc (α := fun _ => H) (Fin.cons (α := fun _ => H) (1 : H) xs.get) y =
        Fin.cons (α := fun _ => H) (1 : H) (Fin.snoc (α := fun _ => H) xs.get y) := by
    intro y
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
      have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc, Fin.cons_zero]
    · rw [Fin.cons_succ]
      refine Fin.lastCases ?_ (fun r => ?_) j
      · have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
        rw [hlast, Fin.snoc_last, Fin.snoc_last]
      · have hcast : r.castSucc.succ = r.succ.castSucc := rfl
        rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.cons_succ]
  have hlist1 : (1 : H) :: xs = List.ofFn (Fin.cons (α := fun _ => H) (1 : H) xs.get) := by
    rw [List.ofFn_cons, List.ofFn_get]
  constructor
  · apply LinearMap.ext
    intro y
    conv_lhs => rw [hlist1]
    conv_rhs => rw [← List.ofFn_get xs]
    rw [ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d (k + 1) (n + 1)
        (Fin.cons (α := fun _ => H) 1 xs.get) y,
      ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d k n xs.get y,
      hsnoc_cons y]
    exact congrArg (fun M => M (Fin.snoc xs.get y)) hML1
  · apply LinearMap.ext
    intro y
    rw [LinearMap.zero_apply, hlist1,
      ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d 0 (n + 1)
        (Fin.cons (α := fun _ => H) 1 xs.get) y,
      hsnoc_cons y]
    exact congrArg (fun M => M (Fin.snoc xs.get y)) hML0

end HodgeAtoms
