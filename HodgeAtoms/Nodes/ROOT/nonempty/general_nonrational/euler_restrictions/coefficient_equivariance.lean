module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.actual_tangent_first_chern_class_tc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.pairing_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.tangent_chern_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.unit_class_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.value_commute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.series_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.fixed_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.coefficient_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.tensor_sum_fixed
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Subobject.NoetherianObject

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Every coefficient `C_{β,I}` of `Q^β x^I` in the restricted quantum Euler operator
`κ_Y = (c₁(T_Y) + u·1 + Σ_{i>m} (1 - k_i) t_i φ_i) ⋆_x` is a `ℂ`-linear endomorphism of
`H^*(Y;ℂ)` commuting with every complex point `g` of the Hodge group of `H^*(Y;ℚ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance"]
theorem restrictedEulerCoefficient_hodge_commute
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (k : {i : Fin (s + 1) // m < i.val} → ℕ)
    (hk : ∀ i, 2 ≤ k i ∧ deg i.1 = 2 * k i)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let X : Type := ⨁ n : ℕ, Singular.Cohomology ℂ T n
    let V : Type := Option {i : Fin (s + 1) // m < i.val}
    let Chat : Type := TauCeti.NovikovSeries (MvPowerSeries V ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A)
    let HC : ℕ → Type := fun r =>
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    let compareC (r : ℕ) : HC r ≃ₗ[ℂ] Singular.Cohomology ℂ T r :=
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
    let HC' : ℕ → Type := fun r =>
      ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op T))
    let uliftC (r : ℕ) : HC' r ≃ₗ[ℂ] Singular.Cohomology ℂ T r :=
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv.trans
        (compareC r)
    let toX : (⨁ r : ℕ, HC' r) ≃ₗ[ℂ] X := DirectSum.congrLinearEquiv (fun r => uliftC r)
    let H : Type := ⨁ r : ℕ, (Singular.Cohomology ℚ T r : Type)
    letI : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
    let D : RationalHodgeStructure H := TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over
    let liftRational := DirectSum.congrLinearEquiv fun r : ℕ =>
      let rawToTauCeti :=
        (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) r).mapIso
          (bettiHcCochainIso ℚ T).symm
      rawToTauCeti.toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ r).symm.toLinearEquiv
    let E : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] X :=
      ((liftRational.baseChange ℚ ℂ _ _).trans
        (smoothProjectiveTotalBettiCoefficientComparison Y.over).1).trans toX
    let φC : Fin (s + 1) → X := fun j => toX (φ j).val
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let c₁ : X := toX (DirectSum.of HC' 2 (actualTangentFirstChernClassTC Y N))
    let coordinate (v : V) : Chat :=
      TauCeti.NovikovSeries.single 0 (MvPowerSeries.X v)
    letI : Module Chat (X ⊗[ℂ] Chat) :=
      (TensorProduct.comm ℂ Chat X).symm.toAddEquiv.module Chat
    let eulerClass : X ⊗[ℂ] Chat :=
      c₁ ⊗ₜ[ℂ] (1 : Chat) + φC 0 ⊗ₜ[ℂ] coordinate none +
        ∑ i : {i : Fin (s + 1) // m < i.val},
          φC i.1 ⊗ₜ[ℂ] (((1 : ℤ) - (k i : ℤ)) • coordinate (some i))
    let κ : X ⊗[ℂ] Chat →ₗ[Chat] X ⊗[ℂ] Chat :=
      restrictedProduct Y A hA s m hms φ deg hφ hunit hdeg2
        (fun i hi => ⟨k ⟨i, hi⟩, (hk ⟨i, hi⟩).1, (hk ⟨i, hi⟩).2⟩) L e eulerClass
    let coefficient (β : ↥(effectiveNumericalCurveClasses Y.structureMap)) (I : V →₀ ℕ) :
        Chat →ₗ[ℂ] ℂ :=
      { toFun := fun f => MvPowerSeries.coeff I (f.coeff β)
        map_add' := fun a b =>
          (congrArg (MvPowerSeries.coeff I) (TauCeti.NovikovSeries.coeff_add a b β)).trans
            (map_add (MvPowerSeries.coeff I) _ _)
        map_smul' := fun c a =>
          (congrArg (MvPowerSeries.coeff I) (TauCeti.NovikovSeries.coeff_smul c a β)).trans
            (map_smul (MvPowerSeries.coeff I) c _) }
    let C (β : ↥(effectiveNumericalCurveClasses Y.structureMap)) (I : V →₀ ℕ) : X → X :=
      fun v => TensorProduct.rid ℂ X
        (TensorProduct.map LinearMap.id (coefficient β I) (κ (v ⊗ₜ[ℂ] (1 : Chat))))
    ∀ (β : ↥(effectiveNumericalCurveClasses Y.structureMap)) (I : V →₀ ℕ),
      IsLinearMap ℂ (C β I) ∧
      ∀ g,
        let gX : X ≃ₗ[ℂ] X :=
          (E.symm.trans (hodgeGroupComplexPointActionHom H D g)).trans E
        gX ∘ C β I = C β I ∘ gX := by
  intro T X V Chat HC compareC HC' uliftC toX H D liftRational E φC N c₁ coordinate eulerClass κ
    coefficient C β I
  refine ⟨restrictedCoefficient_isLinear (K := ℂ) (R := Chat) (V := X) κ
    (fun t : X ⊗[ℂ] Chat => TensorProduct.rid ℂ X (TensorProduct.map LinearMap.id (coefficient β I) t))
    (fun a b => by simp only [map_add]) (fun r t => by simp only [map_smul]),
    fun g => funext fun v => ?_⟩
  have _ : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
  have hE : E = eulerBettiComparison Y := by
    have ht : toX = complexPointULiftToBetti Y.over :=
      LinearEquiv.ext (ulift_total_comparison_eq Y)
    simp only [E, ht, eulerBettiComparison.eq_def, liftRational, T]
  clear_value E
  subst hE
  let gX : X ≃ₗ[ℂ] X := ((eulerBettiComparison Y).symm.trans
    (hodgeGroupComplexPointActionHom H D g)).trans (eulerBettiComparison Y)
  have hto (a : ⨁ r : ℕ, HC' r) : toX a = complexPointULiftToBetti Y.over a :=
    ulift_total_comparison_eq Y a
  have hfix := eulerBetti_fixes_classes Y g
  have hfixX (a : ⨁ r : ℕ, HC' r) (ha : a ∈ (hodgeClassSpaces Y).1.1) : gX (toX a) = toX a :=
    (congrArg gX (hto a)).trans ((hfix a ha).trans (hto a).symm)
  have hφfix (j : Fin (s + 1)) : gX (φC j) = φC j := hfixX _ (φ j).2
  have hc1fix : gX c₁ = c₁ := hfixX _ (actualTangentFirstChernClassTC_mem_hodgeClassSpaces Y)
  have hbulk (j : Fin (s + 1)) :
      gX (restrictedBulkInsertion Y s φ j) = restrictedBulkInsertion Y s φ j :=
    hfix _ (φ j).2
  have toX_of : ∀ (r : ℕ) (a : HC' r), toX (DirectSum.of HC' r a) =
      DirectSum.of (fun r => Singular.Cohomology ℂ T r) r (uliftC r a) := fun r a =>
    DFinsupp.mapRange_single (hf := fun r => (uliftC r).map_zero)
  have hunitX : DirectSum.of (fun r => Singular.Cohomology ℂ T r) 0
      (Singular.cohomologyUnitZero ℂ T) = φC 0 := by
    change _ = toX (φ 0).val
    rw [hunit]
    refine Eq.trans ?_ (toX_of 0 _).symm
    have hc : compareC 0 = complexBettiCompare T 0 := (complexBettiCompare_eq_choose T 0).symm
    have hu : uliftC 0
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
          (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
            (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))) =
        Singular.cohomologyUnitZero ℂ T :=
      (congrArg (fun e =>
        ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 0).toLinearEquiv.trans e) _)
        hc).trans (unitClass_comparison Y)
    exact congrArg _ hu.symm
  have hpath : PathConnectedSpace T :=
    (ComplexPoint.pathConnectedSpace_iff_connectedSpace (X := Y.over)).2 (complexPoint_connectedSpace Y.over)
  have hzero := eulerBetti_fixes_degree_zero (R := ℂ) T gX
    ((congrArg gX hunitX).trans ((hφfix 0).trans hunitX.symm))
  have hser := restrictedCorrelatorSeries_invariant Y A hA s m φ gX hbulk hzero
    (fun n d w => eulerBetti_correlator_invariant Y g n d w)
  have hBg (x y : X) : (canonicalPoincarePairing Y).1 (gX x) (gX y) =
      (canonicalPoincarePairing Y).1 x y := eulerBetti_pairing_invariant Y g x y
  exact restrictedProductValue_coefficient_commute Y A hA s m φ L e (canonicalPoincarePairing Y)
    gX hBg hser eulerClass
    (fun G hG hadd => tensor_sum_fixed (fun x => gX x) _ _ _ _ _ _ hc1fix (hφfix 0)
      (fun i => hφfix i.1) G hG hadd) (coefficient β I) v

end HodgeAtoms
