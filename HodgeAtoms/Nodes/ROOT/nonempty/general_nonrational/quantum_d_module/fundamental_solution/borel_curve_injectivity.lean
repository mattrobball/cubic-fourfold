module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
import HodgeAtoms.Nodes.def.chow.proper_pushforward_public.map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicTopology
open scoped TensorProduct
open HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass cyclesMap
  mem_cyclesOfDimension_iff mem_pointsOfDimension)
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Lift arbitrary degree-two cohomology classes, including the Chern classes of the
source. Numerical triviality on the target then annihilates all the source degrees. -/
theorem numericalPushforward_injective_of_surjective {X Y : Over S}
    [IsIntegral X.left] [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [IsIntegral Y.left] [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
    [LocallyOfFiniteType (X.left ↘ S)] [LocallyOfFiniteType (Y.left ↘ S)]
    (m n : ℕ) [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension n Y.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (f : X ⟶ Y) [IsProper f.left]
    (hs : Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
      (k := ℂ) (M := ModuleCat.of ℂ ℂ) (complexAnalytification.map f) 2).hom) :
    Function.Injective (properNumericalCurvePushforward f.left f.w) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro d
  induction d using QuotientAddGroup.induction_on with
  | _ z =>
    intro hz
    rw [properNumericalCurvePushforward_mk] at hz
    have hz' := AddSubgroup.mem_iInf.mp ((QuotientAddGroup.eq_zero_iff _).mp hz)
    let a : cyclesOfDimension X.left 1 :=
      ⟨z.1, mem_cyclesOfDimension_iff.mpr fun x hx =>
        mem_pointsOfDimension.mpr ⟨1, z.2 x hx, rfl⟩⟩
    let t := (1 : ℚ) ⊗ₜ[ℤ] cycleClass a
    have hpush : projectiveCycleClass Y 1
        ((1 : ℚ) ⊗ₜ[ℤ] cycleClass (cyclesMap ℂ f.left a)) =
        Singular.homologyMap ℚ 2 (complexAnalytification.map f) (projectiveCycleClass X 1 t) := by
      have h := projectiveCycleClass_proper_pushforward X Y f 1 t
      dsimp only [t, TensorProduct.map_tmul, LinearMap.id_apply] at h
      change projectiveCycleClass Y 1 ((1 : ℚ) ⊗ₜ[ℤ]
        HodgeAtoms.Chow.ChowGroup.map ℂ f.left (cycleClass a)) = _ at h
      rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass] at h
      exact h
    obtain ⟨p,hp,hc,_⟩ := (numericalPairing X m).2
    have hzero (ξ : (TopCat.of (ComplexPoint X)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :
        p ξ (QuotientAddGroup.mk z) = 0 := by
      obtain ⟨η,rfl⟩ := hs ξ
      refine (hp _ z).trans ?_
      change mixedKroneckerPairing ℂ _ 2
        (TopCat.singularCohomologyMap (complexAnalytification.map f) 2 η)
        (projectiveCycleClass X 1 t) = 0
      refine (mixedKroneckerPairing_naturality ℂ (complexAnalytification.map f) 2 η
        (projectiveCycleClass X 1 t)).trans ?_
      rw [← hpush]
      have he := TauCeti.AlgebraicGeometry.Chow.coe_cyclesMap (k := ℂ) f.left a
      let b : cyclesOfDimension Y.left 1 :=
        ⟨AlgebraicCycle.map f.left Order.height Order.height z.1, by
          change AlgebraicCycle.map f.left Order.height Order.height a.1 ∈ _
          rw [← he]
          exact (cyclesMap ℂ f.left a).property⟩
      have hb : cyclesMap ℂ f.left a = b := Subtype.ext he
      rw [hb]
      exact (numericalPairing Y n).1 _ (fun L => AddMonoidHom.mem_ker.mp (hz' L)) η
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    apply AddSubgroup.mem_iInf.mpr
    intro L
    apply AddMonoidHom.mem_ker.mpr
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_zero, ← hc L z]
    exact hzero _

/-- Restriction of the injective numerical homomorphism to effective curves. -/
theorem effectiveInclusion_injective_of_surjective {W V : SmoothProjectiveComplexVariety}
    (f : W.over ⟶ V.over) [IsClosedImmersion f.left]
    (hs : Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
      (k := ℂ) (M := ModuleCat.of ℂ ℂ) (complexAnalytification.map f) 2).hom) :
    Function.Injective (numericalInclusionPushforward (Z := W) (Y := V) f.left f.w) := by
  have : IsLocallyNoetherian W.over.left := LocallyOfFiniteType.isLocallyNoetherian W.over.hom
  have : IsLocallyNoetherian V.over.left := LocallyOfFiniteType.isLocallyNoetherian V.over.hom
  have : LocallyOfFiniteType (W.over.left ↘ S) :=
    inferInstanceAs (LocallyOfFiniteType W.over.hom)
  have : LocallyOfFiniteType (V.over.left ↘ S) :=
    inferInstanceAs (LocallyOfFiniteType V.over.hom)
  have := ComplexPoint.secondCountableTopology W.over
  have := ComplexPoint.secondCountableTopology V.over
  intro x y h
  have he := congrArg Subtype.val h
  rw [BlowupCoefficientRings.numericalInclusionPushforward_coe,
      BlowupCoefficientRings.numericalInclusionPushforward_coe] at he
  exact Subtype.ext (numericalPushforward_injective_of_surjective
    (TopologicalSpace.dim W.over.left) (TopologicalSpace.dim V.over.left) f hs he)

end HodgeAtoms
