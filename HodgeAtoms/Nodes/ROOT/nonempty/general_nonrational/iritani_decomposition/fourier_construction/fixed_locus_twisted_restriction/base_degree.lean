module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pairing_expansion
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.base_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.lam_linearity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
open scoped TensorProduct
local notation "Alg(" U ")" => (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom U))))
/-- A zero-cycle whose pushforward is the point class pairs to one with the cohomological unit. -/
theorem bigJFixed_base_degree (Z : Over S) [AlgebraicGeometry.IsIntegral Z.left]
    [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
    (hp : IsProperMorphismDMStacks (schemeStackOver_dm_ft Z) (baseStackL_dm ℂ) (toBaseHomL Rep(Z)))
    (z : rationalChowGroup (schemeStack Z.left) 0)
    (hz : ((exists_addEquiv_chowGroup_schemeStack ℂ S 0).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
      (chowProperPushforward ℂ 0 (schemeStackOver_dm_ft Z) (baseStackL_dm ℂ) (toBaseHomL Rep(Z)) hp z) =
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 S) 0)) :
    letI : Z.left.Over S := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ S) := inferInstanceAs (LocallyOfFiniteType Z.hom)
    mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Z)) 0
      ((1 : OrdinaryCohomologyRing (ComplexPoint Z) ℂ) 0)
      (projectiveCycleClass Z 0
        (((exists_addEquiv_chowGroup_schemeStack ℂ Z.left 0).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ) z)) = 1 := by
  letI : Z.left.Over S := ⟨Z.hom⟩
  letI : LocallyOfFiniteType (Z.left ↘ S) := inferInstanceAs (LocallyOfFiniteType Z.hom)
  letI : (Over.mk (𝟙 S)).left.Over S := ⟨(Over.mk (𝟙 S)).hom⟩
  letI : LocallyOfFiniteType ((Over.mk (𝟙 S)).left ↘ S) :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  letI : AlgebraicGeometry.IsIntegral (Over.mk (𝟙 S)).left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral S)
  letI : IsLocallyNoetherian (Over.mk (𝟙 S)).left :=
    inferInstanceAs (IsLocallyNoetherian S)
  letI : IsProjective (Over.mk (𝟙 S)).hom :=
    complexSpecIdentity_isProjective
  have he : ∀ (U : Scheme.{0}) (x : Rep(Z).X.toSchPseudofunctor.obj ⟨op U⟩),
      ((schemeStackMap (Over.homMk Z.hom : Z ⟶ Over.mk (𝟙 S)).left).app ⟨op U⟩).toFunctor.obj x =
        ((toBaseHomL Rep(Z)).left.app ⟨op U⟩).toFunctor.obj
          ((((𝟙 Rep(Z).toOver : StackOver.Hom Rep(Z) Rep(Z))).left.app ⟨op U⟩).toFunctor.obj x) := by
    intro U x
    rw [toBaseHomL_left]
    rfl
  have hgen := bigJFixed_generator_push Z (Over.mk (𝟙 S)) Rep(Z)
    (schemeStackOver_dm_ft Z) (schemeStackOver_dm_ft Z) (baseStackL_dm ℂ)
    (𝟙 Rep(Z).toOver) (dmStackProperIdentity Rep(Z) (schemeStackOver_dm_ft Z))
    (toBaseHomL Rep(Z)) hp (Over.homMk Z.hom : Z ⟶ Over.mk (𝟙 S)) he 0 z
    (1 : OrdinaryCohomologyRing (ComplexPoint (Over.mk (𝟙 S))) ℂ)
  refine Eq.trans (Eq.trans (congrArg
    (fun w => mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Z)) 0 (w 0)
      (projectiveCycleClass Z 0
        (((exists_addEquiv_chowGroup_schemeStack ℂ Z.left 0).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ) z)))
    (map_one (ordinaryCohomologyPullback ℂ
      (complexAnalytification.map (Over.homMk Z.hom : Z ⟶ Over.mk (𝟙 S))).hom)).symm) hgen.symm) ?_
  have hidz : chowProperPushforward ℂ (((0 : ℕ)) : ℤ) (schemeStackOver_dm_ft Z)
      (schemeStackOver_dm_ft Z) (𝟙 Rep(Z).toOver)
      (dmStackProperIdentity Rep(Z) (schemeStackOver_dm_ft Z)) z = z :=
    LinearMap.congr_fun (chowProperPushforward_id ℂ (((0 : ℕ)) : ℤ)
      (schemeStackOver_dm_ft Z)).2 z
  have hsec := mixedKroneckerPairing_zero_one_closedSubschemeCycle_section
    (Over.mk (𝟙 S)) (𝟙 S) (CategoryTheory.Category.id_comp _)
  have hone : ((1 : OrdinaryCohomologyRing (ComplexPoint (Over.mk (𝟙 S))) ℂ) 0) =
      (TopCat.of (ComplexPoint (Over.mk (𝟙 S)))).singularCohomologyZeroOne (k := ℂ) := by
    simp [one_ordinaryCohomologyRing]
  rw [hidz]
  show mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (Over.mk (𝟙 S)))) 0
    ((1 : OrdinaryCohomologyRing (ComplexPoint (Over.mk (𝟙 S))) ℂ) 0)
    (projectiveCycleClass (Over.mk (𝟙 S)) 0
      (((exists_addEquiv_chowGroup_schemeStack ℂ S 0).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
        (chowProperPushforward ℂ 0 (schemeStackOver_dm_ft Z) (baseStackL_dm ℂ)
          (toBaseHomL Rep(Z)) hp z))) = 1
  rw [hz, hone]
  exact hsec

end HodgeAtoms
