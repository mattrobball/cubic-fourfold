module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.canonicalSection_zero_iff
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_family_ideal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.linearization_laws.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import TauCeti.AlgebraicGeometry.LineBundle.Dual
public noncomputable section
open CategoryTheory.MonoidalCategory
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- Pullback of the dual Cartier line agrees with realization of the dual of a scheme line whenever their underlying ideal lines are identified. -/
theorem qrrCover_divisorDual {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (D : StackEffectiveCartierDivisor X hX) {C : Scheme.{0}}
    (L : StackInGroupoids.Hom (schemeStack C) X) (M : InvertibleSheaf C)
    (e : (normalChartEtaleModule C).obj M.obj ≅
      (dmModulePullback L hX (schemeStack_isDeligneMumford C)).obj D.ideal) :
    Nonempty ((dmModulePullback L hX (schemeStack_isDeligneMumford C)).obj
        (StackEffectiveCartierDivisor.lineBundle hX D) ≅
      (normalChartEtaleModule C).obj (InvertibleSheaf.dual M).obj) := by
  let hC := schemeStack_isDeligneMumford C
  let G := dmModulePullback L hX hC
  let F := normalChartEtaleModule C
  let : G.Monoidal := dmModulePullback_monoidal L hX hC
  let := (nativeZariskiModuleLift_monoidal_exists C).choose
  let := Sheaf.modulePullbackMonoidal _ _ (SchemeEtaleZariski.etaleZariskiRingedToposMorphism C)
  let : F.Monoidal := inferInstanceAs (normalChartEtaleModule C).Monoidal
  have := etaleSite_hasPullbacks X.toSchPseudofunctor
  have := etaleSite_hasPullbacks (schemeStack C).toSchPseudofunctor
  have := D.isInvertible_ideal
  let L₀ := StackEffectiveCartierDivisor.lineBundle hX D
  have : IsIso ((ihom.ev D.ideal).app (SheafOfModules.unit _)) :=
    SheafOfModules.isIso_evaluation_dual_of_isInvertible
      (R := structureSheafCommRing X.toSchPseudofunctor) D.ideal
  let evD : D.ideal ⊗ L₀ ≅ 𝟙_ _ :=
    asIso ((ihom.ev D.ideal).app (SheafOfModules.unit _))
  let evM : M.obj ⊗ M.dual.obj ≅ 𝟙_ C.Modules :=
    whiskerLeftIso M.obj (eqToIso M.dual_obj) ≪≫ M.evaluationDualIsoSheaf
  let v : G.obj L₀ ⊗ F.obj M.obj ≅ 𝟙_ _ :=
    whiskerLeftIso _ e ≪≫ β_ _ _ ≪≫ Functor.Monoidal.μIso G _ _ ≪≫
      G.mapIso evD ≪≫ (Functor.Monoidal.εIso G).symm
  let u : F.obj M.obj ⊗ F.obj M.dual.obj ≅ 𝟙_ _ :=
    Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso evM ≪≫ (Functor.Monoidal.εIso F).symm
  exact ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ u.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso v _ ≪≫ λ_ _⟩

end HodgeAtoms
