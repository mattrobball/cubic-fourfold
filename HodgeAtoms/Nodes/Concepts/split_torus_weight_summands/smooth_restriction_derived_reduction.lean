module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_derived_restriction_composition_public.smoothDerivedRestrictionComposition
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_derived_restriction_composition_public.smoothDerivedRestrictionComposition.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_cochain_factorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_diagram_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_exact_cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u



variable {P X Z : StackInGroupoids.{u}}
  (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
  (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
  (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
  (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]


attribute [local irreducible] Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction
  Sheaf.moduleDirectImage inducedEtaleRingedToposMorphism
/-- Reduce derived comparison to the underived comparison on quasi-coherent modules. -/
theorem smoothDerivedRestrictionComposition_of_modules
    (hη : ∀ (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (hM : M.IsQuasicoherent),
    IsIso ((((Sheaf.modulePullbackDirectImageAdjunction
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing P.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p hX hP)).whiskerRight
        (SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))).homEquiv
        (smoothAtlasModuleRestriction q hq hX).choose
        (smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose |>.symm
      (smoothRestrictionComposition_exists p q hq hpq hX hP).choose).app M))
    (_hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (E : (chartQcDerivedSubcategory Z.toSchPseudofunctor @Smooth).FullSubcategory) :
    IsIso ((smoothDerivedRestrictionComposition p q hq hpq hX hP).app E.obj) := by
  let M := SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth)
  letI := HasDerivedCategory.standard M
  let f := smoothAtlasModuleRestriction q hq hX
  let g := smoothAtlasModuleRestriction (p ≫ q) hpq hP
  let F := f.choose
  let H := g.choose
  letI : F.Additive := f.choose_spec.1
  letI : Limits.PreservesFiniteLimits F := f.choose_spec.2.1
  letI : Limits.PreservesFiniteColimits F := f.choose_spec.2.2.1
  letI : H.Additive := g.choose_spec.1
  letI : Limits.PreservesFiniteLimits H := g.choose_spec.2.1
  letI : Limits.PreservesFiniteColimits H := g.choose_spec.2.2.1
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism p hX hP
  let R := Sheaf.moduleDirectImage φ
  let L := Sheaf.modulePullback RX RP φ
  letI : L.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP φ).choose
  have hp_flat := isRepresentableWith_flat_of_smooth _hp
  have hL := representableFlat_modulePullback_exact p hX hP hp_flat
  letI : Limits.PreservesFiniteLimits L := hL.1
  letI : Limits.PreservesFiniteColimits L := hL.2
  let adj : L ⊣ R := Sheaf.modulePullbackDirectImageAdjunction RX RP φ
  let ν : F ⟶ H ⋙ R := (smoothRestrictionComposition_exists p q hq hpq hX hP).choose
  let η : F ⋙ L ⟶ H := (adj.whiskerRight M).homEquiv F H |>.symm ν
  have hd : IsIso (Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hX hP)) := exactPullbackCochainComparison_isIso RX RP φ
  let Ld := dmStackDerivedPullback p hX hP
  let d : DerivedCategory.Q ⋙ Ld ⟶ L.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q := Sheaf.ringedToposPullbackCochainComparison RX RP φ
  letI : IsIso d := hd
  have hhom (n : ℤ) : IsIso (η.app ((DerivedCategory.homologyFunctor M n).obj E.obj)) := by
    have hqc : ((DerivedCategory.homologyFunctor M n).obj E.obj).IsQuasicoherent := E.property n
    exact hη _ hqc
  let lift : F.mapDerivedCategory ⋙ Ld ⟶ H.mapDerivedCategory :=
    smoothDerivedRestrictionComposition p q hq hpq hX hP
  have hcomp := isIso_of_cochain_factorization F H L Ld d η lift
  have hform := smoothDerivedRestrictionComposition_app_Q p q hq hpq hX hP
  have result := hcomp hform E.obj hhom
  exact result

end HodgeAtoms.Stack
