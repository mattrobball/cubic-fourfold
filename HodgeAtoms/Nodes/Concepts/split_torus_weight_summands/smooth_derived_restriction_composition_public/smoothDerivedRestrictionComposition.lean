module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothAtlasDerivedRestriction

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {P X Z : StackInGroupoids.{u}}
  (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
  (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
  (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
  (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]

/-- Localize the adjoint of the section-pair comparison to get the comparison
from iterated derived restriction and pullback to derived restriction along
the composite. -/
@[blueprint "smooth_derived_restriction_composition"]
def smoothDerivedRestrictionComposition :
    smoothAtlasDerivedRestriction q hq hX ⋙ dmStackDerivedPullback p hX hP ⟶
      smoothAtlasDerivedRestriction (p ≫ q) hpq hP := by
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
  let Ld := dmStackDerivedPullback p hX hP
  letI : L.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP φ).choose
  let adj : L ⊣ R := Sheaf.modulePullbackDirectImageAdjunction RX RP φ
  let ν : F ⟶ H ⋙ R := (smoothRestrictionComposition_exists p q hq hpq hX hP).choose
  let η : F ⋙ L ⟶ H := (adj.whiskerRight M).homEquiv F H |>.symm ν
  let c := ComplexShape.up ℤ
  let QZ := DerivedCategory.Q (C := M)
  let QX := DerivedCategory.Q (C := DifferentialStackModules X)
  let QP := DerivedCategory.Q (C := DifferentialStackModules P)
  let W := HomologicalComplex.quasiIso M c
  let cF := F.mapHomologicalComplex c
  let cH := H.mapHomologicalComplex c
  let cL := L.mapHomologicalComplex c
  let Fd := F.mapDerivedCategory
  let Hd := H.mapDerivedCategory
  letI : Localization.Lifting QZ W (cF ⋙ QX ⋙ Ld) (Fd ⋙ Ld) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors Ld ≪≫ (Functor.associator _ _ _)⟩
  letI : Localization.Lifting QZ W (cH ⋙ QP) Hd :=
    ⟨H.mapDerivedCategoryFactors⟩
  let d : QX ⋙ Ld ⟶ cL ⋙ QP :=
    Sheaf.ringedToposPullbackCochainComparison RX RP φ
  let α : cF ⋙ QX ⋙ Ld ⟶ cH ⋙ QP :=
    Functor.whiskerLeft cF d ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ L)) c).hom ≫
          η.mapHomologicalComplex c) QP
  change Fd ⋙ Ld ⟶ Hd
  exact Localization.liftNatTrans QZ W _ _ _ _ α


end HodgeAtoms.Stack
