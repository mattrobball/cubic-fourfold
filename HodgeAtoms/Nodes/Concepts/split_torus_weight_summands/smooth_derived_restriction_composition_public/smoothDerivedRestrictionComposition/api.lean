module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_derived_restriction_composition_public.smoothDerivedRestrictionComposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_derived_restriction_composition_public.smoothDerivedRestrictionComposition

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- On the image of a cochain complex `C` under `DerivedCategory.Q`, the smooth derived
restriction composition comparison equals the cochain pullback comparison followed by the
localized adjoint of the section-pair comparison. -/
theorem smoothDerivedRestrictionComposition_app_Q {P X Z : StackInGroupoids.{u}}
    (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]
    (C : CochainComplex
      (SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth)) ℤ) :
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
    (smoothDerivedRestrictionComposition p q hq hpq hX hP).app (DerivedCategory.Q.obj C) =
      Ld.map (F.mapDerivedCategoryFactors.hom.app C) ≫
        (Sheaf.ringedToposPullbackCochainComparison RX RP φ).app
          ((F.mapHomologicalComplex c).obj C) ≫
        (DerivedCategory.Q (C := DifferentialStackModules P)).map
          (((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ L)) c).hom ≫
            η.mapHomologicalComplex c).app C) ≫
        H.mapDerivedCategoryFactors.inv.app C := by
  dsimp only [smoothDerivedRestrictionComposition]
  simp only [id_eq]
  rw [Localization.liftNatTrans_app]
  simp only [Localization.Lifting.iso, Iso.trans_hom, Iso.symm_hom, Functor.associator_inv_app,
    Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    NatTrans.comp_app, Functor.whiskerLeft_app, Category.id_comp, Category.comp_id,
    Category.assoc]

end HodgeAtoms.Stack
