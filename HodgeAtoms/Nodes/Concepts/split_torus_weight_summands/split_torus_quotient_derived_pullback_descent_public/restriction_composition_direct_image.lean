module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.smooth_derived_restriction_two_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.restriction_composition_section_pair
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.etale_module_direct_image_comp_ext

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Restricting along the composite and comparing direct images agrees with
successive restriction followed by transport along the associator. -/
theorem smoothRestrictionComposition_directImage {W P X Z : StackInGroupoids.{u}}
    (g : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (f : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hfq : IsRepresentableWith (HoldsViaSome @Smooth) (f ≫ q))
    (hgfq : IsRepresentableWith (HoldsViaSome @Smooth) (g ≫ (f ≫ q)))
    (hgf_q : IsRepresentableWith (HoldsViaSome @Smooth) ((g ≫ f) ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hW : IsDeligneMumford W) :
    let Fq := (smoothAtlasModuleRestriction q hq hX).choose
    let Ffq := (smoothAtlasModuleRestriction (f ≫ q) hfq hP).choose
    let Fgfq := (smoothAtlasModuleRestriction (g ≫ (f ≫ q)) hgfq hW).choose
    let Fb := (smoothAtlasModuleRestriction ((g ≫ f) ≫ q) hgf_q hW).choose
    let φf := inducedEtaleRingedToposMorphism f hX hP
    let φg := inducedEtaleRingedToposMorphism g hP hW
    let φgf := inducedEtaleRingedToposMorphism (g.vcomp f) hX hW
    let Rf := Sheaf.moduleDirectImage φf
    let Rg := Sheaf.moduleDirectImage φg
    let Rgf := Sheaf.moduleDirectImage φgf
    let t : Sheaf.RingedToposMorphism.Iso φgf (φf.comp φg) := etaleRingedToposCompositionIso f g hX hP hW
    let α : Fgfq ≅ Fb := smoothRestrictionTwoIso hgf_q hgfq hW (Bicategory.associator g f q)
    let νf : Fq ⟶ Ffq ⋙ Rf := (smoothRestrictionComposition_exists f q hq hfq hX hP).choose
    let νg : Ffq ⟶ Fgfq ⋙ Rg := (smoothRestrictionComposition_exists g (f ≫ q) hfq hgfq hP hW).choose
    let νgf : Fq ⟶ Fb ⋙ Rgf := (smoothRestrictionComposition_exists (g ≫ f) q hq hgf_q hX hW).choose
    νgf ≫ Functor.whiskerLeft Fb ((Sheaf.moduleDirectImageTwoIso t).inv ≫
        (Sheaf.moduleDirectImageCompIso φf φg).inv) =
      νf ≫ Functor.whiskerRight νg Rf ≫ Functor.whiskerRight α.hom (Rg ⋙ Rf) := by
  refine NatTrans.ext (funext fun M => ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map]
  refine etaleModuleDirectImage_comp_ext g f hX hP hW
    ((smoothAtlasModuleRestriction (f ≫ q) hfq hP).choose.obj M)
    ((smoothAtlasModuleRestriction (g ≫ (f ≫ q)) hgfq hW).choose.obj M)
    ((smoothAtlasModuleRestriction ((g ≫ f) ≫ q) hgf_q hW).choose.obj M)
    ((smoothRestrictionComposition_exists g (f ≫ q) hfq hgfq hP hW).choose.app M)
    ((smoothRestrictionTwoIso hgf_q hgfq hW (Bicategory.associator g f q)).hom.app M)
    ((smoothAtlasModuleRestriction q hq hX).choose.obj M)
    ((smoothRestrictionComposition_exists (g ≫ f) q hq hgf_q hX hW).choose.app M)
    ((smoothRestrictionComposition_exists f q hq hfq hX hP).choose.app M) ?_
  exact smoothRestrictionComposition_sectionPair g f q hq hfq hgfq hgf_q hX hP hW M

end HodgeAtoms.Stack
