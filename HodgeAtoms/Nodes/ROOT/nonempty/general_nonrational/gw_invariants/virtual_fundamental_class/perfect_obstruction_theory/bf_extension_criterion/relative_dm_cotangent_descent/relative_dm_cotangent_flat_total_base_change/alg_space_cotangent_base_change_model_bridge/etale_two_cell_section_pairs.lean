module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

/-!
# The étale two-cell comparison on section pairs

The inverse-image comparison of `etaleRingedToposTwoCellIso` attached to an invertible 2-cell
`γ : f ≅ g` sends the image of a section pair `(φ, ε)` of `f` in `f⁻¹(h_V^#)` to the image of
the section pair `(φ, ε ≫ W.v ◁ γ)` of `g` in `g⁻¹(h_V^#)`.
-/

public section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The two-cell inverse-image comparison on images of section pairs: whisker the 2-cell. -/
theorem etaleRingedToposTwoCellIso_alpha_sectionPairs
    {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : f ≅ g)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (sp : (sectionPairPresheaf f V hX hY).obj (op W)) :
    (sectionPairsToEtaleInverseImage hX hY f V ≫
        (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha.hom.app
          ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj V))).hom.app (op W) sp =
      (sectionPairsToEtaleInverseImage hX hY g V).hom.app (op W)
        ⟨sp.1, sp.2 ≪≫ Bicategory.whiskerLeftIso W.v γ⟩ := by
  obtain ⟨β, hβ, hθ⟩ := etaleRingedToposTwoCellIso_toGeometricIso hX hY γ
  let P := sectionPairFunctor f hX hY
  let Q := sectionPairFunctor g hX hY
  let LP := uliftYoneda.{u + 1}.leftKanExtension P
  let LQ := uliftYoneda.{u + 1}.leftKanExtension Q
  let δ := uliftYoneda.{u + 1}.lan.map β.hom
  let A := (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
    (yoneda.obj V)
  let y : uliftYoneda.{u + 1}.obj V ⟶ A.obj :=
    (uliftYonedaIsoYoneda.{u + 1, u + 1}).hom.app V ≫
      (sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).unit.app
        (yoneda.obj V)
  let uP := (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V
  let uQ := (uliftYoneda.{u + 1}.leftKanExtensionUnit Q).app V
  have halpha : (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha.hom.app A =
      δ.app A.obj := by
    rw [hθ, (RingedToposMorphism.geometricIsoFromInverseImage_projections _).1]
    rfl
  have hd : uP ≫ δ.app (uliftYoneda.{u + 1}.obj V) = β.hom.app V ≫ uQ := by
    first
    | exact Functor.descOfIsLeftKanExtension_fac_app _ _ _ _ V
    | simp [uP, δ, uQ, P, Q, Functor.lan]
  have nd : LP.map y ≫ δ.app A.obj = δ.app (uliftYoneda.{u + 1}.obj V) ≫ LQ.map y :=
    δ.naturality y
  have hmor : sectionPairsToEtaleInverseImage hX hY f V ≫
      (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha.hom.app A =
      β.hom.app V ≫ sectionPairsToEtaleInverseImage hX hY g V := by
    rw [halpha, sectionPairsToEtaleInverseImage_eq, sectionPairsToEtaleInverseImage_eq]
    dsimp only
    rw [← LP.map_comp, ← LQ.map_comp]
    change (uP ≫ LP.map y) ≫ δ.app A.obj = β.hom.app V ≫ uQ ≫ LQ.map y
    rw [Category.assoc, nd, ← Category.assoc, hd, Category.assoc]
  have h := congrArg (fun m => m.hom.app (op W) sp) hmor
  refine h.trans ?_
  change (sectionPairsToEtaleInverseImage hX hY g V).hom.app (op W)
      (((β.hom.app V).hom.app (op W)) sp) = _
  rw [hβ V W sp]

end HodgeAtoms.Stack
