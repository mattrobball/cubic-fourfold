module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square.api

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1})

/-- A functor from the total category of a slice stack to torsors respecting the base defines a classifying map over the base scheme, with a natural comparison over identities after slice extension. -/
theorem frameSliceClassifier
    (G : Grp (Over S)) [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hs : F.IsStack (Scheme.fppfTopology.over S))
    (L : F.CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (h : ∀ x, (L.obj x).base = x.base)
    (hm : ∀ {x y : F.CoGrothendieck} (f : x ⟶ y),
      (L.map f).base ≫ eqToHom (h y) = eqToHom (h x) ≫ f.base) :
    let M := StackOver.ofSlice F hG hs
    let B := quotientStackOver G.X (Over.mk (𝟙 S))
    ∃ (g : StackOver.Hom M B)
      (e : Pseudofunctor.CoGrothendieck.map g.left ⋙
        sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S))) ≅
        sliceExtensionTotalComparison F ⋙ L),
      (∀ x, ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map (e.hom.app x) = eqToHom h) := by
  intro M B
  have eqToHom_self : ∀ {W : Scheme.{u}} (h : W = W), eqToHom h = 𝟙 W := by
    intro W h
    rw [show h = rfl from Subsingleton.elim _ _, eqToHom_refl]
  have hl : L ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.forget F :=
    CategoryTheory.Functor.ext h (fun x y f => by
      change (L.map f).base = eqToHom (h x) ≫ f.base ≫ eqToHom (h y).symm
      rw [← Category.assoc, ← hm, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  have hL : L ⋙ totalProj (quotientSlice G.X (Over.mk (𝟙 S))) = totalProj F := by
    show L ⋙ (Pseudofunctor.CoGrothendieck.forget _ ⋙ Over.forget S) = totalProj F
    rw [← Functor.assoc, hl]
  have hg : (sliceExtensionTotalComparison F ⋙ L) ⋙
        totalProj (quotientSlice G.X (Over.mk (𝟙 S))) =
      Pseudofunctor.CoGrothendieck.forget (sliceExtension F) := by
    rw [Functor.assoc, hL, totalComparison_forget]
  have hGq : ∀ U : (Over S)ᵒᵖ,
      IsGroupoid ((quotientSlice G.X (Over.mk (𝟙 S))).obj ⟨U⟩) :=
    fun U => by
      change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop)
      infer_instance
  have hsBG : (quotientSlice G.X (Over.mk (𝟙 S))).IsStack
      (Scheme.fppfTopology.over S) :=
    quotientSlice_isStack G.X (Over.mk (𝟙 S))
  have : (sliceExtensionTotalComparison
      (quotientSlice G.X (Over.mk (𝟙 S)))).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence _
  obtain ⟨α, e, he⟩ := exists_strongTrans_of_model
    (F := sliceExtension F) (H := sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))))
    (fun U => sliceExtension_isGroupoid hGq U.unop)
    (totalProj (quotientSlice G.X (Over.mk (𝟙 S))))
    (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S))))
    (totalComparison_forget _)
    (sliceExtensionTotalComparison F ⋙ L) hg
  obtain ⟨eM, heM⟩ := exists_toBase_marking F hG hs
  obtain ⟨eB, heB⟩ := exists_toBase_marking _ hGq hsBG
  refine ⟨StackOver.Hom.mk' α ?_, e, he⟩
  intro T x
  obtain ⟨hM, hhM⟩ := heM ⟨T, x⟩
  obtain ⟨hB, hhB⟩ :=
    heB ((Pseudofunctor.CoGrothendieck.map α).obj ⟨T, x⟩)
  obtain ⟨hE, hhE⟩ := he ⟨T, x⟩
  have hhE' : (Over.forget S).map
      ((Pseudofunctor.CoGrothendieck.forget _).map (e.hom.app ⟨T, x⟩)) =
      eqToHom hE := hhE
  have hhMinv : (Over.forget S).map (eM.inv.app ⟨T, x⟩) = eqToHom hM.symm := by
    have h5 := congrArg (Over.forget S).map (eM.app ⟨T, x⟩).inv_hom_id
    simp only [Functor.map_comp, Iso.app_hom, Iso.app_inv, hhM] at h5
    rw [← cancel_mono (eqToHom hM), h5, eqToHom_trans,
      show hM.symm.trans hM = rfl from Subsingleton.elim _ _, eqToHom_refl]
    exact CategoryTheory.Functor.map_id (Over.forget S) _
  have hBM : (schemeStackTotalFunctor S).obj
      ((Pseudofunctor.CoGrothendieck.map
        (StackOver.ofSlice (quotientSlice G.X (Over.mk (𝟙 S))) hGq hsBG).toBase).obj
        ((Pseudofunctor.CoGrothendieck.map α).obj ⟨T, x⟩)) =
      Over.mk (B.str ((α.app (.mk (op T))).toFunctor.obj x)) :=
    schemeStackTotalFunctor_obj S _
  have hMM : (schemeStackTotalFunctor S).obj
      ((Pseudofunctor.CoGrothendieck.map (StackOver.ofSlice F hG hs).toBase).obj ⟨T, x⟩) =
      Over.mk (M.str x) :=
    schemeStackTotalFunctor_obj S _
  let f : Over.mk (B.str ((α.app (.mk (op T))).toFunctor.obj x)) ⟶
      Over.mk (M.str x) :=
    eqToHom hBM.symm ≫
      eB.hom.app ((Pseudofunctor.CoGrothendieck.map α).obj ⟨T, x⟩) ≫
      (Pseudofunctor.CoGrothendieck.forget _).map (e.hom.app ⟨T, x⟩) ≫
      eqToHom (Functor.congr_obj hl ((sliceExtensionTotalComparison F).obj ⟨T, x⟩)) ≫
      eM.inv.app ⟨T, x⟩ ≫
      eqToHom hMM
  have hw := Over.w f
  have hleft : f.left = 𝟙 T := by
    show (Over.forget S).map
        (eqToHom hBM.symm ≫
          eB.hom.app ((Pseudofunctor.CoGrothendieck.map α).obj ⟨T, x⟩) ≫
          (Pseudofunctor.CoGrothendieck.forget _).map (e.hom.app ⟨T, x⟩) ≫
          eqToHom (Functor.congr_obj hl ((sliceExtensionTotalComparison F).obj ⟨T, x⟩)) ≫
          eM.inv.app ⟨T, x⟩ ≫
          eqToHom hMM) = 𝟙 T
    simp only [Functor.map_comp, hhB, hhE', hhMinv, eqToHom_map, eqToHom_trans]
    exact eqToHom_self _
  have hw2 : f.left ≫ M.str x =
      B.str ((α.app (.mk (op T))).toFunctor.obj x) := hw
  have hw3 : M.str x = B.str ((α.app (.mk (op T))).toFunctor.obj x) := by
    rw [← hw2, hleft]
    exact (Category.id_comp _).symm
  exact hw3.symm

end HodgeAtoms
