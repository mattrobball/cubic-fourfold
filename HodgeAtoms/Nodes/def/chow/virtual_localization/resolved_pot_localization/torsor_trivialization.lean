module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.character_line_trivial_action
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.split_torus_comm
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.pointed_torsor_translation.api
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor

/-! # Translations of a torsor with a section and of the trivial torsor -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For a commutative group, a torsor with a section is isomorphic over its base to the trivial
torsor, and this isomorphism carries the translation by each point of the group to the right
translation by the same point. -/
theorem exists_trivialization_translation {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (hG : ∀ (U : Over S) (g h : (yonedaGrp.obj G).obj (op U)), g * h = h * g)
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) :
    ∃ e : (⟨U, q⟩ : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) ≅
        (trivialTorsorFunctor G).obj U,
      (∃ h, e.hom.base = eqToHom h) ∧ ∀ g : U ⟶ G.X,
        verticalBaseAt G q (pointedTorsorTranslation G q s hs g) =
          e.hom ≫ trivialTorsorRightTranslation G g ≫ e.inv := by
  obtain ⟨i, hb, hi⟩ := trivialTorsorFunctor_iso_of_section G q s hs
  let X : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck := ⟨U, q⟩
  let Y := (trivialTorsorFunctor G).obj U
  let F := torsorTotalSpace G
  replace hi : i.hom.base = eqToHom hb := hi
  have hY : Y.base = U := Functor.congr_obj (trivialTorsorFunctor_forget G) U
  have hinv : i.inv.base = eqToHom hb.symm := by
    have h : i.inv.base ≫ i.hom.base = 𝟙 U :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base i.inv_hom_id
    rw [hi] at h
    rw [← cancel_mono (eqToHom hb), h, eqToHom_trans, eqToHom_refl]
  let c := (trivialTorsorPointedFamily G).sec U
  have hc : c ≫ Y.fiber.π = 𝟙 _ := (trivialTorsorPointedFamily G).sec_π U
  let s' : U ⟶ q.E := eqToHom hY.symm ≫ c ≫ (F.map i.hom).hom
  have hs' : s' ≫ q.π = 𝟙 U := by
    have h : (F.map i.hom).hom ≫ q.π = Y.fiber.π ≫ i.hom.base := torsorTotalSpace_map_π i.hom
    simp only [s', Category.assoc]
    rw [h, ← Category.assoc c, hc, Category.id_comp, hi, eqToHom_trans, eqToHom_refl]
  refine ⟨i.symm, ⟨hb.symm, hinv⟩, fun g => ?_⟩
  let R := trivialTorsorRightTranslation G g
  let f : X ⟶ X := i.inv ≫ R ≫ i.hom
  have hf : f.base = 𝟙 U := by
    change i.inv.base ≫ R.base ≫ i.hom.base = 𝟙 U
    rw [show R.base = 𝟙 _ from trivialTorsorRightTranslation_base G g, Category.id_comp]
    exact congrArg Pseudofunctor.CoGrothendieck.Hom.base i.inv_hom_id
  obtain ⟨β, hβ⟩ := exists_verticalBaseAt_of_base_eq_id G q f hf
  refine Eq.trans ?_ hβ.symm
  refine congrArg (verticalBaseAt G q) ?_
  rw [pointedTorsorTranslation_indep_section G hG q s s' hs hs' g]
  refine pointedTorsorHom_ext_of_section G s' hs' ?_
  rw [pointedTorsorTranslation_section, sectionTranslate_eq]
  have hu : β.u = (F.map f).hom := by
    rw [hβ]
    exact (congrArg Mod.Hom.hom (torsorTotalSpace_verticalBaseAt G q β)).symm
  have hF : (F.map f).hom = (F.map i.inv).hom ≫ (F.map R).hom ≫ (F.map i.hom).hom := by
    simp only [f, Functor.map_comp, Mod.comp_hom']
  have hcancel : (F.map i.hom).hom ≫ (F.map i.inv).hom = 𝟙 _ := by
    rw [← Mod.comp_hom', ← F.map_comp, i.hom_inv_id, F.map_id, Mod.id_hom']
  let _ : ModObj G.X Y.fiber.E := Y.fiber.act
  let _ : ModObj G.X q.E := q.act
  have hR : c ≫ (F.map R).hom = lift (eqToHom hY ≫ g) c ≫ γ[G.X, Y.fiber.E] :=
    trivialTorsorRightTranslation_sec G g
  have hm : γ[G.X, Y.fiber.E] ≫ (F.map i.hom).hom =
      (G.X ◁ (F.map i.hom).hom) ≫ γ[G.X, q.E] := (F.map i.hom).isModHom.smul_hom
  have key : s' ≫ (F.map f).hom = lift g s' ≫ γ[G.X, q.E] := by
    calc s' ≫ (F.map f).hom
        = eqToHom hY.symm ≫ c ≫ ((F.map i.hom).hom ≫ (F.map i.inv).hom) ≫
            (F.map R).hom ≫ (F.map i.hom).hom := by
          rw [hF]
          simp only [s', Category.assoc]
      _ = eqToHom hY.symm ≫ (c ≫ (F.map R).hom) ≫ (F.map i.hom).hom := by
          rw [hcancel, Category.id_comp, Category.assoc]
      _ = eqToHom hY.symm ≫ lift (eqToHom hY ≫ g) c ≫
            (G.X ◁ (F.map i.hom).hom) ≫ γ[G.X, q.E] := by
          rw [hR, Category.assoc, hm]
      _ = lift g s' ≫ γ[G.X, q.E] := by
          rw [← Category.assoc, ← Category.assoc]
          refine congrArg (· ≫ γ[G.X, q.E]) ?_
          rw [Category.assoc, lift_whiskerLeft, comp_lift, ← Category.assoc, eqToHom_trans,
            eqToHom_refl, Category.id_comp]
  rw [hu]
  exact key.symm

end HodgeAtoms.Stack
