module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.trivial_action_eval_iso
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.trivial_action_eval_iso

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the label recovers the original arrow out of the pointed section. -/
theorem trivialActionSectionTranslateMap_forget
    {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X)
    (V : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
      (letI := q.act; (⟨q.E⟩ : Mod (Over S) G.X))) :
    letI := q.act
    let Q : Mod (Over S) G.X := ⟨q.E⟩
    let τ := pointedTorsorTranslation G q s hs g
    let a : Q ⟶ Q := { hom := τ.u, isModHom := τ.equivariant }
    let o : SchemeActionLabels G Q :=
      ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U), ⟨⟨s⟩⟩⟩
    let L := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F
    L.map ((trivialActionSectionTranslateMap G hFG q s hs g V).val.app o) =
      L.map (V.val.map ((torsorSectionIsInitialLabelledPoint G Q q.π s hs).to
        ((schemeActionLabelsMap G a).obj o))) := by
  let := q.act
  let Q : Mod (Over S) G.X := ⟨q.E⟩
  let τ := pointedTorsorTranslation G q s hs g
  let a : Q ⟶ Q := { hom := τ.u, isModHom := τ.equivariant }
  let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
  let o : SchemeActionLabels G Q := ⟨b, ⟨⟨s⟩⟩⟩
  let p : SchemeActionLabels G Q := ⟨b, ⟨⟨sectionTranslate G q g s⟩⟩⟩
  let ho : IsInitial o := torsorSectionIsInitialLabelledPoint G Q q.π s hs
  let f := ho.to p
  let L := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F
  have ep : (schemeActionLabelsMap G a).obj o = p := by
    change (⟨b, ⟨⟨s ≫ a.hom⟩⟩⟩ : SchemeActionLabels G Q) = p
    rw [show s ≫ a.hom = sectionTranslate G q g s from pointedTorsorTranslation_section G q s hs g]
  have h1 : (V.val.obj o).base = b := Functor.congr_obj V.property o
  have h2 : (V.val.obj p).base = b := Functor.congr_obj V.property p
  have hf : f.base.base = 𝟙 (op U) := by
    apply Quiver.Hom.unop_inj
    have hw := Over.w ((actionLabelInvariantProjection G Q q.π q.isTorsor.actOver).map f).unop
    change f.base.base.unop ≫ s ≫ q.π = sectionTranslate G q g s ≫ q.π at hw
    rw [hs, Category.comp_id, sectionTranslate_over G q g s hs] at hw
    exact hw
  have hb : (V.val.map f).base = eqToHom h1 ≫ f.base ≫ eqToHom h2.symm :=
    Functor.congr_hom V.property f
  have hc : L.map (V.val.map f) =
      L.map (trivialActionSectionTranslateComponent G hFG q s hs g V) := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ ?_ ?_
    · change (V.val.map f).base.base = (eqToHom (h1.trans h2.symm)).base
      rw [hb]
      simp [hf]
      exact (congrArg (eqToHom (congrArg (fun a => a.base) h1) ≫ ·)
        (Category.id_comp (eqToHom (congrArg (fun a => a.base) h2.symm)))).trans
        (eqToHom_trans _ _)
    · rfl
  have he := trivialActionSectionTranslateMap_component G hFG q s hs g V
  change (trivialActionSectionTranslateMap G hFG q s hs g V).val.app o =
    trivialActionSectionTranslateComponent G hFG q s hs g V ≫ eqToHom (congrArg V.val.obj ep.symm) at he
  change L.map ((trivialActionSectionTranslateMap G hFG q s hs g V).val.app o) =
    L.map (V.val.map (ho.to ((schemeActionLabelsMap G a).obj o)))
  rw [he, L.map_comp, ← hc, ← eqToHom_map V.val ep.symm, ← L.map_comp, ← V.val.map_comp]
  exact congrArg (fun z => L.map (V.val.map z)) (ho.hom_ext _ _)

end HodgeAtoms.Stack
