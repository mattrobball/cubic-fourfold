module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.pointed_torsor_translation.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.trivial_action_eval_iso.api

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open CategoryTheory.Limits AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The pointed translation is represented at the section by a loop with the given label. -/
theorem trivialAction_label_of_translation
    {S : Scheme.{u}} (G : Grp (Over S)) (F : FppfSliceStack S)
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X)
    (V : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F.val) (qMod G q)) :
    let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
    let o : SchemeActionLabels G (qMod G q) := ⟨b, ⟨⟨s⟩⟩⟩
    let τ := pointedTorsorTranslation G q s hs g
    let p := (schemeActionLabelsMap G (torsorModHom G q τ)).obj o
    let L := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F.val
    ∃ a : o ⟶ p, a.base = (⟨𝟙 (op U), g⟩ : b ⟶ b) ∧
      L.map (V.val.map a) = L.map ((trivialActionSectionTranslateMap G F.property.1 q s hs g V).val.app o) := by
  letI := q.act
  let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
  let o : SchemeActionLabels G (qMod G q) := ⟨b, ⟨⟨s⟩⟩⟩
  let τ := pointedTorsorTranslation G q s hs g
  let p := (schemeActionLabelsMap G (torsorModHom G q τ)).obj o
  let a : o ⟶ p := ⟨⟨𝟙 (op U), g⟩, Discrete.eqToHom (by
    change g • (𝟙 U ≫ s) = s ≫ τ.u
    rw [Category.id_comp, pointedTorsorTranslation_section G q s hs g, sectionTranslate_eq]
    rfl)⟩
  refine ⟨a, rfl, ?_⟩
  let ho : IsInitial o := torsorSectionIsInitialLabelledPoint G (qMod G q) q.π s hs
  rw [ho.hom_ext a (ho.to p)]
  exact (trivialActionSectionTranslateMap_forget G F.property.1 q s hs g V).symm

end HodgeAtoms.Stack
