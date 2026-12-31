module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.evaluation_full
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate

public noncomputable section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

set_option backward.isDefEq.respectTransparency false

/-- The inclusion into the total action category remembers the underlying object exactly. -/
theorem actionFiberInclusion_obj_injective {C : Type u} [Category.{v} C]
    {G : Cᵒᵖ ⥤ GrpCat.{r}} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}}
    (A : CoherentGroupPresheafAction G F) (U : C) :
    Function.Injective (actionFiberInclusion A U).obj := by
  intro x y h
  have e : (Functor.const (F.obj ⟨op U⟩)).obj x = (Functor.const (F.obj ⟨op U⟩)).obj y := by
    apply actionFiberInclusion_cancel A U
    refine CategoryTheory.Functor.ext (fun _ => h) ?_
    intro a b f
    change (actionFiberInclusion A U).map (𝟙 x) =
      eqToHom h ≫ (actionFiberInclusion A U).map (𝟙 y) ≫ eqToHom h.symm
    rw [(actionFiberInclusion A U).map_id, (actionFiberInclusion A U).map_id,
      Category.id_comp, eqToHom_trans, eqToHom_refl]
  exact Functor.congr_obj e x

/-- Every arrow of the ambient fibre intertwines the fixing loops of two lifts
when the stage evaluation is a closed immersion. The endpoint equalities allow
the lifts to be presented independently of the chosen fibre evaluation. -/
theorem TorusFixedDiagram.fixedStageLoop_comm
    {S : Scheme.{u}} {T : Grp (Over S)} {X : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (D : TorusFixedDiagram X A) (s : TorusReparametrizations T)
    (h : Stack.IsClosedImmersion (D.stageToOriginalOver s).left)
    (U : Over S) (t : s.presheaf.obj (op U))
    (x y : HomotopyFixedFiber s.overTarget A U) :
    let I := actionFiberInclusion A U
    let L := HomotopyFixedFiber.inclusion s.overTarget A U
    let q := fixedLabelIdentity s.presheaf U
    let l := fixedLabelLoop s.presheaf U t
    ∀ {a b : X.val.obj ⟨op U⟩} (ha : I.obj a = (L.obj x).obj q)
      (hb : I.obj b = (L.obj y).obj q) (f : a ⟶ b),
      let m := eqToHom ha.symm ≫ I.map f ≫ eqToHom hb
      (L.obj x).map l ≫ m = m ≫ (L.obj y).map l := by
  intro I L q l a b ha hb f
  let E := HomotopyFixedFiber.evaluateToFiber s.overTarget A U
  have he : E ⋙ I = L ⋙ (CategoryTheory.evaluation _ _).obj q :=
    (HomotopyFixedFiber.evaluateToFiber_spec s.overTarget A U).trans
      (HomotopyFixedFiber.evaluate_eq_inclusion_comp s.overTarget A U)
  have ea : a = E.obj x :=
    actionFiberInclusion_obj_injective A U (ha.trans (Functor.congr_obj he x).symm)
  have eb : b = E.obj y :=
    actionFiberInclusion_obj_injective A U (hb.trans (Functor.congr_obj he y).symm)
  subst a b
  have hf : E.Full := D.evaluateToFiber_full s h U
  obtain ⟨g, rfl⟩ := E.map_surjective f
  have hg : I.map (E.map g) =
      eqToHom ha ≫ (L.map g).app q ≫ eqToHom hb.symm := Functor.congr_hom he g
  have hm : eqToHom ha.symm ≫ I.map (E.map g) ≫ eqToHom hb = (L.map g).app q := by
    rw [hg]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  dsimp only
  rw [hm]
  exact (L.map g).naturality l

end HodgeAtoms
