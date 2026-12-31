module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_stage_map
import all HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_stage_map
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v r w z

section
variable {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{r}}
    {F F' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (ρ : H ⟶ G) (A : CoherentGroupPresheafAction G F)
    (B : CoherentGroupPresheafAction G F') (α : A.action ⟶ B.action)
    (p : F ⟶ F') (hp : HEq (G.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α) p)
    (U : C)

include hp in
/-- Including into the total category commutes with a morphism of actions. -/
theorem actionFiberInclusion_comp_map :
    actionFiberInclusion A U ⋙ Pseudofunctor.Grothendieck.map α =
      (p.app ⟨op U⟩).toFunctor ⋙ actionFiberInclusion B U := by
  obtain ⟨a, ha⟩ := A
  obtain ⟨b, hb⟩ := B
  subst F F'
  cases eq_of_heq hp
  let q := G.singleObjSection.toFunctor.obj (op U)
  let t := (α.app ⟨q⟩).toFunctor
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
  let n := (α.naturality (𝟙 q).toLoc).inv.toNatTrans.app x
  have h := Pseudofunctor.Grothendieck.Hom.congr
    ((Pseudofunctor.Grothendieck.map α).map_id (⟨q, x⟩ : a.Grothendieck))
  change n ≫ t.map ((a.mapId ⟨q⟩).hom.toNatTrans.app x) =
    eqToHom _ ≫ (b.mapId ⟨q⟩).hom.toNatTrans.app (t.obj x) at h
  change eqToHom _ ≫ n ≫ t.map ((a.mapId ⟨q⟩).hom.toNatTrans.app x ≫ f) =
    (b.mapId ⟨q⟩).hom.toNatTrans.app (t.obj x) ≫ t.map f
  erw [eqToHom_refl, Category.id_comp] at h
  erw [eqToHom_refl, Category.id_comp, t.map_comp, ← Category.assoc]
  exact congrArg (· ≫ t.map f) h

/-- Total evaluation of the induced map is postcomposition by the total functor. -/
theorem HomotopyFixedFiber.map_evaluate :
    HomotopyFixedFiber.map ρ A B α U ⋙ HomotopyFixedFiber.evaluate ρ B U =
      HomotopyFixedFiber.evaluate ρ A U ⋙ Pseudofunctor.Grothendieck.map α := by
  rw [HomotopyFixedFiber.evaluate_eq_inclusion_comp,
    HomotopyFixedFiber.evaluate_eq_inclusion_comp]
  exact congrArg (· ⋙ (CategoryTheory.evaluation _ B.action.Grothendieck).obj
    (fixedLabelIdentity H U)) (HomotopyFixedFiber.map_inclusion ρ A B α U)

include hp in
/-- Forgetting a fixed structure commutes strictly with the underlying action map. -/
theorem HomotopyFixedFiber.map_evaluateToFiber :
    HomotopyFixedFiber.map ρ A B α U ⋙ HomotopyFixedFiber.evaluateToFiber ρ B U =
      HomotopyFixedFiber.evaluateToFiber ρ A U ⋙ (p.app ⟨op U⟩).toFunctor := by
  apply actionFiberInclusion_cancel B U
  rw [Functor.assoc, HomotopyFixedFiber.evaluateToFiber_spec,
    HomotopyFixedFiber.map_evaluate, Functor.assoc,
    ← actionFiberInclusion_comp_map A B α p hp U]
  exact congrArg (· ⋙ Pseudofunctor.Grothendieck.map α)
    (HomotopyFixedFiber.evaluateToFiber_spec ρ A U).symm

end

/-- At each test object the induced stage morphism commutes with the forgetful legs. -/
theorem torusFixedDiagramStageMap_forget_app
    {S : Scheme.{u}} {T : Grp (Over S)} {X Y : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val}
    (D : TorusFixedDiagram X A) (E : TorusFixedDiagram Y B)
    (α : A.action ⟶ B.action) (p : X.val ⟶ Y.val)
    (hp : HEq ((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α) p)
    (i : TorusReparametrizations T) (U : Over S) :
    ((torusFixedDiagramStageMap D E α i).hom.app ⟨op U⟩).toFunctor ⋙
        ((E.forget.leg i).hom.app ⟨op U⟩).toFunctor =
      ((D.forget.leg i).hom.app ⟨op U⟩).toFunctor ⋙ (p.app ⟨op U⟩).toFunctor := by
  let : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  let : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
  let : (HomotopyFixedFiber.evaluate i.overTarget B U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ B Y.property.1 U
  let : LocallySmall.{u} (HomotopyFixedFiber i.overTarget B U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ B U)
  let I := (ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse
  let J := ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget B U)
  let m := HomotopyFixedFiber.map i.overTarget A B α U
  have cancel : J.functor ⋙ J.inverse = 𝟭 _ := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro x y f
    simp only [Functor.comp_map, J, ShrinkHoms.equivalence, ShrinkHoms.functor,
      ShrinkHoms.inverse, Functor.id_map]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Equiv.symm_apply_apply _ f
  suffices h : (eqToHom (D.fiber_eq i U).symm).toFunctor ⋙
      (((torusFixedDiagramStageMap D E α i).hom.app ⟨op U⟩).toFunctor ⋙
        ((E.forget.leg i).hom.app ⟨op U⟩).toFunctor) =
      (eqToHom (D.fiber_eq i U).symm).toFunctor ⋙
        (((D.forget.leg i).hom.app ⟨op U⟩).toFunctor ⋙ (p.app ⟨op U⟩).toFunctor) by
    have hh := congrArg ((eqToHom (D.fiber_eq i U)).toFunctor ⋙ ·) h
    have hc : (eqToHom (D.fiber_eq i U)).toFunctor ⋙
        (eqToHom (D.fiber_eq i U).symm).toFunctor = 𝟭 _ := by
      rw [← Cat.Hom.comp_toFunctor, eqToHom_trans, eqToHom_refl, Cat.Hom.id_toFunctor]
    simpa only [← Functor.assoc, hc, Functor.id_comp] using hh
  apply actionFiberInclusion_cancel B U
  have hs : (eqToHom (D.fiber_eq i U).symm).toFunctor ⋙
      ((torusFixedDiagramStageMap D E α i).hom.app ⟨op U⟩).toFunctor =
      I ⋙ m ⋙ J.functor ⋙ (eqToHom (E.fiber_eq i U).symm).toFunctor :=
    torusFixedDiagramStageMap_eval D E α i U
  let k := Pseudofunctor.Grothendieck.map α
  let d := (eqToHom (D.fiber_eq i U).symm).toFunctor
  let l := ((D.forget.leg i).hom.app ⟨op U⟩).toFunctor
  let r := ((E.forget.leg i).hom.app ⟨op U⟩).toFunctor
  have h₁ := congrArg (· ⋙ r ⋙ actionFiberInclusion B U) hs
  have h₂ := congrArg ((I ⋙ m ⋙ J.functor) ⋙ ·) (E.evaluate i U)
  have h₃ := congrArg (fun L => I ⋙ m ⋙ L ⋙ HomotopyFixedFiber.evaluate i.overTarget B U) cancel
  have h₄ := congrArg (I ⋙ ·) (HomotopyFixedFiber.map_evaluate i.overTarget A B α U)
  have h₅ := congrArg (· ⋙ k) (D.evaluate i U).symm
  have h₆ := congrArg ((d ⋙ l) ⋙ ·) (actionFiberInclusion_comp_map A B α p hp U)
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆))))

end HodgeAtoms
