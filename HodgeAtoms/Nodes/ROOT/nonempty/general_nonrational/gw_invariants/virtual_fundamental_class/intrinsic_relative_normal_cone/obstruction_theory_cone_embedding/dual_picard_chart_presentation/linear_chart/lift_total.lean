module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.lift_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift.component.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence

public section
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- Lift only the fibre objects of a total category whose arrows already have
the desired universe. -/
noncomputable def chartObjectULiftTotal {C : Type 1} [Category.{0} C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1,1}) :
    F.CoGrothendieck ⥤ (F.comp catObjectULift.{2,1,1}).CoGrothendieck where
  obj x := ⟨x.base, ULift.up x.fiber⟩
  map f := ⟨f.base, f.fiber⟩
  map_id x := by
    ext1
    · rfl
    · simp only [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber,
        Pseudofunctor.comp_mapId, eqToHom_refl, Iso.trans_inv, Cat.Hom₂.comp_app,
        Functor.mapIso_inv, PrelaxFunctor.mapFunctor_map, catObjectULift_map₂_app,
        catObjectULift_mapId_inv_app]
      erw [Category.comp_id, Category.id_comp]
  map_comp f g := by
    ext1
    · rfl
    · simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
        Pseudofunctor.comp_mapComp, eqToHom_refl, Iso.trans_inv, Cat.Hom₂.comp_app,
        Functor.mapIso_inv, PrelaxFunctor.mapFunctor_map, catObjectULift_map₂_app,
        catObjectULift_mapComp_inv_app]
      erw [Category.comp_id, Category.id_comp]
      rfl

/-- The total universe comparison is an equivalence over the base, marked at a
trivial quotient object and the lift of its defining section. -/
theorem chartULiftMarkedTotal {C : Type 1} [Category.{0} C]
    {J : GrothendieckTopology C} {A B : Sheaf J AddCommGrpCat.{0}} (d : A ⟶ B)
    (U : C) (b : (B.over U).obj.obj (op (Over.mk (𝟙 U)))) :
    let L := Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J
    let Q := abelianQuotientStack J A B d
    let Q' := abelianQuotientStack J (L.obj A) (L.obj B) (L.map d)
    let x : Q.CoGrothendieck := ⟨U, trivialQuotientObject J A B d U b⟩
    let y : Q'.CoGrothendieck := ⟨U, trivialQuotientObject J (L.obj A) (L.obj B) (L.map d) U (ULift.up b)⟩
    ∃ (g : Q.CoGrothendieck ≌ Q'.CoGrothendieck)
      (v : g.functor ⋙ Pseudofunctor.CoGrothendieck.forget Q' ≅ Pseudofunctor.CoGrothendieck.forget Q)
      (i : g.functor.obj x ≅ y), i.hom.base = v.hom.app x := by
  intro L Q Q' x y
  let H := chartObjectULiftTotal Q
  have hf : H.Faithful := ⟨fun {a b f g} h => by
    exact congrArg (fun m : H.obj a ⟶ H.obj b => (⟨m.base, m.fiber⟩ : a ⟶ b)) h⟩
  have hfull : H.Full := ⟨fun f => ⟨⟨f.base, f.fiber⟩, rfl⟩⟩
  have he : H.EssSurj := ⟨fun z => ⟨⟨z.base, z.fiber.down⟩, ⟨Iso.refl _⟩⟩⟩
  have : H.IsEquivalence := {}
  let α := csaUniverseLiftMap (d := d)
  have := coGrothendieckMap_isEquivalence α (fun a => csaUniverseLiftMap_app_isEquivalence a)
  obtain ⟨i⟩ := chartLiftTrivialSection d U b
  refine ⟨(H ⋙ Pseudofunctor.CoGrothendieck.map α).asEquivalence, Iso.refl _,
    (Pseudofunctor.CoGrothendieck.ι Q' U).mapIso i.symm, ?_⟩
  rfl
end HodgeAtoms.Stack
