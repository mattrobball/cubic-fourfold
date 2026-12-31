module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- Every element of the group over a test of a stack comes from a point of the product of the
group with the stack over that test. -/
theorem exists_label_of_groupPoint {S : Scheme.{u}} (F : FppfSliceStack S) (T : Grp (Over S))
    (x : (OnBase F).X.toSchPseudofunctor.CoGrothendieck)
    (t : (yonedaGrp.obj T).obj (op x.fiber.1.base)) :
    ∃ g : (Σ g, ((schemeOverStack (Grp.X T)).toBase.app ⟨op x.base⟩).toFunctor.obj g ≅
        ((StackOver.toBase (OnBase F)).app ⟨op x.base⟩).toFunctor.obj x.fiber),
      sliceExtensionActionGroupPoint F.property.1 F.property.2 x.base ⟨g.1, x.fiber, g.2⟩ = t := by
  obtain ⟨V, a⟩ := x
  obtain ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩ := a
  change U = V at hleft
  subst hleft
  let a : (OnBase F).X.toSchPseudofunctor.obj ⟨op U⟩ := ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, rfl⟩
  let m : (Over.mk (SliceExtension.g a)) ⟶ a.1.base := Over.homMk (𝟙 U)
    ((Category.id_comp _).trans (Category.id_comp fU).symm)
  let p := stackActionPair T (OnBase F) ⟨op U⟩ a ((yonedaGrp.obj T).map m.op t)
  refine ⟨⟨p.fst, p.iso⟩, ?_⟩
  refine (sliceExtensionActionGroupPoint_pair T F.property.1 F.property.2 ⟨op U⟩ a _).trans ?_
  exact Over.OverMorphism.ext ((Category.id_comp _).trans
    (Category.id_comp (show a.1.base ⟶ T.X from t).left))

/-- The labels of a point of a stack over a test are the points of the group over that test. -/
theorem label_groupPoint_bijective {S : Scheme.{u}} (F : FppfSliceStack S) (T : Grp (Over S))
    (V : Scheme.{u}) (b : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩) :
    Function.Bijective (fun v : (Σ g, ((schemeOverStack (Grp.X T)).toBase.app ⟨op V⟩).toFunctor.obj g ≅
        ((StackOver.toBase (OnBase F)).app ⟨op V⟩).toFunctor.obj b) =>
      (show (yonedaGrp.obj T).obj (op b.1.base) from
        sliceExtensionActionGroupPoint F.property.1 F.property.2 V ⟨v.1, b, v.2⟩)) := by
  refine ⟨?_, fun t => exists_label_of_groupPoint F T ⟨V, b⟩ t⟩
  rintro ⟨g, i⟩ ⟨g', i'⟩ h
  have h₁ : eqToHom b.2 ≫ g.down.as = eqToHom b.2 ≫ g'.down.as :=
    congrArg (fun k : b.1.base ⟶ T.X => k.left) h
  have h₂ : g = g' := ULift.ext (Discrete.ext ((cancel_epi _).mp h₁))
  subst h₂
  have : i = i' := Iso.ext (HodgeAtoms.schemeStack_hom_subsingleton (S := S) ⟨op V⟩ _ _)
  rw [this]

end HodgeAtoms
