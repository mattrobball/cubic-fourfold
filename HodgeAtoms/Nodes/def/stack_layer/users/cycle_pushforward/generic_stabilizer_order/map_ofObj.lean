module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `φ : Y ⟶ Z` be a morphism of stacks and `f : |Y| → |Z|` a map sending the point of `s`
given by any `t : h_T ⟶ Y` to the point of `s` given by `t ≫ φ`. Then `f` sends the point of `s`
given by any object `y` of `Y` over `T` to the point of `s` given by `φ(y)`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.map_ofObj"]
theorem points_map_ofObj {Y Z : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom Y Z)
    (f : dmFiniteTypeProperStacks.points Y → dmFiniteTypeProperStacks.points Z)
    (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme Y T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Z T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩) (s : T) :
    f (StackPoints.ofObj y s) = StackPoints.ofObj ((φ.app ⟨op T⟩).toFunctor.obj y) s := by
  -- isomorphic objects give the same points
  have ofObj_iso : ∀ {X : StackInGroupoids.{u}} {z z' : X.toSchPseudofunctor.obj ⟨op T⟩}
      (_ : z ≅ z'), StackPoints.ofObj z s = StackPoints.ofObj z' s := by
    intro X z z' i
    apply Quot.sound
    exact ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _,
      ⟨(X.toSchPseudofunctor.map (𝟙 (Spec (T.residueField s))).op.toLoc).toFunctor.mapIso
        ((X.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.mapIso i)⟩⟩
  let t : StackInGroupoids.Hom (schemeStack T) Y := projectiveBundlePoint ⟨T, y⟩
  -- the object `t(id_T)` is `y` pulled back along the identity
  let i : (t.app ⟨op T⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≅ y :=
    (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId ⟨op T⟩)).app y
  have h := hf T t s
  change f (StackPoints.ofObj _ s) = StackPoints.ofObj _ s at h
  rw [← ofObj_iso i, h]
  exact ofObj_iso ((φ.app ⟨op T⟩).toFunctor.mapIso i)

end HodgeAtoms.Stack.IntegralSubstack
