module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# The map on point spaces, on field points
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism `φ : X ⟶ Y` of stacks in groupoids induces a continuous map `|X| ⟶ |Y|` sending the
class of a field point `(S, x)` to the class of `(S, φ x)`. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous"]
theorem stackPoints_map_continuous {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y) :
    ∃ f : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y,
      @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
        (dmFiniteTypeProperStacks.pointsTopology Y) f ∧
      ∀ a : StackFieldPoint X.toSchPseudofunctor,
        f (show dmFiniteTypeProperStacks.points X from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ : StackPoints X)) =
        (show dmFiniteTypeProperStacks.points Y from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints Y)) := by
  let f : StackPoints X → StackPoints Y :=
    Quot.map (fun a => ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩) (by
      rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
      refine ⟨L, hL, i, j, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (φ.naturality i.op.toLoc)).symm.app a.x ≪≫
        (φ.app ⟨op L⟩).toFunctor.mapIso e ≪≫
        (Cat.Hom.toNatIso (φ.naturality j.op.toLoc)).app b.x)
  have hcomp : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      f (StackPoints.ofScheme t s) =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp t φ) s := by
    intro T t s
    refine Quot.sound ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
      (Cat.Hom.toNatIso (φ.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).symm.app _
  refine ⟨f, ?_, fun a => rfl⟩
  change @Continuous _ _ (StackPoints.instTopologicalSpace X)
    (StackPoints.instTopologicalSpace Y) f
  refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun p => ?_
  rw [continuous_coinduced_dom]
  have hfun : f ∘ StackPoints.ofScheme p =
      StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp p φ) :=
    funext (hcomp U p)
  rw [hfun]
  exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := Pseudofunctor.StrongTrans.vcomp p φ)
    continuous_coinduced_rng)

end HodgeAtoms.Stack
