module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# The finite-type, Deligne--Mumford and proper stack definition bundle

Split out of `dm_realization/v1.lean` (moved verbatim; names and statements unchanged)
so that its users do not rebuild when the lemmas there change.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v u₁ v₁

attribute [local instance] CategoryTheory.uliftCategory




/-- A morphism of stacks in groupoids induces a map on points, continuous for the topology of
points, sending the point of a scheme point `s` of `T` given by `t : h_T ⟶ X` to the point of `s`
given by the composite `h_T ⟶ X ⟶ Y`. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.points_map_continuous"]
theorem points_map_continuous {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y) :
    ∃ f : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y,
      @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
        (dmFiniteTypeProperStacks.pointsTopology Y) f ∧
      ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
        f (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
          dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s := by
  let f : StackPoints X → StackPoints Y :=
    Quot.map (fun a =>
      ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩) (by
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
  refine ⟨f, ?_, hcomp⟩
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
