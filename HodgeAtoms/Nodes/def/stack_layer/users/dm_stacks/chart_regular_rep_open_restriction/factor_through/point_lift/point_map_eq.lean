module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- A map on point spaces that is compatible with `φ` on scheme points is the map on point
spaces induced by `φ`. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through.point_lift.point_map_eq"]
theorem chartRegularRep_openRestriction_factorThrough_pointLift_pointMapEq
    {Y Z : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom Y Z)
    (f : dmFiniteTypeProperStacks.points Y → dmFiniteTypeProperStacks.points Z)
    (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme Y T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Z T (t.vcomp φ) s) :
    ∀ v : dmFiniteTypeProperStacks.points Y, f v = stackPointsMap φ v := by
  intro v
  refine Quot.inductionOn v (fun a => ?_)
  obtain ⟨S, hS, x⟩ := a
  have hS' : IsSpecOfField S := hS
  obtain ⟨K, hK, ⟨eK⟩⟩ := hS
  let _ := hK.toField
  let e : S ≅ Spec (CommRingCat.of K) := eK
  obtain ⟨s⟩ : Nonempty S := ⟨e.inv default⟩
  let t : StackInGroupoids.Hom (schemeStack S) Y :=
    pointTrans Y.toSchPseudofunctor S x
  have e1 : ((t.app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) ≅ x :=
    (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId ⟨op S⟩)).app x
  have h1 : StackPoints.ofScheme t s =
      (Quot.mk _ ⟨S, hS', x⟩ : StackPoints Y) := by
    refine Quot.sound ⟨Spec (S.residueField s),
      ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      S.fromSpecResidueField s, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId
        ⟨op (Spec (S.residueField s))⟩)).app _ ≪≫
      (Y.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso e1
  have h2 : StackPoints.ofScheme (t.vcomp φ) s =
      (Quot.mk _ ⟨S, hS', (φ.app ⟨op S⟩).toFunctor.obj x⟩ : StackPoints Z) := by
    refine Quot.sound ⟨Spec (S.residueField s),
      ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      S.fromSpecResidueField s, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId
        ⟨op (Spec (S.residueField s))⟩)).app _ ≪≫
      (Z.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
        ((φ.app ⟨op S⟩).toFunctor.mapIso e1)
  have hf' : f (StackPoints.ofScheme t s) =
      StackPoints.ofScheme (t.vcomp φ) s := hf S t s
  exact (congrArg f h1.symm).trans
    (hf'.trans (h2.trans (stackPointsMap_mk φ S hS' x).symm))

end HodgeAtoms.Stack.IntegralSubstack
