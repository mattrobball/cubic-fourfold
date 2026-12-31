module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_diagram
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.reindex_constraints

/-!
# Coherences of a reindexed diagram

A diagram reindexed along a functor inherits monoidal unit and composition isomorphisms.
-/

public section

open CategoryTheory

namespace HodgeAtoms.Stack.PicardStackDiagram

private theorem isMonoidal_of_eqToHom_comp {A B : Type*} [Category* A] [Category* B]
    [MonoidalCategory A] [MonoidalCategory B] {F F' G : A ⥤ B} (e : F = F')
    (hF : F.Monoidal) (hF' : F'.Monoidal) (he : HEq hF hF') [G.Monoidal] (τ : F' ⟶ G)
    (hτ : NatTrans.IsMonoidal τ) (τ' : F ⟶ G)
    (h : ∀ x, τ'.app x = eqToHom (congrArg (fun K : A ⥤ B => K.obj x) e) ≫ τ.app x) :
    NatTrans.IsMonoidal τ' := by
  subst e
  obtain rfl := eq_of_heq he
  obtain rfl : τ' = τ := by
    ext x
    exact (h x).trans (Category.id_comp _)
  exact hτ

/-- The coherences of a diagram remain monoidal after reindexing. -/
@[blueprint "scalar_diagram_coherences_reindex"]
theorem MonoidalCoherences.reindex {B B' : Type*} [Category* B] [Category* B']
    {H : PicardStackDiagram B} {h : H.Transition} (hc : H.MonoidalCoherences h) (k : B' ⥤ B) :
    (H.reindex k).MonoidalCoherences (reindexTransition k h) := by
  refine ⟨fun U => ?_, fun {U V W} f g => ?_⟩
  · letI := H.monoidal ⟨k.obj U.as⟩
    letI := h (𝟙 (⟨k.obj U.as⟩ : LocallyDiscrete B))
    have e : (k.map (𝟙 U.as)).toLoc = 𝟙 (⟨k.obj U.as⟩ : LocallyDiscrete B) :=
      congrArg Quiver.Hom.toLoc (k.map_id U.as)
    exact isMonoidal_of_eqToHom_comp (congrArg (fun m => (H.diagram.map m).toFunctor) e)
      (h (k.map (𝟙 U.as)).toLoc) (h (𝟙 _)) (by rw [e]) _ (hc.1 ⟨k.obj U.as⟩) _
      (fun x => reindex_mapId_hom_app k H.diagram U.as x)
  · letI := H.monoidal ⟨k.obj U.as⟩
    letI := H.monoidal ⟨k.obj V.as⟩
    letI := H.monoidal ⟨k.obj W.as⟩
    letI := h (k.map f.as).toLoc
    letI := h (k.map g.as).toLoc
    have e : (k.map (f.as ≫ g.as)).toLoc = (k.map f.as).toLoc ≫ (k.map g.as).toLoc :=
      congrArg Quiver.Hom.toLoc (k.map_comp f.as g.as)
    exact isMonoidal_of_eqToHom_comp (congrArg (fun m => (H.diagram.map m).toFunctor) e)
      (h (k.map (f.as ≫ g.as)).toLoc) (h ((k.map f.as).toLoc ≫ (k.map g.as).toLoc)) (by rw [e]) _
      (hc.2 (k.map f.as).toLoc (k.map g.as).toLoc) _
      (fun x => reindex_mapComp_hom_app k H.diagram f.as g.as x)

end HodgeAtoms.Stack.PicardStackDiagram

namespace HodgeAtoms.Stack

universe u v w

/-- The diagram of a scalar presentation has monoidal coherences. -/
theorem IsScalarPicardDiagram.monoidalCoherences {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] {O : Sheaf J RingCat.{w}}
    {d : Arrow (SheafOfModules.{w} O)} {H : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))}
    {h : H.Transition}
    {η : (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor h)
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj d))}
    (hη : IsScalarPicardDiagram d H h η) : H.MonoidalCoherences h :=
  hη.1

end HodgeAtoms.Stack
