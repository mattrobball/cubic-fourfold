module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_germ_relation

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The germ relation on representatives of rational sections is already transitive (and
symmetric and reflexive), so its transitive closure adds nothing: if the transitive closure
relates two representatives, the germ relation itself does. -/
@[blueprint "rational_section_germ_eqvgen"]
theorem rationalSectionGerm_eqvgen (X : StackInGroupoids.{u})
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (a b : rationalSectionRepresentative X F)
    (h : Relation.EqvGen (rationalSectionGermRelation X F) a b) :
    rationalSectionGermRelation X F a b := by
  induction h with
  | rel _ _ hrel => exact hrel
  | refl r =>
    refine ⟨r.1, Set.subset_inter subset_rfl subset_rfl, fun V => rfl⟩
  | symm x y _ ih =>
    obtain ⟨B, hBA, heq⟩ := ih
    refine ⟨B, hBA.trans (Set.inter_comm _ _).subset, fun V => (heq V).symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    let : TopologicalSpace (dmFiniteTypeProperStacks.points X) :=
      dmFiniteTypeProperStacks.pointsTopology X
    obtain ⟨B₁, hB₁, heq₁⟩ := ih₁
    obtain ⟨B₂, hB₂, heq₂⟩ := ih₂
    let B : {s : Set (dmFiniteTypeProperStacks.points X) //
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
          @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s} :=
      ⟨B₁.1 ∩ B₂.1, B₁.2.1.inter B₂.2.1, B₁.2.2.inter_of_isOpen_left B₂.2.2 B₁.2.1⟩
    refine ⟨B, fun p hp => ⟨(hB₁ hp.1).1, (hB₂ hp.2).2⟩, fun V => ?_⟩
    let V₁ : (denseOpenEtaleSubcategory X B₁)ᵒᵖ :=
      op ⟨V.unop.1, fun T g t => (V.unop.2 T g t).1⟩
    let V₂ : (denseOpenEtaleSubcategory X B₂)ᵒᵖ :=
      op ⟨V.unop.1, fun T g t => (V.unop.2 T g t).2⟩
    exact (heq₁ V₁).trans (heq₂ V₂)

end HodgeAtoms.Stack
