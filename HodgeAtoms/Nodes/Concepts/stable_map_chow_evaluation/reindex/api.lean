module

public import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation
import all HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.evaluation_reindex
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.def.api
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.mixed_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper

import HodgeAtoms.Nodes.«def».chow.mixed_quotient_map_composition

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Base" => Spec (CommRingCat.of ℂ)

variable (Y : SmoothProjectiveComplexVariety) (T : Grp (Over Base))
  (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
  [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
  (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
  {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)

/-- Restriction of a commuting evaluation triangle, including the
comparison from the action on points to the chosen scheme action. -/
theorem restrict_eval_triangle {S : Scheme.{0}} {G H : (Over S)ᵒᵖ ⥤ GrpCat.{0}}
    (π : H ⟶ G) {F F' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (A : CoherentGroupPresheafAction G F) (B : CoherentGroupPresheafAction G F')
    {D : LocallyDiscrete (Grothendieck (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{0, 1}}
    (t : A.action ⟶ A.action) (f g : A.action ⟶ D) (u : D ⟶ B.action) (h : t ≫ f = g) :
    Nonempty ((CoherentGroupPresheafAction.restrictGroupHom π (A := A) (A' := A) t ≫
      CoherentGroupPresheafAction.restrictGroupHom π (A := A) (A' := B) (f ≫ u)) ≅
        CoherentGroupPresheafAction.restrictGroupHom π (A := A) (A' := B) (g ≫ u)) := by
  subst g
  let P := (Grothendieck.map (Functor.whiskerRight π
    (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor
  simp only [CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft]
  exact ⟨(P.whiskerLeftComp t (f ≫ u)).symm ≪≫
    (P.precomposition Cat.{0, 1}).map₂Iso (α_ t f u).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the given labelled endomorphism, keeping the same relabelling for all evaluations. -/
theorem stableMapChowEvaluation_reindex_of_labelled (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let A := degreeStableMapCoherentAction Y T hT n β
    ∀ (t : A.action ⟶ A.action),
      (∀ i, t ≫ (stableMapLabelledEvaluation Y T hT n β i).choose =
        (stableMapLabelledEvaluation Y T hT n β (σ i)).choose) →
      ∀ i, Nonempty (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A := A) (A' := A) t ≫ stableMapChowEvaluation Y T hT n β ρ i ≅
        stableMapChowEvaluation Y T hT n β ρ (σ i)) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro A t ht i
  let B := (stackActionQuotient_ofScheme T Y.over).choose_spec.choose
  let e := (stackActionQuotient_ofScheme T Y.over).choose_spec.choose_spec.2.1
  exact restrict_eval_triangle (yonedaGrp.map ρ) A B t
    (stableMapLabelledEvaluation Y T hT n β i).choose
    (stableMapLabelledEvaluation Y T hT n β (σ i)).choose (eqToHom e.symm) (ht i)

set_option backward.isDefEq.respectTransparency false in
/-- The permutation of the evaluation maps lifts to the coherent action
after restriction to any coordinate torus. -/
theorem exists_stableMapChowEvaluation_reindex (σ : Equiv.Perm (Fin n)) :
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    ∃ t : X.action.action ⟶ X.action.action, ∀ i,
      Nonempty (t ≫ stableMapChowEvaluation Y T hT n β ρ i ≅
        stableMapChowEvaluation Y T hT n β ρ (σ i)) := by
  intro X
  letI := degreeStableMapProperty_isClosed Y n β
  let A := degreeStableMapCoherentAction Y T hT n β
  obtain ⟨t, _, ht⟩ := exists_degreeStableMapCoherentAction_reindex Y T hT n β σ
  refine ⟨CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A) (A' := A) t, ?_⟩
  exact stableMapChowEvaluation_reindex_of_labelled Y T hT n β ρ σ t ht

/-- Any equivariant endomorphism of the fixed-degree stable-map stack
induces a proper self-map after base change along a classifying map. -/
theorem stableMapMixedEndomorphism_proper :
    let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    ∀ (C : StackOver Base) (c : StackOver.Hom C (quotientStackOver G.X (Over.mk (𝟙 Base))))
      (h : IsSeparatedDMFiniteType
        (StackOver.twoFibreProduct (stackActionQuotientForget G X.stack X.action) c))
      (t : X.action.action ⟶ X.action.action),
      IsProperMorphismDMStacks h h
        (stackActionMixedQuotientMapAlong G X.stack X.action c X.stack X.action t) := by
  intro G X C c h t
  refine isProperMorphismDMStacks_stackActionMixedQuotientMapAlong G X.stack X.action c
    X.stack X.action t X.isDM X.isDM h h ?_
  exact properDMStack_hom_isProper X.isDM X.isDM
    (stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2 _

/-- The mixed endomorphism is proper and permutes the individual evaluation
maps, even after arbitrary base change from the classifying stack. -/
theorem exists_stableMapMixedEvaluation_reindex (σ : Equiv.Perm (Fin n)) :
    let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    let Z := schemeActionEquivariantChowStack T Y.over ρ
    ∃ t : X.action.action ⟶ X.action.action,
      ∀ (C : StackOver Base) (c : StackOver.Hom C (quotientStackOver G.X (Over.mk (𝟙 Base)))),
      let M := StackOver.twoFibreProduct (stackActionQuotientForget G X.stack X.action) c
      let N := StackOver.twoFibreProduct (stackActionQuotientForget G Z.stack Z.action) c
      let R := stackActionMixedQuotientMapAlong G X.stack X.action c X.stack X.action t
      let ev := fun i => stackActionMixedQuotientMapAlong G X.stack X.action c Z.stack Z.action
        (stableMapChowEvaluation Y T hT n β ρ i)
      (∀ h : IsSeparatedDMFiniteType M, IsProperMorphismDMStacks h h R) ∧
      ∀ i, Nonempty (((show M.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from R.left) ≫
        (show M.X.toSchPseudofunctor ⟶ N.X.toSchPseudofunctor from (ev i).left)) ≅
        (show M.X.toSchPseudofunctor ⟶ N.X.toSchPseudofunctor from (ev (σ i)).left)) := by
  intro G X Z
  obtain ⟨t, ht⟩ := exists_stableMapChowEvaluation_reindex Y T hT n β ρ σ
  refine ⟨t, fun C c => ⟨fun h => stableMapMixedEndomorphism_proper Y T hT n β ρ C c h t, ?_⟩⟩
  intro i
  obtain ⟨e⟩ := ht i
  exact mixedQuotientMapComposition X X Z t (stableMapChowEvaluation Y T hT n β ρ i)
    (stableMapChowEvaluation Y T hT n β ρ (σ i)) e c

end HodgeAtoms.Stack
