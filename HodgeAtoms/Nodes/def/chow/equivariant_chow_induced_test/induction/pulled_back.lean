module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.fibrewise_lift
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.product_action
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.projection_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.intertwine
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecomp.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcomp.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientEvaluation_coconeIso
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.evaluation_restrict
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.«def».api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
set_option quotPrecheck false in
local notation "Ext(" X "," Y ")" a:max =>
  StackOver.ofSliceMap (X).property.1 (Y).property.1 (X).property.2 (Y).property.2 a
set_option quotPrecheck false in
local notation "Triv(" G "," F ")" => trivialCoherentAction (yonedaGrp.obj G) (F).val
set_option quotPrecheck false in
local notation "Quo(" G "," F "," A ")" => stackActionQuotientSliceStack G F A
set_option quotPrecheck false in
local notation "Lab(" G ")" =>
  (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor

variable {k : Type u} [Field k]

local notation "S" => Spec (CommRingCat.of k)


/-- Pull a quotient cocone of `V` back along a map `n : M ⟶ [V/G]`. The result `W` is an action
over `V` whose quotient is `M`. -/
theorem exists_pulledBack_action (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (V M : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) V.val)
    (c : B.action ⟶ Triv(G,Quo(G,V,B)).action)
    (hc : IsTorsorQuotientCoconeEvaluationId G V Quo(G,V,B) B c (𝟙 _))
    (n : M.val ⟶ Quo(G,V,B).val) (dM : Quo(G,M,Triv(G,M)).val ⟶ M.val)
    (hM : IsTorsorQuotientCoconeEvaluationId G M M Triv(G,M) (𝟙 _) dM) :
    ∃ (W : FppfSliceStack S) (C : CoherentGroupPresheafAction (yonedaGrp.obj G) W.val)
      (p₁ : C.action ⟶ B.action) (p₂ : C.action ⟶ Triv(G,M).action)
      (ε : p₁ ≫ c ≅ p₂ ≫ Lab(G).whiskerLeft n),
      IsFibrewisePullback p₁ p₂ c (Lab(G).whiskerLeft n) ε ∧
      (Ext(Quo(G,W,C),M)
        (stackActionQuotientSliceMap G W M C Triv(G,M) p₂ ≫ dM)).left.IsFiberwiseEquiv := by
  let Q := Quo(G,V,B)
  let w : Triv(G,M).action ⟶ Triv(G,Q).action := Lab(G).whiskerLeft n
  obtain ⟨W, C, p₁, p₂, ε, hε, hsq⟩ :=
    exists_equivariant_fibreProduct G Q V M Triv(G,Q) B Triv(G,M) c w
  refine ⟨W, C, p₁, p₂, ε, hε, ?_⟩
  obtain ⟨dQ, hQ⟩ := torsorQuotientCoconeDescent_id G Q Q Triv(G,Q) (𝟙 _)
  have hB := trivialQuotient_projection_isTwoCartesian G M Q n dM hM dQ hQ
  have hP := isTwoCartesian_paste_left hB (isTwoCartesian_swap hsq) rfl rfl
  have h₁ := IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap G (A := B) (B := Triv(G,Q)) c hQ
  have h₂ := IsTorsorQuotientCoconeEvaluationId.postcomp G (X := V) (Z := Q) (W := Q)
    (c' := c ≫ 𝟙 _) (𝟙 _) (Iso.refl _) hc
  obtain ⟨i⟩ := ofSliceMap_iso_of_total (X := Q) (Y := Q) (h₁.existsIso G h₂)
  obtain ⟨i₁⟩ := ofSliceMap_comp_iso (X := Q) (Y := Quo(G,Q,Triv(G,Q))) (Z := Q)
    (stackActionQuotientSliceMap G V Q B Triv(G,Q) c) dQ
  obtain ⟨i₂⟩ := ofSliceMap_comp_iso (X := Quo(G,W,C)) (Y := Quo(G,M,Triv(G,M))) (Z := M)
    (stackActionQuotientSliceMap G W M C Triv(G,M) p₂) dM
  have hb : (Ext(Q,Q) (𝟙 Q.val ≫ 𝟙 Q.val)).left.IsFiberwiseEquiv :=
    StackOver.ofSliceMap_isFiberwiseEquiv _ _ _ _ _
      (fun U => inferInstanceAs (𝟭 (Q.val.obj ⟨op U⟩) ⋙ 𝟭 _).IsEquivalence)
  have hb' := isFiberwiseEquiv_of_iso (i₁ ≪≫ i) hb
  exact isFiberwiseEquiv_of_iso i₂.symm (isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom hP hb')

end HodgeAtoms.Stack
