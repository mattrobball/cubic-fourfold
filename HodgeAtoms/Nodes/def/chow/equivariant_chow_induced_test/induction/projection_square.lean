module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecomp.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcomp.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientComparison
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientSquare
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.map_forget.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme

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
local notation "Quo(" G "," F ")" => stackActionQuotientSliceStack G F Triv(G,F)

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom]

/-- The quotient of a trivial action is the product with the classifying stack, for any descent
of the identity cocone. -/
theorem trivialQuotient_isTwoCartesian (F : FppfSliceStack S)
    (d : Quo(G,F).val ⟶ F.val)
    (hd : IsTorsorQuotientCoconeEvaluationId G F F Triv(G,F) (𝟙 _) d) :
    IsTwoCartesian (Ext(Quo(G,F),F) d).left (stackActionQuotientForget G F Triv(G,F)).left
      (OnBase F).toBase (quotientStackOver G.X (Over.mk (𝟙 S))).toBase := by
  have hB := trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) F.val
  obtain ⟨d₀, h₀⟩ : ∃ d₀ : (stackActionQuotientSlicePresentation G F
      (Triv(G,F).restrictGroup (yonedaGrp.map (𝟙 G)))).1 ⟶ F.val, HEq d₀ d :=
    ⟨hB.symm ▸ d, eqRec_heq (φ := fun B' =>
      (stackActionQuotientSlicePresentation G F B').1 ⟶ F.val) hB.symm d⟩
  have hd₀ := (IsTorsorQuotientCoconeEvaluationId.iff_evaluation G h₀).mp hd
  have hsq := trivialActionQuotientSquare G F hd₀
  have aux : ∀ (B : CoherentGroupPresheafAction (yonedaGrp.obj G) F.val)
      (h : Triv(G,F).restrictGroup (yonedaGrp.map (𝟙 G)) = B)
      (d₁ : (stackActionQuotientSliceStack G F B).val ⟶ F.val), HEq d₀ d₁ →
      (congrArg (fun B => StackOver.Hom (stackActionQuotient G F B) (OnBase F)) h).mp
        (Ext(stackActionQuotientSliceStack G F
          (Triv(G,F).restrictGroup (yonedaGrp.map (𝟙 G))),F) d₀) =
        Ext(stackActionQuotientSliceStack G F B,F) d₁ := by
    intro B h d₁ hd₁
    subst h
    cases hd₁
    rfl
  have ht : trivialActionQuotientProjection G F d₀ hd₀ = Ext(Quo(G,F),F) d := aux _ hB d h₀
  rw [ht] at hsq
  exact hsq

/-- For trivial actions, the quotient projection is Cartesian along any map: `[M/G]` is the
fibre product of `M` and `[Q/G]` over `Q`. -/
theorem trivialQuotient_projection_isTwoCartesian (M Q : FppfSliceStack S) (n : M.val ⟶ Q.val)
    (dM : Quo(G,M).val ⟶ M.val)
    (hM : IsTorsorQuotientCoconeEvaluationId G M M Triv(G,M) (𝟙 _) dM)
    (dQ : Quo(G,Q).val ⟶ Q.val)
    (hQ : IsTorsorQuotientCoconeEvaluationId G Q Q Triv(G,Q) (𝟙 _) dQ) :
    IsTwoCartesian (Ext(Quo(G,M),M) dM).left
      (stackActionQuotientMap G M Q Triv(G,M) Triv(G,Q)
        ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft n)).left
      (Ext(M,Q) n).left (Ext(Quo(G,Q),Q) dQ).left := by
  let w : Triv(G,M).action ⟶ Triv(G,Q).action :=
    (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft n
  have h₁ := IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap G
    (A := Triv(G,M)) (B := Triv(G,Q)) w hQ
  have h₂ := IsTorsorQuotientCoconeEvaluationId.postcomp G (X := M) (Z := M) (W := Q)
    (c' := w ≫ 𝟙 _) n (λ_ w ≪≫ (ρ_ w).symm) hM
  obtain ⟨e, he⟩ := h₁.existsIso G h₂
  obtain ⟨cell⟩ := ofSliceMap_square_of_total (P := Quo(G,M)) (Q := Quo(G,Q)) (R := M) (T := Q)
    (stackActionQuotientSliceMap G M Q Triv(G,M) Triv(G,Q) w) dQ dM n e he
  obtain ⟨i⟩ := stackActionQuotientMap_forget_iso G M Q Triv(G,M) Triv(G,Q) w
  refine isTwoCartesian_swap (isTwoCartesian_paste_cancel_scheme S
    (topR := (stackActionQuotientForget G Q Triv(G,Q)).left)
    (right := (quotientStackOver G.X (Over.mk (𝟙 S))).toBase)
    (botR := (OnBase Q).toBase) rfl rfl
    (isTwoCartesian_swap (trivialQuotient_isTwoCartesian G Q dQ hQ)) ?_ cell)
  have hw : (OnBase M).toBase = (Ext(M,Q) n).left.vcomp (OnBase Q).toBase :=
    (CategoryTheory.Over.w (Ext(M,Q) n)).symm
  rw [← hw]
  exact isTwoCartesian_of_iso_top_bot i.symm (Iso.refl _)
    (isTwoCartesian_swap (trivialQuotient_isTwoCartesian G M dM hM))

end HodgeAtoms.Stack
