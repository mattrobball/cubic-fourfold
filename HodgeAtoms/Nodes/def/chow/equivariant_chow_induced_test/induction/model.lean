module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.fibrewise_lift
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.pulled_back
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.slice_map
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.change_group.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.intertwine
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecomp.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcomp.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientEvaluation_coconeIso
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.evaluation_restrict
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.«def».api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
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

set_option quotPrecheck false in
local notation "Res(" ρ "," X "," Y ")" t:max =>
  CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := X) (A' := Y) t

variable {k : Type u} [Field k]

local notation "S" => Spec (CommRingCat.of k)

/-- Conjugating a comparison of maps by equalities of source and target. -/
private theorem transport_square {B : Type*} [Bicategory B] {E F₁ F₂ G₁ G₂ : B} (hF : F₁ = F₂)
    (hG : G₁ = G₂) (q : E ⟶ F₂) (a : F₁ ⟶ G₁) (b : F₂ ⟶ G₂) (w : E ⟶ G₁)
    (h : Nonempty (a ≫ eqToHom hG ≅ eqToHom hF ≫ b)) (h' : Nonempty (q ≫ b ≅ w ≫ eqToHom hG)) :
    Nonempty (w ≅ (q ≫ eqToHom hF.symm) ≫ a) := by
  subst hF hG
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  exact ⟨(ρ_ w).symm ≪≫ e'.symm ≪≫ Bicategory.whiskerLeftIso q ((λ_ b).symm ≪≫ e.symm ≪≫ ρ_ a) ≪≫
    Bicategory.whiskerRightIso (ρ_ q).symm a⟩

/-- An equality of targets and its inverse cancel. -/
private theorem cancel_eqToHom {B : Type*} [Bicategory B] {E F₁ F₂ : B} (hF : F₁ = F₂)
    (q : E ⟶ F₂) : Nonempty ((q ≫ eqToHom hF.symm) ≫ eqToHom hF ≅ q) := by
  subst hF
  exact ⟨Bicategory.whiskerRightIso (ρ_ q) _ ≪≫ ρ_ q⟩


/-- Restriction of the group sends the identity to the identity. -/
private theorem restrictGroupHom_id_iso {G H : Grp (Over S)} (ρ : H ⟶ G)
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) F) :
    Nonempty (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := B) (A' := B)
      (𝟙 _) ≅ 𝟙 _) := by
  rw [CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft]
  exact ⟨Pseudofunctor.whiskerLeftId _ B.action⟩

/-- An `H`-equivariant map from `E` to a `G`-stack `V` factors through a `G`-stack `W` over `V`
for which `[E/H] ⟶ [W/G]` is an equivalence. -/
theorem exists_induced_model {G H : Grp (Over S)} [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] [IsAffineHom H.X.hom] [Flat H.X.hom]
    [LocallyOfFinitePresentation H.X.hom] (ρ : H ⟶ G) (E V : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj H) E.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) V.val)
    (l : A.action ⟶ (B.restrictGroup (yonedaGrp.map ρ)).action) :
    ∃ (W : FppfSliceStack S) (C : CoherentGroupPresheafAction (yonedaGrp.obj G) W.val)
      (p : C.action ⟶ B.action) (i : A.action ⟶ (C.restrictGroup (yonedaGrp.map ρ)).action),
      Nonempty (i ≫ CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A := C) (A' := B) p ≅ l) ∧
      ∀ (c : C.action ⟶ Triv(G,Quo(G,W,C)).action),
        IsTorsorQuotientCoconeEvaluationId G W Quo(G,W,C) C c (𝟙 _) →
        (Ext(Quo(H,E,A),Quo(G,W,C))
          (stackActionQuotientSliceMap H E W A (C.restrictGroup (yonedaGrp.map ρ)) i ≫
            torsorQuotientCoconeDescentMap ρ W Quo(G,W,C) C c)).left.IsFiberwiseEquiv := by
  let M := Quo(H,E,A)
  let Q := Quo(G,V,B)
  let B' := B.restrictGroup (yonedaGrp.map ρ)
  let κ (F : FppfSliceStack S) := congrArg CoherentGroupPresheafAction.action
    (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) F.val)
  obtain ⟨cE, hE⟩ := exists_identityEvaluationCocone_concrete H E A
  obtain ⟨cV, hV⟩ := exists_identityEvaluationCocone_concrete G V B
  obtain ⟨dM, hM⟩ := torsorQuotientCoconeDescent_id G M M Triv(G,M) (𝟙 _)
  -- the map `[E/H] ⟶ [V/G]` and its evaluation
  let n : M.val ⟶ Q.val :=
    stackActionQuotientSliceMap H E V A B' l ≫ torsorQuotientCoconeDescentMap ρ V Q B cV
  have hn : IsTorsorQuotientCoconeEvaluationId H E Q A (l ≫ Res(ρ,B,Triv(G,Quo(G,V,B))) cV ≫ eqToHom (κ Q)) n :=
    IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap H (A := A) (B := B') l
      ((IsTorsorQuotientCoconeEvaluation.iff_restrictGroup ρ V Q B cV _).mp
        (stackActionQuotientChangeGroupMap_isEvaluation G ρ V B cV))
  obtain ⟨en⟩ := quotientEvaluation_coconeIso H (A := A) cE hE Q _ n hn
  obtain ⟨W, C, p₁, p₂, ε, hε, hD⟩ := exists_pulledBack_action G V M B cV hV n dM hM
  -- the equivariant map to `W`
  let w : Triv(G,M).action ⟶ Triv(G,Q).action := Lab(G).whiskerLeft n
  let b : A.action ⟶ (Triv(G,M).restrictGroup (yonedaGrp.map ρ)).action :=
    cE ≫ eqToHom (κ M).symm
  have hw : Nonempty (Res(ρ,Triv(G,M),Triv(G,Q)) w ≫ eqToHom (κ Q) ≅ eqToHom (κ M) ≫ Lab(H).whiskerLeft n) := by
    obtain ⟨e⟩ := restrictGroupHom_intertwine_map ρ Triv(G,M) (𝟙 _) Triv(G,Q) (𝟙 _) w n
      ⟨ρ_ w ≪≫ (λ_ w).symm⟩
    obtain ⟨i₁⟩ := restrictGroupHom_id_iso ρ Triv(G,M)
    obtain ⟨i₂⟩ := restrictGroupHom_id_iso ρ Triv(G,Q)
    exact ⟨Bicategory.whiskerLeftIso _ ((λ_ _).symm ≪≫ Bicategory.whiskerRightIso i₂.symm _) ≪≫
      e.symm ≪≫ Bicategory.whiskerRightIso (Bicategory.whiskerRightIso i₁ _ ≪≫ λ_ _) _⟩
  obtain ⟨e⟩ := transport_square (κ M) (κ Q) cE (Res(ρ,Triv(G,M),Triv(G,Q)) w) (Lab(H).whiskerLeft n) (l ≫ Res(ρ,B,Triv(G,Quo(G,V,B))) cV) hw
    ⟨en ≪≫ (α_ _ _ _).symm⟩
  obtain ⟨ε', hε'⟩ := hε.restrict (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
    (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor
  obtain ⟨i, ⟨i₁⟩, ⟨i₂⟩⟩ := hε'.exists_lift l b (by
    rw [← CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ)
      (A := B) (A' := Triv(G,Q)) cV, ← CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft
      (yonedaGrp.map ρ) (A := Triv(G,M)) (A' := Triv(G,Q)) w]
    exact e)
  rw [← CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ)
    (A := C) (A' := B) p₁] at i₁
  rw [← CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ)
    (A := C) (A' := Triv(G,M)) p₂] at i₂
  refine ⟨W, C, p₁, i, ⟨i₁⟩, fun c hc => ?_⟩
  -- the quotient of `W` is `M`
  let N := Quo(G,W,C)
  let j : N.val ⟶ M.val := stackActionQuotientSliceMap G W M C Triv(G,M) p₂ ≫ dM
  have hj : IsTorsorQuotientCoconeEvaluationId G W M C (p₂ ≫ 𝟙 _) j :=
    IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap G (A := C) (B := Triv(G,M)) p₂ hM
  obtain ⟨ej⟩ := quotientEvaluation_coconeIso G (A := C) c hc M _ j hj
  obtain ⟨e₃⟩ := restrictGroupHom_intertwine_map ρ C c Triv(G,M) (𝟙 _) p₂ j ⟨ej.symm⟩
  let L := stackActionQuotientSliceMap H E W A (C.restrictGroup (yonedaGrp.map ρ)) i
  let K := torsorQuotientCoconeDescentMap ρ W N C c
  have hK : IsTorsorQuotientCoconeEvaluationId H E N A (i ≫ Res(ρ,C,Triv(G,Quo(G,W,C))) c ≫ eqToHom (κ N)) (L ≫ K) :=
    IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap H (A := A)
      (B := C.restrictGroup (yonedaGrp.map ρ)) i
      ((IsTorsorQuotientCoconeEvaluation.iff_restrictGroup ρ W N C c _).mp
        (stackActionQuotientChangeGroupMap_isEvaluation G ρ W C c))
  have e₄ : Nonempty ((i ≫ Res(ρ,C,Triv(G,Quo(G,W,C))) c ≫ eqToHom (κ N)) ≫ Lab(H).whiskerLeft j ≅ cE) := by
    obtain ⟨i₃⟩ := restrictGroupHom_id_iso ρ Triv(G,M)
    obtain ⟨i₄⟩ := cancel_eqToHom (κ M) cE
    exact ⟨α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso i e₃ ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso i₂ _ ≪≫
      Bicategory.whiskerLeftIso b (Bicategory.whiskerRightIso i₃ _ ≪≫ λ_ _) ≪≫ i₄⟩
  obtain ⟨e₄⟩ := e₄
  have h₅ := IsTorsorQuotientCoconeEvaluationId.postcomp H (X := E) (Z := N) (W := M) j e₄ hK
  obtain ⟨t⟩ := ofSliceMap_iso_of_total (X := M) (Y := M) (h₅.existsIso H hE)
  obtain ⟨t'⟩ := ofSliceMap_comp_iso (X := M) (Y := N) (Z := M) (L ≫ K) j
  have h1 : (Ext(M,M) (𝟙 M.val)).left.IsFiberwiseEquiv :=
    StackOver.ofSliceMap_isFiberwiseEquiv _ _ _ _ _
      (fun U => inferInstanceAs (𝟭 (M.val.obj ⟨op U⟩)).IsEquivalence)
  exact StackInGroupoids.Hom.IsFiberwiseEquiv.of_comp_right hD
    (isFiberwiseEquiv_of_iso (t' ≪≫ t) h1)

end HodgeAtoms.Stack
