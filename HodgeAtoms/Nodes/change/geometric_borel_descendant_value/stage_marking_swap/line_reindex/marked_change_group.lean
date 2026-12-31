module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.quotient_change_group
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine.api
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.restrict_group.api
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.evaluation_restrict

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Tor" r:max => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- Restricting along the identity and transporting the trivial target changes neither side of an
equality between a restricted cocone and a given one. -/
private theorem restrictGroupHom_id_heq_of_heq {S : Scheme.{0}} {G H : Grp (Over S)} (ρ : H ⟶ G)
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (A₁ : CoherentGroupPresheafAction (yonedaGrp.obj H) F)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z).action)
    (c₁ : A₁.action ⟶ (trivialCoherentAction (yonedaGrp.obj H) Z).action)
    (h : HEq (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A)
      (A' := trivialCoherentAction (yonedaGrp.obj G) Z) c) c₁) :
    HEq (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A := A.restrictGroup (yonedaGrp.map (𝟙 G)))
        (A' := trivialCoherentAction (yonedaGrp.obj G) Z)
        (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 G)) (A := A)
          (A' := trivialCoherentAction (yonedaGrp.obj G) Z) c ≫
          eqToHom (congrArg CoherentGroupPresheafAction.action
            (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) Z))))
      (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 H)) (A := A₁)
          (A' := trivialCoherentAction (yonedaGrp.obj H) Z) c₁ ≫
          eqToHom (congrArg CoherentGroupPresheafAction.action
            (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 H)) Z))) := by
  have h₀ := (catStrongTrans_comp_eqToHom_heq _
    (congrArg CoherentGroupPresheafAction.action (trivialCoherentAction_restrictGroup
      (yonedaGrp.map (𝟙 G)) Z))).trans (restrictGroupHom_yonedaGrp_id_heq G c)
  have h₁ := (catStrongTrans_comp_eqToHom_heq _
    (congrArg CoherentGroupPresheafAction.action (trivialCoherentAction_restrictGroup
      (yonedaGrp.map (𝟙 H)) Z))).trans (restrictGroupHom_yonedaGrp_id_heq H c₁)
  exact (restrictGroupHom_heq_congr ρ
    (CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id G A) _ _ h₀).trans (h.trans h₁.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The curve-forgetting cocones of a torus and of a torus acting through it correspond under
restriction of the group, in the form in which evaluations along the identity use them. -/
private theorem forgetting_restrict_id_heq (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over Base)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (T' : Grp (Over Base)) (hT' : IsSplitTorusOver T') (ρ : T' ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    HEq (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A := (degreeStableMapCoherentAction Y T hT n β).restrictGroup (yonedaGrp.map (𝟙 T)))
        (A' := trivialCoherentAction (yonedaGrp.obj T) (prestableCurveStack n Base))
        (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 T))
          (A := degreeStableMapCoherentAction Y T hT n β)
          (A' := trivialCoherentAction (yonedaGrp.obj T) (prestableCurveStack n Base))
          (stableMapLabelledCurveForgetting Y T hT n β).choose ≫
          eqToHom (congrArg CoherentGroupPresheafAction.action
            (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 T))
              (prestableCurveStack n Base)))))
      (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 T'))
          (A := degreeStableMapCoherentAction Y T' hT' n β)
          (A' := trivialCoherentAction (yonedaGrp.obj T') (prestableCurveStack n Base))
          (stableMapLabelledCurveForgetting Y T' hT' n β).choose ≫
          eqToHom (congrArg CoherentGroupPresheafAction.action
            (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 T'))
              (prestableCurveStack n Base)))) := by
  exact restrictGroupHom_id_heq_of_heq ρ _ _ _ _
    (stableMapLabelledCurveForgetting_restrictGroup_heq Y T hT T' hT' ρ n β)

set_option backward.isDefEq.respectTransparency false in
/-- The marked cotangent line on the quotient by a torus acting through a homomorphism is the pullback,
along the change-of-group map, of the marked cotangent line on the original quotient. -/
theorem IsStableMapQuotientMarkedLine.changeGroup_carrier_iso (Y : SmoothProjectiveComplexVariety)
    {r s : ℕ} (hr : IsSplitTorusOver (Tor r)) (hs : IsSplitTorusOver (Tor s))
    [ModObj (Tor r).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (ρ : Tor s ⟶ Tor r) (i : Fin n) :
    let E₀ := stableMapEquivariantChowStack Y (Tor r) hr n β (𝟙 (Tor r))
    letI : ModObj (Tor s).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    let E₁ := stableMapEquivariantChowStack Y (Tor s) hs n β (𝟙 (Tor s))
    ∀ (hE : E₀.restrictGroup ρ = E₁)
      (q : E₀.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj (Tor r))
        (stackActionQuotientSliceStack (Tor r) E₀.stack E₀.action).val).action)
      (_ : IsTorsorQuotientCoconeEvaluationId (Tor r) E₀.stack
        (stackActionQuotientSliceStack (Tor r) E₀.stack E₀.action) E₀.action q (𝟙 _))
      (L₀ : StackFiniteLocallyFreeModule (stackActionQuotient (Tor r) E₀.stack E₀.action).X)
      (L₁ : StackFiniteLocallyFreeModule (stackActionQuotient (Tor s) E₁.stack E₁.action).X),
      IsStableMapQuotientMarkedLine Y (Tor r) hr n β (𝟙 (Tor r)) i L₀ →
      IsStableMapQuotientMarkedLine Y (Tor s) hs n β (𝟙 (Tor s)) i L₁ →
      Nonempty ((cast (congrArg (fun E : AffineEquivariantDMStack ℂ s =>
          StackFiniteLocallyFreeModule (stackActionQuotient (Tor s) E.stack E.action).X) hE.symm)
            L₁).carrier ≅
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientChangeGroupMap (Tor r) ρ E₀.stack E₀.action q).left L₀).carrier) := by
  intro E₀
  let : ModObj (Tor s).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  intro E₁ hE q hq L₀ L₁ hL₀ hL₁
  let := degreeStableMapProperty_isClosed Y n β
  obtain ⟨hG, hS, hB, d₀, j₀, b₀, C₀, hev₀, hj₀, ⟨e₀⟩, hrep₀, hl₀⟩ :=
    (isStableMapQuotientMarkedLine_iff Y (Tor r) hr n β (𝟙 (Tor r)) i L₀).mp hL₀
  obtain ⟨_, _, _, d₁, j₁, b₁, C₁, hev₁, hj₁, ⟨e₁⟩, hrep₁, hl₁⟩ :=
    (isStableMapQuotientMarkedLine_iff Y (Tor s) hs n β (𝟙 (Tor s)) i L₁).mp hL₁
  rw [IsTorsorQuotientCoconeEvaluation.iff_restrictGroup] at hev₀ hev₁
  have hc := forgetting_restrict_id_heq Y (Tor r) hr (Tor s) hs ρ n β
  exact HodgeAtoms.Stack.changeGroup_carrier_iso ρ E₀ E₁ hE q hq ⟨markedCurveStack n, hG, hS⟩
    ⟨prestableCurveStack n Base, hB⟩ rfl _ _ hc d₀ d₁ hev₀ hev₁ j₀ j₁ hj₀ hj₁ b₀ b₁
    ⟨e₀ ≪≫ (ρ_ d₀).symm⟩ ⟨e₁ ≪≫ (ρ_ d₁).symm⟩ C₀ C₁
    (isPrestableMarkedCotangentRepresentation_unique i hG hS hrep₀ hrep₁) L₀ L₁ hl₀ hl₁

end HodgeAtoms.Stack
