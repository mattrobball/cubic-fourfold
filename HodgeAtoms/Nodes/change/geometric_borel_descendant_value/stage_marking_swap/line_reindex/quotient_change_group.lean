module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.quotient_intertwine
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.intertwine
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.change_group.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.«def».api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientEvaluation_coconeIso
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.coherent_slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.slice_comparison_unique
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

open Bicategory

namespace HodgeAtoms.Stack

universe w₁ v₁ u₁ v u

/-- Transport of the target along an equality of pseudofunctors does not change a transformation
of pseudofunctors with values in categories. -/
theorem catStrongTrans_comp_eqToHom_heq {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G G' : B ⥤ᵖ Cat.{v, u}} (α : F ⟶ G) (h : G = G') : HEq (α ≫ eqToHom h) α := by
  subst h
  refine heq_of_eq (strongTrans_ext_heq (fun _ => rfl)
    (fun f => heq_of_eq (Iso.ext (Cat.Hom₂.ext ?_))))
  ext x
  change 𝟙 _ ≫ (α.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp

/-- Equal cocones for equal actions stay equal after restriction of the group. -/
theorem restrictGroupHom_heq_congr {S : Scheme.{u}} {G H : Grp (Over S)} (ρ : H ⟶ G)
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A A' : CoherentGroupPresheafAction (yonedaGrp.obj G) F} (hA : A = A')
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z).action)
    (c' : A'.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z).action) (hc : HEq c c') :
    HEq (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A)
        (A' := trivialCoherentAction (yonedaGrp.obj G) Z) c)
      (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A')
        (A' := trivialCoherentAction (yonedaGrp.obj G) Z) c') := by
  subst hA
  obtain rfl := eq_of_heq hc
  exact HEq.rfl

/-- If the restriction of a cocone along `ρ` is the cocone `c'`, then the change-of-group map followed
by the descent of the first cocone is the descent of `c'`. -/
theorem IsTorsorQuotientCoconeEvaluationId.changeGroup_iso {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) {X Z : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (q : A.action ⟶
      (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G X A).val).action)
    (hq : IsTorsorQuotientCoconeEvaluationId G X (stackActionQuotientSliceStack G X A) A q (𝟙 _))
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val)
    (hd : IsTorsorQuotientCoconeEvaluationId G X Z A c d)
    (c' : (A.restrictGroup (yonedaGrp.map ρ)).action ⟶
      (trivialCoherentAction (yonedaGrp.obj H) Z.val).action)
    (d' : (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).1 ⟶ Z.val)
    (hd' : IsTorsorQuotientCoconeEvaluationId H X Z (A.restrictGroup (yonedaGrp.map ρ)) c' d')
    (hc : HEq (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A)
      (A' := trivialCoherentAction (yonedaGrp.obj G) Z.val) c) c') :
    Nonempty (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack G X A) A q ≫ d ≅
      d') := by
  obtain ⟨i⟩ := quotientEvaluation_coconeIso G q hq Z c d hd
  have hp := torsorQuotientCoconeDescentMap_isEvaluation ρ X (stackActionQuotientSliceStack G X A) A q
  rw [IsTorsorQuotientCoconeEvaluation.iff_restrictGroup] at hp
  obtain ⟨m⟩ := restrictGroupHom_intertwine_map ρ A q A c (𝟙 _) d ⟨λ_ c ≪≫ i.symm⟩
  have hid : Nonempty (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
      (A := A) (A' := A) (𝟙 _) ≅ 𝟙 _) := by
    rw [CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft]
    exact ⟨Pseudofunctor.whiskerLeftId _ A.action⟩
  obtain ⟨l⟩ := hid
  have he := eq_of_heq ((catStrongTrans_comp_eqToHom_heq
    (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A)
      (A' := trivialCoherentAction (yonedaGrp.obj G) Z.val) c)
    (congrArg CoherentGroupPresheafAction.action
      (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) Z.val))).trans hc)
  have h₂ := IsTorsorQuotientCoconeEvaluationId.postcomp H d
    (m ≪≫ whiskerRightIso l _ ≪≫ λ_ _ ≪≫ eqToIso he) hp
  obtain ⟨ε, hε⟩ := h₂.existsIso H hd'
  exact ⟨strongTransIsoOfCoGrothendieckMapIsoPublic ε hε⟩

/-- A triangle of maps on slices extends to the stacks of all schemes. -/
theorem exists_iso_sliceExtensionMap_triangle {S : Scheme.{0}}
    {Q P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {Z : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {j : Q ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)}
    {i : P ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension P)}
    (hj : IsSliceInclusion.{1, 0, 0, 1} Q j) (hi : IsSliceInclusion.{1, 0, 0, 1} P i)
    (α : Q ⟶ P) (b : sliceExtension P ⟶ Z) (b' : sliceExtension Q ⟶ Z)
    (d : P ⟶ (Over.forget S).op.toPseudofunctor.comp Z)
    (d' : Q ⟶ (Over.forget S).op.toPseudofunctor.comp Z)
    (hb : Nonempty (i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft b ≅ d))
    (hb' : Nonempty (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft b' ≅ d'))
    (hα : Nonempty (α ≫ d ≅ d')) :
    Nonempty (sliceExtensionMap α ≫ b ≅ b') := by
  obtain ⟨e⟩ := hb
  obtain ⟨e'⟩ := hb'
  obtain ⟨h⟩ := hα
  obtain ⟨a⟩ := IsCoherentSliceComparison.nonempty_sliceInclusion_iso hj hi α
    (sliceExtensionMap α) (sliceMap_isCoherentSliceComparison α)
  let abs := (Over.forget S).op.toPseudofunctor
  exact ⟨strongTransIsoOfSliceRestriction hj
    (whiskerLeftIso j (abs.whiskerLeftComp (sliceExtensionMap α) b) ≪≫
      (associator j (abs.whiskerLeft (sliceExtensionMap α)) (abs.whiskerLeft b)).symm ≪≫
      whiskerRightIso a (abs.whiskerLeft b) ≪≫ associator α i (abs.whiskerLeft b) ≪≫
      whiskerLeftIso α e ≪≫ h ≪≫ e'.symm)⟩

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Tor" r:max => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- Two bundles pulled back from isomorphic bundles along descended cocones correspond under the
change-of-group map when the cocones correspond under restriction of the group. -/
theorem changeGroup_carrier_iso {r s : ℕ} (ρ : Tor s ⟶ Tor r)
    (E₀ : AffineEquivariantDMStack ℂ r) (E₁ : AffineEquivariantDMStack ℂ s)
    (hE : E₀.restrictGroup ρ = E₁)
    (q : E₀.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj (Tor r))
      (stackActionQuotientSliceStack (Tor r) E₀.stack E₀.action).val).action)
    (hq : IsTorsorQuotientCoconeEvaluationId (Tor r) E₀.stack
      (stackActionQuotientSliceStack (Tor r) E₀.stack E₀.action) E₀.action q (𝟙 _))
    (M : StackInGroupoids.{0}) (Z : FppfSliceStack Base)
    (hZ : Z.val = (Over.forget Base).op.toPseudofunctor.comp M.toSchPseudofunctor)
    (c₀ : E₀.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj (Tor r)) Z.val).action)
    (c₁ : E₁.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj (Tor s)) Z.val).action)
    (hc : HEq (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := E₀.action)
      (A' := trivialCoherentAction (yonedaGrp.obj (Tor r)) Z.val) c₀) c₁)
    (d₀ : (stackActionQuotientSlicePresentation (Tor r) E₀.stack E₀.action).1 ⟶ Z.val)
    (d₁ : (stackActionQuotientSlicePresentation (Tor s) E₁.stack E₁.action).1 ⟶ Z.val)
    (hd₀ : IsTorsorQuotientCoconeEvaluationId (Tor r) E₀.stack Z E₀.action c₀ d₀)
    (hd₁ : IsTorsorQuotientCoconeEvaluationId (Tor s) E₁.stack Z E₁.action c₁ d₁)
    (j₀ : (stackActionQuotientSlicePresentation (Tor r) E₀.stack E₀.action).1 ⟶
      (Over.forget Base).op.toPseudofunctor.comp
        (stackActionQuotient (Tor r) E₀.stack E₀.action).X.toSchPseudofunctor)
    (j₁ : (stackActionQuotientSlicePresentation (Tor s) E₁.stack E₁.action).1 ⟶
      (Over.forget Base).op.toPseudofunctor.comp
        (stackActionQuotient (Tor s) E₁.stack E₁.action).X.toSchPseudofunctor)
    (hj₀ : IsSliceInclusion.{1, 0, 0, 1} _ j₀) (hj₁ : IsSliceInclusion.{1, 0, 0, 1} _ j₁)
    (b₀ : (stackActionQuotient (Tor r) E₀.stack E₀.action).X.toSchPseudofunctor ⟶
      M.toSchPseudofunctor)
    (b₁ : (stackActionQuotient (Tor s) E₁.stack E₁.action).X.toSchPseudofunctor ⟶
      M.toSchPseudofunctor)
    (hb₀ : Nonempty (j₀ ≫ (Over.forget Base).op.toPseudofunctor.whiskerLeft b₀ ≅ d₀ ≫ eqToHom hZ))
    (hb₁ : Nonempty (j₁ ≫ (Over.forget Base).op.toPseudofunctor.whiskerLeft b₁ ≅ d₁ ≫ eqToHom hZ))
    (C₀ C₁ : StackFiniteLocallyFreeModule M) (hC : Nonempty (C₀.carrier ≅ C₁.carrier))
    (L₀ : StackFiniteLocallyFreeModule (stackActionQuotient (Tor r) E₀.stack E₀.action).X)
    (L₁ : StackFiniteLocallyFreeModule (stackActionQuotient (Tor s) E₁.stack E₁.action).X)
    (hL₀ : Nonempty (L₀.carrier ≅ (stackFiniteLocallyFree_pullback
      (Z := (stackActionQuotient (Tor r) E₀.stack E₀.action).X) (Y := M) b₀ C₀).carrier))
    (hL₁ : Nonempty (L₁.carrier ≅ (stackFiniteLocallyFree_pullback
      (Z := (stackActionQuotient (Tor s) E₁.stack E₁.action).X) (Y := M) b₁ C₁).carrier)) :
    Nonempty ((cast (congrArg (fun E : AffineEquivariantDMStack ℂ s =>
        StackFiniteLocallyFreeModule (stackActionQuotient (Tor s) E.stack E.action).X) hE.symm)
          L₁).carrier ≅
      (stackFiniteLocallyFree_pullback
        (stackActionQuotientChangeGroupMap (Tor r) ρ E₀.stack E₀.action q).left L₀).carrier) := by
  subst hE
  obtain ⟨Z, hZp⟩ := Z
  dsimp only at hZ
  subst hZ
  let δ := torsorQuotientCoconeDescentMap ρ E₀.stack
    (stackActionQuotientSliceStack (Tor r) E₀.stack E₀.action) E₀.action q
  have hδ : Nonempty (δ ≫ d₀ ≅ d₁) :=
    IsTorsorQuotientCoconeEvaluationId.changeGroup_iso ρ E₀.action q hq c₀ d₀ hd₀ c₁ d₁ hd₁ hc
  have hb₀' := hb₀.map (fun e => e ≪≫ ρ_ d₀)
  have hb₁' := hb₁.map (fun e => e ≪≫ ρ_ d₁)
  obtain ⟨t⟩ := exists_iso_sliceExtensionMap_triangle hj₁ hj₀ δ b₀ b₁ d₀ d₁ hb₀' hb₁' hδ
  have hleft : (stackActionQuotientChangeGroupMap (Tor r) ρ E₀.stack E₀.action q).left =
      sliceExtensionMap δ := by
    rw [stackActionQuotientChangeGroupMap_eq]
    exact StackOver.ofSliceMap_left _ _ _ _ _
  rw [hleft]
  let W₀ := (stackActionQuotient (Tor r) E₀.stack E₀.action).X
  let W₁ := (stackActionQuotient (Tor s) (E₀.restrictGroup ρ).stack (E₀.restrictGroup ρ).action).X
  obtain ⟨m⟩ := pullback_carrier_iso_of_modification (X := W₁) (Y := M) t C₀
  obtain ⟨g⟩ := hC
  obtain ⟨l₀⟩ := hL₀
  obtain ⟨l₁⟩ := hL₁
  exact ⟨l₁ ≪≫ stackFiniteLocallyFree_pullbackCarrierIso (W := W₁) (Z := M) b₁ g.symm ≪≫ m ≪≫
    (stackFiniteLocallyFree_pullbackCompIso (W := W₁) (Z := W₀) (Y := M) _ b₀ C₀).symm ≪≫
    stackFiniteLocallyFree_pullbackCarrierIso (W := W₁) (Z := W₀) _ l₀.symm⟩

end HodgeAtoms.Stack
