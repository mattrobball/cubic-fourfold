module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_ambient_independence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_point_equiv
import HodgeAtoms.Nodes.«def».qrr_flow.grr.closed_vertex
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" A "," B ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ}
  {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {Q : StackOver (Spec (.of ℂ))}
  {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}

/-- Transport the virtual class of a chosen node to a smoothing ambient of actual stabilization, identifying its map by the marked section on test schemes. -/
theorem qrrActualNodeClass {G : OneNodeCutGluing Y i₁ i₂ e x y g} {m : ℤ}
    {c : rationalChowGroup Q.X m} (h : G.IsNodeClass c)
    (s : β ≠ 0 ∨ 3 ≤ k) (w : StackOver.Hom Q M(Y,k+1,β)) (hw : Stack.IsClosedImmersion w.left)
    (point : ∀ {hM : IsDeligneMumford M(Y,k,β).X}
      (W : StableMapMarkedCotangentPresentation Y k β hM)
      (K : M(Y,k+1,β).X.toSchPseudofunctor ⟶ W.U.toSchPseudofunctor),
      QrrMarkedPointLaw Y k β s W K → ∀ (ν : StackInGroupoids.Hom Q.X W.U), G.IsNode W ν →
      ∀ T : Scheme.{0}, ∀ z : Q.X.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty (at(ν,T).obj z ≅ at(K,T).obj (at(w.left,T).obj z))) :
    let hM := stableMapDMRealization_dm Y k β
    let hC := stableMapDMRealization_dm Y (k+1) β
    let π := (actualStabilizationStableRange Y k β s).2.val.2.1
    ∀ (flat : IsFlatMorphismDMStacks π.left) (one : IsPureRelativeDimensionDMStacks π.left 1)
      (A : GWSmoothingAmbient π),
    let Z := StackOver.twoFibreProduct A.toTotal A.inc
    let hZ : IsSeparatedDMFiniteType Z := twoFibreProduct_dmFiniteType A.nodesDM A.totalDM hC A.inc A.toTotal
    ∃ (hQ : IsSeparatedDMFiniteType Q) (u : StackOver.Hom Q Z)
      (_ : Cell(Q.X,M(Y,k+1,β).X;u.left.vcomp (StackOver.twoFibreProductFst A.toTotal A.inc).left,w.left))
      (flat' : IsFlatMorphismDMStacks u.left) (zero : IsPureRelativeDimensionDMStacks u.left 0)
      (d : ℤ) (hd : d + (1 : ℕ) - (2 : ℕ) + (0 : ℕ) = m),
      c = rationalChowReindex hd (rationalChowFlatPullback hQ hZ u flat' 0 zero _
        (refinedGysin A.nodesDM A.totalDM hC A.inc A.toTotal 2 A.regular _
          (rationalChowFlatPullback hC hM π flat 1 one d (virtualFundamentalClass Y k β d)))) := by
  intro hM hC π flat one A Z hZ
  obtain ⟨hM', hQ, U', ν', hν', hC', π', hπ', flat', one', A', u', ⟨hu'⟩, uf, u₀, d, hd, hc⟩ := h.exists_data
  obtain ⟨eC,hφ,he,hk⟩ := qrrMarkedPointEquiv Y k β s U'
  let φ := eC.left
  have hcell : Cell(M(Y,k+1,β).X,M(Y,k,β).X;eC.left.vcomp π'.left,π.left) := by
    rw [hπ']
    exact he
  obtain ⟨At, q, qe, ⟨c₃⟩, qf, q₀, qE⟩ := exists_transported_ambient hC hC' eC hφ hcell A'
    (d + ((1 : ℕ) : ℤ))
  obtain ⟨hZt, t, tp, te, ⟨tι⟩, tG⟩ := gwSmoothingAmbient_refinedGysin_independent hC hM A At hZ
  have te' := (StackInGroupoids.Hom.isFiberwiseEquiv_iff t.left).2 te
  obtain ⟨-, tf, t₀⟩ := equiv_isProper_flat_pureDimensionZero hZ hZt t te'
  let hZ' := twoFibreProduct_dmFiniteType A'.nodesDM A'.totalDM hC' A'.inc A'.toTotal
  obtain ⟨u₁, ⟨c₁⟩, u₁f, u₁₀, H₁⟩ := exists_flat_lift_of_equiv hQ hZt hZ' q qe qf q₀ u' uf u₀
  obtain ⟨u, ⟨c₂⟩, u₂f, u₂₀, H₂⟩ := exists_flat_lift_of_equiv hQ hZ hZt t te' tf t₀ u₁ u₁f u₁₀
  refine ⟨hQ, u, ?_, u₂f, u₂₀, d, hd, ?_⟩
  · let fA := (StackOver.twoFibreProductFst A.toTotal A.inc).left
    let fT := (StackOver.twoFibreProductFst At.toTotal At.inc).left
    let fA' := (StackOver.twoFibreProductFst A'.toTotal A'.inc).left
    have comp : Cell(Q.X,U'.U;(u.left.vcomp fA).vcomp φ,ν') := by
      exact ⟨Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u.left tι.symm ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) u.left t.left fT).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c₂ fT) φ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) u₁.left fT φ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u₁.left c₃.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) u₁.left q.left fA').symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c₁ fA' ≪≫ hu'⟩
    refine qrrStableClosedIso Y (k+1) β w.left hw (Z := M(Y,k+1,β)) hC.1 hC.2.1 _ _ ?_
    intro T z
    have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hφ T
    let a := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comp.some ⟨op T⟩)).app z
    obtain ⟨b⟩ := point U' φ hk ν' hν' T z
    exact ⟨at(eC.left,T).preimageIso (a ≪≫ b)⟩
  · let v := virtualFundamentalClass Y k β d
    let a := rationalChowFlatPullback hC hM π flat 1 one d v
    let a' := rationalChowFlatPullback hC' hM π' flat' 1 one' d v
    have h₃ := H₁ _ _ _ (qE a' a fun f z =>
      flatPullback_comp_of_cell hC hC' hM eC π' π f flat' flat 0 1 1 z one' one hcell rfl d _ rfl v a' HEq.rfl)
    have h₄ := rationalChowFlatPullback_comp_pushforward_of_isEquivalence hZ hZt t te tp tf t₀ _
      (refinedGysin A.nodesDM A.totalDM hC A.inc A.toTotal 2 A.regular _ a)
    have h₅ := H₂ _ _ (refinedGysin A.nodesDM A.totalDM hC A.inc A.toTotal 2 A.regular _ a)
      ((heq_of_eq (congrArg _ (tG _ a).symm)).trans ((rationalChowReindex_heq _ _).symm.trans (heq_of_eq h₄)))
    rw [hc]
    exact eq_of_heq ((rationalChowReindex_heq _ _).trans ((h₅.trans h₃).symm.trans (rationalChowReindex_heq _ _).symm))

end HodgeAtoms
