module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_match
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_line
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_marks
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_section
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_regular
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_evaluation
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_two_fibre_product_fst_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

/-- The nodes of one splitting type in the universal curve are cut out as described by a node
datum, when the ambient variety is a projective space. -/
theorem qrrFlowGRRNodeDatum_nonempty (F A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hA : Nonempty (A.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (m+1)) (Spec (CommRingCat.of ℂ)))))
    (j : F.over ⟶ A.over) [IsClosedImmersion j.left] (n : ℕ) (β : H₂(F))
    (stable : β ≠ 0 ∨ 3 ≤ n + 1) (I : Finset (Fin n))
    (d₁ d₂ : H₂(A)) (hd : d₁ + d₂ = pf(j,β)) (h₁ : d₁ ≠ 0 ∨ 3 ≤ I.card + 1)
    (h₂ : d₂ ≠ 0 ∨ 3 ≤ Iᶜ.card + 2) :
    Nonempty (QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) := by
  obtain ⟨U,hU,hUp,x,y,hu,_⟩ := qrrFlowGRRNodeMatch A (I.card+1) (Iᶜ.card+2) d₁ d₂
    (Fin.last I.card) 0
  obtain ⟨W,hW,hWp,X,Y,hw,hxy⟩ := qrrFlowGRRNodeMatch A (I.card+2) (Iᶜ.card+2) d₁ d₂
    (Fin.last (I.card+1)) 0
  obtain ⟨e,e₀,el,er⟩ := qrrFlowGRRWideMarks I
  obtain ⟨p,_,⟨G⟩⟩ := oneNode_cutMap A d₁ d₂ (d₁+d₂) rfl (Fin.last (I.card+1)) 0 e
    hW hWp (stableMapDMRealization_dm A (n+2) (d₁+d₂)) X Y hxy
  obtain ⟨s,σ,hs,hσ⟩ := forgettingMarkedSection_exists A (I.card+1) d₁ h₁ (Fin.last I.card)
  let S : ForgettingMarkedSection A (I.card+1) d₁ h₁ (Fin.last I.card) := ⟨σ,s,hs,hσ⟩
  obtain ⟨t,tx,ty⟩ := qrrFlowGRRNodeSection A n I d₁ d₂ U x y hu W X Y hw h₁ S
  let i : StackOver.Hom U M(A,n+2,d₁+d₂) :=
    show U.toOver ⟶ M(A,n+2,d₁+d₂).toOver from t ≫ p
  have hi := qrrFlowGRRNodeRegular A n I d₁ d₂ m hA h₂ U hU x y hu W X Y hw e e₀ el er
    p G h₁ S t tx ty
  have hp : ∃ f : StackOver.Hom M(F,n+2,β) M(A,n+2,d₁+d₂), QrrFlowGRRPostcomp j f := by
    rw [hd]
    exact qrrFlowGRRPostcomp_exists F A j (n+2) β
  obtain ⟨f,hf⟩ := hp
  obtain ⟨v,hv⟩ := qrrFlowGRRNodeEvaluation F A j n β I d₁ d₂ U x W X Y e e₀ p G h₁ S t tx
    i ⟨Iso.refl _⟩ f hf
  obtain ⟨L,hL⟩ := qrrFlowGRRCotangentExists A (I.card+1) d₁ (Fin.last I.card)
  obtain ⟨R,hR⟩ := qrrFlowGRRCotangentExists A (Iᶜ.card+2) d₂ 0
  refine ⟨⟨U,hU,x,y,hu,W,X,Y,hw,e,e₀,el,er,p,G,h₁,S,t,tx,ty,i,⟨Iso.refl _⟩,hi,
    f,hf,v,hv,L,hL,R,hR,?_⟩⟩
  let hM := stableMapDMRealization_dm F (n+2) β
  let hN := stableMapDMRealization_dm F (n+1) β
  let hB := stableMapDMRealization_dm A (n+2) (d₁+d₂)
  let hZ := twoFibreProduct_dmFiniteType hU hB hM i f
  exact dmStackProperComposition hZ hM hN (StackOver.twoFibreProductFst f i)
    (actualStabilizationStableRange F (n+1) β stable).2.val.2.1
    (dmStacks_twoFibreProductFst_isProper hM hB hU f i hZ (properDMStack_hom_isProper hU hB hUp i))
    (properDMStack_hom_isProper hM hN (stableMapDMRealization_properties.{0} F (n+2) β).2.2.2.2.2 _)

end HodgeAtoms
