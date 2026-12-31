module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut

import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_glued
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_to_nodes
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_ambient
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_total
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_lift
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_marks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.boundary_exists.api
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

/-- The nodes of one ambient splitting type of the stable maps to `F` are the disjoint union, over the
splittings of the class above it, of the stable maps cut at a node. -/
theorem qrrFlowGRRNodeCuts_exist (F A : SmoothProjectiveComplexVariety)
    (j : F.over ⟶ A.over) [IsClosedImmersion j.left] (n : ℕ) (β : H₂(F))
    (stable : β ≠ 0 ∨ 3 ≤ n + 1) (I : Finset (Fin n))
    (d₁ d₂ : H₂(A)) (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    (S : Finset (H₂(F) × H₂(F)))
    (hS : ∀ x, x ∈ S ↔ x.1 + x.2 = β ∧ pf(j,x.1) = d₁ ∧ pf(j,x.2) = d₂ ∧
      (x.1 ≠ 0 ∨ 3 ≤ I.card + 1) ∧ (x.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2) ∧
      (∃ c, x.1 ∈ representedStableMapHomologyClasses F.over c) ∧
      (∃ c, x.2 ∈ representedStableMapHomologyClasses F.over c)) :
    ∃ K : ∀ x : S, QrrFlowGRRNodeCut D x.1.1 x.1.2, ∀ z : CH[D.nodes],
      z = ∑ x : S, qrrFlowGRRPush (K x).cut.stack_dm D.nodes_dm (K x).toNodes (K x).proper
        (qrrFlowGRRPull (K x).cut.stack_dm D.nodes_dm (K x).toNodes (K x).flat 0 (K x).pure z) := by
  obtain ⟨e,el,er⟩ := qrrFlowGRRBoundaryMarks I
  have h := fun i : S => (hS i.val).mp i.property
  let C := fun i : S => Classical.choice (oneNodeCut_exists F i.val.1 i.val.2 β (h i).1
    (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) e)
  have hl := fun i : S => (h i).2.2.2.1
  choose a b s ha hb lifts using fun i : S =>
    qrrCutToNodes D (C i) (h i).1 (hl i) (h i).2.1 (h i).2.2.1
  choose z G L R using lifts
  obtain ⟨hf,hd,total⟩ := qrrCutTotal β I D S hS a b ha hb C z L R
  let wide := fun i => Classical.choice (G i)
  exact ⟨fun i => ⟨e,el,er,C i,z i,hf i,hd i,qrrCutProper D (C i) (z i),hl i,s i,wide i,
    qrrCutGlued D (C i) el er (s i) (z i) (wide i),a i,ha i,b i,hb i,L i,R i,
    qrrCutValue D (C i) (hb i) (z i) (R i)⟩, total⟩

end HodgeAtoms
