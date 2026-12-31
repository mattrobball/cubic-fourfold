module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut

import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_images
import HodgeAtoms.Nodes.«def».qrr_flow.grr.connected_degree
import HodgeAtoms.Nodes.«def».qrr_flow.grr.represented_family
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
public section

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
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

set_option quotPrecheck false
local notation "obj(" X "," T ")" => (StackOver.X X).toSchPseudofunctor.obj ⟨op T⟩
local notation "app(" f "," T ")" => (Pseudofunctor.StrongTrans.app (Over.Hom.left f) ⟨op T⟩).toFunctor

/-- A nonempty cut forces the total ambient degree to be the pushforward of the given degree and the ambient family after forgetting to be in the stable range. -/
theorem qrrCutRange {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} [AlgebraicGeometry.IsClosedImmersion j.left] {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    {D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂}
    {x₁ x₂ : H₂(F)} (K : QrrFlowGRRNodeCut D x₁ x₂) (z : StackPoints K.cut.stack.X) :
    pf(j,β) = d₁+d₂ ∧ (d₁+d₂ ≠ 0 ∨ 3 ≤ n+1) := by
  obtain ⟨a,_⟩ := StackPoints.exists_rep z
  obtain ⟨hs,hn⟩ := isSpecOfField_subsingleton a.isSpecOfField
  obtain ⟨x,y,hxy,hx,hy,_⟩ := qrrNodeImages D (app(K.toNodes,a.S).obj a.x)
  have h : pf(j,β) = d₁+d₂ := by rw [← hxy,map_add,hx,hy]
  refine ⟨h,?_⟩
  obtain ⟨f,_⟩ := qrrFlowGRRPostcomp_exists F A j (n+1) β
  rw [← h]
  exact (qrrRepresentedFamily (app(f,a.S).obj (app(K.cut.p,a.S).obj a.x))).1

end HodgeAtoms
