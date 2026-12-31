module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut

import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_images
import HodgeAtoms.Nodes.«def».qrr_flow.grr.connected_degree
import HodgeAtoms.Nodes.«def».qrr_flow.grr.represented_family
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_closed
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_pair
import HodgeAtoms.Nodes.«def».qrr_flow.grr.partition_integral
import HodgeAtoms.Nodes.«def».qrr_flow.grr.clopen_total
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_lift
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

set_option quotPrecheck false in
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The closed cut maps form a clopen partition and their pushforwards reconstruct every Chow class. -/
theorem qrrCutTotal {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} [AlgebraicGeometry.IsClosedImmersion j.left] {n : ℕ} (β : H₂(F))
    {stable : β ≠ 0 ∨ 3 ≤ n + 1} (I : Finset (Fin n))
    {d₁ d₂ : H₂(A)} (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    (S : Finset (H₂(F) × H₂(F)))
    (hS : ∀ x, x ∈ S ↔ x.1 + x.2 = β ∧ pf(j,x.1) = d₁ ∧ pf(j,x.2) = d₂ ∧
      (x.1 ≠ 0 ∨ 3 ≤ I.card + 1) ∧ (x.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2) ∧
      (∃ c, x.1 ∈ representedStableMapHomologyClasses F.over c) ∧
      (∃ c, x.2 ∈ representedStableMapHomologyClasses F.over c))
    (a : ∀ i : S, StackOver.Hom M(F,I.card+1,i.val.1) M(A,I.card+1,d₁))
    (b : ∀ i : S, StackOver.Hom M(F,Iᶜ.card+2,i.val.2) M(A,Iᶜ.card+2,d₂))
    (ha : ∀ i, QrrFlowGRRPostcomp j (a i)) (hb : ∀ i, QrrFlowGRRPostcomp j (b i))
    {e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (n+1)}
    (C : ∀ i : S, OneNodeCut F i.val.1 i.val.2 β (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) e)
    (z : ∀ i, StackOver.Hom (C i).stack D.nodes)
    (L : ∀ i, Nonempty (Cell((C i).stack.X,M(A,I.card+1,d₁).X;
        (z i).left.vcomp ((StackOver.twoFibreProductSnd D.post D.node).left.vcomp D.left.left),
        (C i).first.left.vcomp (a i).left)))
    (R : ∀ i, Nonempty (Cell((C i).stack.X,M(A,Iᶜ.card+2,d₂).X;
        (z i).left.vcomp ((StackOver.twoFibreProductSnd D.post D.node).left.vcomp D.right.left),
        (C i).second.left.vcomp (b i).left))) :
    ∃ (hf : ∀ i, IsFlatMorphismDMStacks (z i).left)
      (hd : ∀ i, IsPureRelativeDimensionDMStacks (z i).left 0), ∀ u : CH[D.nodes],
      u = ∑ i : S, qrrFlowGRRPush (C i).stack_dm D.nodes_dm (z i) (qrrCutProper D (C i) (z i))
        (qrrFlowGRRPull (C i).stack_dm D.nodes_dm (z i) (hf i) 0 (hd i) u) := by
  let l := fun i => Classical.choice (L i)
  let r := fun i => Classical.choice (R i)
  have hc := fun i => qrrCutClosed D (C i) (ha i) (hb i) (z i) (l i) (r i)
  suffices h : ∀ T : Scheme.{0}, ConnectedSpace T → ∀ w : obj(D.nodes,T),
      ∃! i, app(z i,T).essImage w by
    obtain ⟨hf,part⟩ := qrrPartitionIntegral (fun i => (C i).stack) z hc h
    exact ⟨fun i => (hf i).1,fun i => (hf i).2,qrrClopenTotal D.nodes_dm
      (fun i => (C i).stack) (fun i => (C i).stack_dm) z (fun i => qrrCutProper D (C i) (z i))
      (fun i => (hf i).1) (fun i => (hf i).2) part⟩
  intro T hT w
  let s := StackOver.twoFibreProductSnd D.post D.node
  obtain ⟨i,⟨⟨x,⟨g⟩⟩,⟨y,⟨k⟩⟩⟩,hi⟩ := qrrNodePair β I D S hS a b ha hb w
  refine ⟨i, qrrCutImage D (C i) (z i) (l i) (r i) T w x y
    (qrrLiftMatched D (ha i) (hb i) (app(s,T).obj w) g k) ⟨g⟩ ⟨k⟩, ?_⟩
  rintro t ⟨v,⟨m⟩⟩
  apply hi t
  exact ⟨⟨app((C t).first,T).obj v,
    ⟨((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (l t) ⟨op T⟩)).app v).symm ≪≫
      app(D.left,T).mapIso (app(s,T).mapIso m)⟩⟩,
    ⟨app((C t).second,T).obj v,
    ⟨((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (r t) ⟨op T⟩)).app v).symm ≪≫
      app(D.right,T).mapIso (app(s,T).mapIso m)⟩⟩⟩

end HodgeAtoms
