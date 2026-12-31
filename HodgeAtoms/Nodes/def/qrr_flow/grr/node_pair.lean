module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut

import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_images
import HodgeAtoms.Nodes.«def».qrr_flow.grr.connected_degree
import HodgeAtoms.Nodes.«def».qrr_flow.grr.represented_family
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

/-- A connected family of nodes selects a unique represented pair of degrees by the two ambient branch images. -/
theorem qrrNodePair {F A : SmoothProjectiveComplexVariety}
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
    {T : Scheme.{0}} [ConnectedSpace T] (w : obj(D.nodes,T)) :
    let v := app(StackOver.twoFibreProductSnd D.post D.node,T).obj w
    ∃! i : S, app(a i,T).essImage (app(D.left,T).obj v) ∧
      app(b i,T).essImage (app(D.right,T).obj v) := by
  intro v
  obtain ⟨x,y,hxy,hx,hy,hs,hl,hr⟩ := qrrNodeImages D w
  have hmem : (x,y) ∈ S := by
    apply (hS (x,y)).mpr
    refine ⟨hxy,hx,hy,hs,?_⟩
    obtain ⟨f,hf⟩ := qrrFlowGRRPostcomp_exists F A j (I.card+1) x
    obtain ⟨g,hg⟩ := qrrFlowGRRPostcomp_exists F A j (Iᶜ.card+2) y
    subst d₁ d₂
    obtain ⟨u,-⟩ := hl f hf
    obtain ⟨t,-⟩ := hr g hg
    exact ⟨(qrrRepresentedFamily t).1,(qrrRepresentedFamily u).2,(qrrRepresentedFamily t).2⟩
  let i : S := ⟨(x,y),hmem⟩
  have l := hl (a i) (ha i)
  have r := hr (b i) (hb i)
  refine ⟨i,⟨l,r⟩,?_⟩
  rintro k ⟨⟨u,⟨e⟩⟩,⟨t,⟨d⟩⟩⟩
  obtain ⟨u',⟨e'⟩⟩ := l
  obtain ⟨t',⟨d'⟩⟩ := r
  exact Subtype.ext (Prod.ext (qrrPostcompDegree (ha k) (ha i) u u' (e ≪≫ e'.symm))
    (qrrPostcompDegree (hb k) (hb i) t t' (d ≪≫ d'.symm)))

end HodgeAtoms
