module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_actual_class
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.ambient_node_open
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
import HodgeAtoms.Nodes.«def».qrr_flow.grr.actual_chart.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.nodal_center
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack QRR
open scoped Classical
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

/-- In a Cartesian square of universal curves over a projective ambient target the chosen splitting is open in the nodal centre computing the virtual class of the cut. -/
theorem qrrActualAmbient {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} [AlgebraicGeometry.IsClosedImmersion j.left] {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    {D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂}
    {m : ℕ} (hA : Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m+1)) S₀)))
    (s : d₁+d₂ ≠ 0 ∨ 3 ≤ n+1)
    (b : StackOver.Hom M(F,n+1,β) M(A,n+1,d₁+d₂))
    (sq : IsTwoCartesian D.post.left (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left
      (actualStabilizationStableRange A (n+1) (d₁+d₂) s).2.val.2.1.left b.left)
    {x₁ x₂ : H₂(F)} (hx : x₁ + x₂ = β) (K : QrrFlowGRRNodeCut D x₁ x₂) :
    let w := show K.cut.stack.toOver ⟶ M(F,n+2,β).toOver from
      K.toNodes ≫ StackOver.twoFibreProductFst D.post D.node
    let hM := stableMapDMRealization_dm F (n+1) β
    let hC := stableMapDMRealization_dm F (n+2) β
    let π := (actualStabilizationStableRange F (n+1) β stable).2.val.2.1
    ∀ (flat : IsFlatMorphismDMStacks π.left) (one : IsPureRelativeDimensionDMStacks π.left 1),
    let ht := stableMapDMRealization_dm A (n+2) (d₁+d₂)
    ∃ (N : StackOver S₀) (hn : IsSeparatedDMFiniteType N)
      (i : StackOver.Hom N M(A,n+2,d₁+d₂)) (reg : IsStackRegularClosedImmersionOfCodimension 2 i.left)
      (σ : StackOver.Hom D.U N) (_ : Cell(D.U.X,M(A,n+2,d₁+d₂).X;σ.left.vcomp i.left,D.node.left))
      (_ : representableOpenImmersion N.X.toSchPseudofunctor D.U.X.toSchPseudofunctor σ.left),
    let Z := StackOver.twoFibreProduct D.post i
    let hZ : IsSeparatedDMFiniteType Z := twoFibreProduct_dmFiniteType hn ht hC i D.post
    ∃ (hQ : IsSeparatedDMFiniteType K.cut.stack) (u : StackOver.Hom K.cut.stack Z)
      (_ : Cell(K.cut.stack.X,M(F,n+2,β).X;u.left.vcomp (StackOver.twoFibreProductFst D.post i).left,w.left))
      (flat' : IsFlatMorphismDMStacks u.left) (zero : IsPureRelativeDimensionDMStacks u.left 0)
      (d : ℤ) (hd : d + (1 : ℕ) - (2 : ℕ) + (0 : ℕ) = OneNodeCut.dim F x₁ x₂ (I.card+1) (Iᶜ.card+2)),
      K.cut.splitClass = rationalChowReindex hd (rationalChowFlatPullback hQ hZ u flat' 0 zero _
        (refinedGysin hn ht hC i D.post 2 reg _
          (rationalChowFlatPullback hC hM π flat 1 one d (virtualFundamentalClass F (n+1) β d)))) := by
  intro w hM hC π flat one ht
  let ρ := (actualStabilizationStableRange A (n+1) (d₁+d₂) s).2.val.2.1
  have hm := stableMapDMRealization_dm A (n+1) (d₁+d₂)
  have sm := qrrFlowGRRProjectiveAmbient_smooth A m hA (n+1) (d₁+d₂)
  have st := qrrFlowGRRProjectiveAmbient_smooth A m hA (n+2) (d₁+d₂)
  obtain ⟨fl,pu,a,et,sur⟩ := qrrActualChart A (n+1) (d₁+d₂) s
  obtain ⟨N,hn,sn,i,reg,L,l,cl,u,cart,fp,sing⟩ := qrrNodalCenter ht hm ρ sm st a et sur
  let B : GWSmoothingAmbient ρ :=
    ⟨_,_,N,ht,hm,hn,st,sm,sn,ρ,𝟙 M(A,n+2,d₁+d₂).toOver,𝟙 M(A,n+1,d₁+d₂).toOver,
      isTwoCartesian_swap (isTwoCartesian_identities ρ),
      i,reg,a,et,sur,L,l,cl,u,cart,fp,sing⟩
  obtain ⟨v,hv,ov⟩ := qrrAmbientNodeOpen D s fl pu B
  obtain ⟨σ,c,o⟩ := qrrRemoveIdentity i D.node v hv ov
  let E : GWSmoothingAmbient π :=
    ⟨_,_,N,ht,hm,hn,st,sm,sn,ρ,D.post,b,sq,i,reg,a,et,sur,L,l,cl,u,cart,fp,sing⟩
  exact ⟨N,hn,i,reg,σ,c,o,qrrCutActualClass hx K flat one E⟩

end HodgeAtoms
