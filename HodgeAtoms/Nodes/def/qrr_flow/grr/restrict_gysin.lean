module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_actual_class
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.ambient_node_open
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
import HodgeAtoms.Nodes.«def».qrr_flow.grr.actual_chart.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.nodal_center
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.actual_ambient
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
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

/-- A flat test of the nodal Gysin class through an open part of the centre agrees with the test of the restricted Gysin class. -/
theorem qrrRestrictGysin {N S Y X Q : StackOver S₀}
    (hN : IsSeparatedDMFiniteType N) (hS : IsSeparatedDMFiniteType S)
    (hY : IsSeparatedDMFiniteType Y) (hX : IsSeparatedDMFiniteType X) (hQ : IsSeparatedDMFiniteType Q)
    (i : StackOver.Hom N Y) (σ : StackOver.Hom S N) (j : StackOver.Hom S Y)
    (hj : Cell(S.X,Y.X;σ.left.vcomp i.left,j.left))
    (hσ : representableOpenImmersion N.X.toSchPseudofunctor S.X.toSchPseudofunctor σ.left)
    (hi : IsStackRegularClosedImmersionOfCodimension 2 i.left)
    (hj' : IsStackRegularClosedImmersionOfCodimension 2 j.left) (g : StackOver.Hom X Y)
    (u : StackOver.Hom Q (StackOver.twoFibreProduct g j))
    (v : StackOver.Hom Q (StackOver.twoFibreProduct g i))
    (c : Cell(Q.X,X.X;v.left.vcomp (StackOver.twoFibreProductFst g i).left,
      u.left.vcomp (StackOver.twoFibreProductFst g j).left))
    (uf : IsFlatMorphismDMStacks u.left) (uz : IsPureRelativeDimensionDMStacks u.left 0)
    (vf : IsFlatMorphismDMStacks v.left) (vz : IsPureRelativeDimensionDMStacks v.left 0)
    (a : ℤ) (x : rationalChowGroup X.X a) :
    HEq (rationalChowFlatPullback hQ (twoFibreProduct_dmFiniteType hS hY hX j g) u uf 0 uz _
        (refinedGysin hS hY hX j g 2 hj' a x))
      (rationalChowFlatPullback hQ (twoFibreProduct_dmFiniteType hN hY hX i g) v vf 0 vz _
        (refinedGysin hN hY hX i g 2 hi a x)) := by
  obtain ⟨r,h₁,h₂,hr⟩ := exists_clopen_centre_map i σ j hj hσ g
  let p := StackOver.twoFibreProductFst g i
  have ff := isClosedImmersion_fibrewise_fullyFaithful p.left
    (isClosedImmersion_twoFibreProductFst i g (((isStackRegularClosedImmersionOfCodimension_iff 2 _).1 hi).1))
  have cu : Cell(Q.X,(StackOver.twoFibreProduct g i).X;u.left.vcomp r.left,v.left) := by
    refine cancel_fullyFaithful_iso _ _ p.left ?_
      (Bicategory.associator (B := SchPseudofunctor.{0}) u.left r.left p.left ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u.left h₁.some ≪≫ c.some.symm)
    intro T
    have := (ff T.as.unop).1
    have := (ff T.as.unop).2
    exact Functor.FullyFaithful.ofFullyFaithful _
  obtain ⟨rf,rz⟩ := representableOpenImmersion_flat_pure_zero _ hr
  have e := refinedGysin_clopen_centre hN hS hY hX i σ j hj hσ 2 hi hj' g r h₁ h₂ rf rz a x
  exact flatPullback_comp_of_cell hQ (twoFibreProduct_dmFiniteType hS hY hX j g)
    (twoFibreProduct_dmFiniteType hN hY hX i g) u r v uf rf vf 0 0 0 uz rz vz cu rfl _ _ (add_zero _)
    (refinedGysin hN hY hX i g 2 hi a x) (refinedGysin hS hY hX j g 2 hj' a x)
    ((rationalChowReindex_heq _ _).symm.trans (heq_of_eq e.symm))

/-- For one splitting, the virtual splitting class equals the pullback of the Gysin class computed with the ambient component of that splitting. -/
theorem qrrFixedGysin {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} [AlgebraicGeometry.IsClosedImmersion j.left] {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    {D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂}
    {m : ℕ} (hA : Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m+1)) S₀)))
    (s : d₁+d₂ ≠ 0 ∨ 3 ≤ n+1)
    (b : StackOver.Hom M(F,n+1,β) M(A,n+1,d₁+d₂))
    (sq : IsTwoCartesian D.post.left (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left
      (actualStabilizationStableRange A (n+1) (d₁+d₂) s).2.val.2.1.left b.left)
    {x₁ x₂ : H₂(F)} (hx : x₁ + x₂ = β) (K : QrrFlowGRRNodeCut D x₁ x₂) :
    let hM := stableMapDMRealization_dm F (n+1) β
    let hC := stableMapDMRealization_dm F (n+2) β
    let π := (actualStabilizationStableRange F (n+1) β stable).2.val.2.1
    ∀ (flat : IsFlatMorphismDMStacks π.left) (one : IsPureRelativeDimensionDMStacks π.left 1),
    let ht := stableMapDMRealization_dm A (n+2) (d₁+d₂)
    ∃ (d : ℤ) (hd : d + (1 : ℕ) - (2 : ℕ) + (0 : ℕ) = OneNodeCut.dim F x₁ x₂ (I.card+1) (Iᶜ.card+2)),
      K.cut.splitClass = rationalChowReindex hd (rationalChowFlatPullback K.cut.stack_dm D.nodes_dm K.toNodes K.flat 0 K.pure _
        (refinedGysin D.hU ht hC D.node D.post 2 D.regular _
          (rationalChowFlatPullback hC hM π flat 1 one d (virtualFundamentalClass F (n+1) β d)))) := by
  intro hM hC π flat one ht
  obtain ⟨N,hn,i,reg,σ,hσ,o,hQ,v,c,vf,vz,d,hd,e⟩ := qrrActualAmbient hA s b sq hx K flat one
  have a := qrrRestrictGysin hn D.hU ht hC hQ i σ D.node hσ o reg D.regular D.post
    K.toNodes v c K.flat K.pure vf vz _ (rationalChowFlatPullback hC hM π flat 1 one d
      (virtualFundamentalClass F (n+1) β d))
  exact ⟨d,hd,e.trans (congrArg (rationalChowReindex hd) (eq_of_heq a).symm)⟩

end HodgeAtoms
