module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
import HodgeAtoms.Nodes.«def».qrr_flow.grr.smoothing_ambient
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_chart
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom_descent
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_descent
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.prestable_family_affine_nodal_charts

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal curve, as a stack over the complex numbers. -/
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver S₀)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The point of the universal curve is a node that separates the first mark from the next two marks. -/
local notation "Sep(" Y "," s "," e "," β "," V "," k "," ν ")" =>
  ∃ (I : Finset (Fin s)) (δ₁ δ₂ : H₂(Y))
    (x : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(I.card + 2),δ₁))
    (y : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(Iᶜ.card + 3),δ₂))
    (g : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(s + 3),β))
    (G : OneNodeCutGluing Y (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I) x y g),
    G.IsNode V ν

/-- A closed substack of the universal curve is proper over the stack of stable maps. -/
theorem isProper_closed_universalCurve {A : SmoothProjectiveComplexVariety} {n : ℕ} {d : H₂(A)}
    (hA : IsSeparatedDMFiniteType M(A,n,d)) (W : StableMapMarkedCotangentPresentation A n d hA.1)
    (ρ : StackOver.Hom U(W,M(A,n,d)) M(A,n,d)) (hρ : ρ.left = W.π) {S : StackOver S₀} (hS : IsSeparatedDMFiniteType S)
    (i : StackOver.Hom S U(W,M(A,n,d))) (hi : HodgeAtoms.Stack.IsClosedImmersion i.left) :
    IsProperMorphismDMStacks hS hA cmp(i,ρ;S,M(A,n,d)) := by
  obtain ⟨B, et, sur⟩ := qrrMarkedChart W
  have hU : IsSeparatedDMFiniteType U(W,M(A,n,d)) := qrrMarkedDM W ρ hρ B et sur
  have := B.prestable
  have hB : IsProperStack (schemeStackMap B.family) :=
    (nodalSchemeCharts_proper_flat_fp _ (schemeStack_isDeligneMumford _) (schemeStack_isDeligneMumford _)
      (prestableFamily_hasAffineNodalSchemeCharts B.family)).1
  have sq : IsTwoCartesian B.toCurve (schemeStackMap B.family) W.π B.toBase :=
    ⟨B.cartesian.square, B.cartesian.apex_eq, B.cartesian.fst_heq, B.cartesian.snd_heq⟩
  have hW : IsProperStack ρ.left := by
    rw [hρ]
    exact isProperStack_of_isTwoCartesian_of_locallyLiftable sq
      (locallyLiftable_of_isRepresentableWith B.toBase et sur) hB
  exact dmStackProperComposition hS hU hA i ρ (isProperMorphismDMStacks_of_isClosedImmersion hS hU i hi)
    (representableProperDM_morphism hU hA ρ hW)

end HodgeAtoms
