module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
public import HodgeAtoms.Nodes.«def».chow.transverse_gysin.zero_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import StacksFrontier.AlgebraicGeometry.Stacks.KeelMori.MonoCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_descent
import HodgeAtoms.Nodes.«def».stack_layer.closed_immersion_stack_hom_descent
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.mem_of_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.separating_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.separating_equation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.vanishing_fppf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.geometric_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
open CategoryTheory.Pseudofunctor (CoGrothendieck)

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

local notation "val(" f "," T "," x ")" => (Pseudofunctor.StrongTrans.app f ⟨op T⟩).toFunctor.obj x

/-- Off the two-node locus the projection of separating nodes is a closed immersion. A test family factors through this immersion exactly when its normalized pole vanishes at the third mark locally on the base. -/
theorem separatingNodes_closedImmersion_off_two_nodes (A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hP : Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m + 1)) S₀))) {s : ℕ} (d : H₂(A))
    (e : ∀ I : Finset (Fin s), OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3))
    (el : ∀ (I : Finset (Fin s)) (t : Fin (I.card + 1)),
      e I (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) =
        (Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ) : Fin (I.card + 1) → Fin (s + 3)) t)
    (er : ∀ (I : Finset (Fin s)) (t : Fin (Iᶜ.card + 2)),
      e I (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
        (Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ)) :
          Fin (Iᶜ.card + 2) → Fin (s + 3)) t)
    (hA : IsSeparatedDMFiniteType M(A,(s + 3),d)) (W : StableMapMarkedCotangentPresentation A (s + 3) d hA.1)
    (ρ : StackOver.Hom U(W,M(A,(s + 3),d)) M(A,(s + 3),d)) (hρ : ρ.left = W.π)
    {S : StackOver S₀} (hS : IsSeparatedDMFiniteType S) {b : ℤ} (dA : SmoothAlgebraicStackOfDimension M(A,(s + 3),d) b)
    (dS : SmoothAlgebraicStackOfDimension S (b - 1)) (i : StackOver.Hom S U(W,M(A,(s + 3),d)))
    (hi : IsStackRegularClosedImmersionOfCodimension 2 i.left)
    (sep : ∀ (K : Type) [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S₀)
      (μ : StackOver.Hom (schemeOverStack (Over.mk k)) U(W,M(A,(s + 3),d))),
      (∃ w : StackOver.Hom (schemeOverStack (Over.mk k)) S,
        Cell((schemeOverStack (Over.mk k)),U(W,M(A,(s + 3),d)); w.left.vcomp i.left, μ.left)) ↔
          Sep(A,s,e,d,W,k,μ.left))
    (hp : IsProperMorphismDMStacks hS hA cmp(i,ρ;S,M(A,(s + 3),d)))
    (R : ClosedSubstack M(A,(s + 3),d).X)
    (hone : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (x : M(A,(s + 3),d).X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      ¬ R.objects.prop _ x → ∀ p q : (stableMapCurve A (s + 3) d).obj (CoGrothendieck.mk (Spec (.of K)) x),
        p ∉ (stableMapCurveBase (CoGrothendieck.mk (Spec (.of K)) x)).smoothLocus →
        q ∉ (stableMapCurveBase (CoGrothendieck.mk (Spec (.of K)) x)).smoothLocus → p = q) :
    let v := cmp(i,ρ;S,M(A,(s + 3),d))
    let j := (R.openComplement M(A,(s + 3),d)).2
    Stack.IsClosedImmersion (StackOver.twoFibreProductFst j v).left ∧
    ∀ (T : Scheme.{0}) (x : (R.openComplement M(A,(s + 3),d)).1.X.toSchPseudofunctor.obj ⟨op T⟩),
      (∃ y : S.X.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (val(v.left,T,y) ≅ val(j.left,T,x))) ↔
        crossVanishing (stableMapPointedFamily (Y := A) (β := d) (CoGrothendieck.mk T val(j.left,T,x))) := by
  let v := cmp(i,ρ;S,M(A,(s + 3),d))
  let U := (R.openComplement M(A,(s + 3),d)).1
  let j := (R.openComplement M(A,(s + 3),d)).2
  let P := StackOver.twoFibreProduct j v
  let v' : StackOver.Hom P U := StackOver.twoFibreProductFst j v
  let j' : StackOver.Hom P S := StackOver.twoFibreProductSnd j v
  obtain ⟨-, hU, -⟩ := chowLocalizationSequence M(A,(s + 3),d) R hA
  obtain ⟨B, t, et, sur⟩ := hU.1.exists_etale_atlas
  obtain ⟨Q, l, a, cart, proper, unr, inj⟩ :=
    separatingNodes_etale_chart A m hP d e el er hA W ρ hρ hS dA dS i hi sep hp R hone t et sur
  let κ := max Cardinal.aleph0 (Stacks.AlgebraicGeometry.Scheme.size (pullback l l))
  have mono : Mono l := Stacks.AlgebraicGeometry.mono_of_unramified_of_injective_geometricPoints
    l (κ := Order.succ κ) (lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ κ))
      (lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ κ)) (fun K _ _ _ => inj K)
  have cl : AlgebraicGeometry.IsClosedImmersion l :=
    (AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono l).mpr ⟨proper, mono⟩
  have lift := locallyLiftable_of_isRepresentableWith t et sur
  have hc : Stack.IsClosedImmersion v'.left :=
    isClosedImmersion_of_isTwoCartesian_of_locallyLiftable cart lift (schemeStackMap_isClosedImmersion l)
  refine ⟨hc, ?_⟩
  have test := separatingNodes_chart_equation A m hP d hA hS dA dS v R hone t et sur hc
    (fun K _ _ x hx => separatingNode_iff_normalPole A m hP d e el er hA W ρ hρ hS dA dS i hi sep hp
      K x (hone K x hx))
  obtain ⟨D, -, -, -, mem⟩ := closedSubstack_of_stackClosedImmersion v' hc
  have sq : IsTwoCartesian j'.left v'.left v.left j.left :=
    isTwoCartesian_swap (twoFibreProduct_cartesian j v)
  have image (T : Scheme.{0}) (x : U.X.toSchPseudofunctor.obj ⟨op T⟩) :
      D.objects.prop ⟨op T⟩ x ↔ ∃ y : S.X.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty (val(v.left,T,y) ≅ val(j.left,T,x)) := by
    refine (mem T x).trans ⟨?_, ?_⟩
    · rintro ⟨y, ⟨k⟩⟩
      obtain ⟨c⟩ := nonempty_iso_of_isTwoCartesian sq
      let z := @asIso _ _ _ _ ((c.hom.as.app ⟨op T⟩).toNatTrans.app y)
        ((M(A,(s + 3),d).X.isGroupoid _).all_isIso _)
      exact ⟨val(j'.left,T,y), ⟨z ≪≫ (j.left.app ⟨op T⟩).toFunctor.mapIso k⟩⟩
    · rintro ⟨y, ⟨k⟩⟩
      obtain ⟨a, -, ha⟩ := sq.exists_obj_of_iso y x k
      exact ⟨a, ha⟩
  intro T x
  obtain ⟨L, g, flat, lfp, surj, z, ⟨iz⟩⟩ := lift T x
  refine (image T x).symm.trans (Iff.trans ?_ (((image L _).trans (test L z)).trans
    (crossVanishing_fppf (s := s) j.left g x _ iz).symm))
  have := D.isClosedUnderIsomorphisms
  have := D.isClosedUnderMapObj
  refine Iff.trans ?_ ((D.objects.prop ⟨op L⟩).prop_iff_of_iso iz.symm)
  refine ⟨fun h => D.isClosedUnderMapObj.map_obj h g.op.toLoc, fun h => ?_⟩
  refine D.prop_of_fppf_sieve x (Sieve.generate (Presieve.singleton g))
    (CategoryTheory.Precoverage.generate_mem_toGrothendieck
      (AlgebraicGeometry.Scheme.Hom.singleton_mem_fppfPrecoverage g)) ?_
  intro T' f hf
  change ∃ (V : Scheme.{0}) (h : T' ⟶ V) (g' : V ⟶ T),
    Presieve.singleton g g' ∧ h ≫ g' = f at hf
  rcases hf with ⟨V, u, g', hg', rfl⟩
  cases hg'
  refine ((D.objects.prop ⟨op T'⟩).prop_iff_of_iso
    ((Cat.Hom.toNatIso (U.X.toSchPseudofunctor.mapComp g.op.toLoc u.op.toLoc)).app x)).mpr ?_
  exact D.isClosedUnderMapObj.map_obj h u.op.toLoc

end HodgeAtoms
