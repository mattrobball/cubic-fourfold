module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
public import HodgeAtoms.Nodes.«def».chow.transverse_gysin.zero_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.chart_singular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.reduced_into_nodes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.singular_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_pulled_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_complement_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.two_cartesian_etale_chart
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_chart
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.smooth_chart_str
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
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

/-- Over an étale atlas of the complement of the two-node locus the separating nodes are represented by a proper unramified scheme map injective on geometric points. -/
theorem separatingNodes_etale_chart (A : SmoothProjectiveComplexVariety) (m : ℕ)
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
        q ∉ (stableMapCurveBase (CoGrothendieck.mk (Spec (.of K)) x)).smoothLocus → p = q)
    {B : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack B) (R.openComplement M(A,(s + 3),d)).1.X)
    (et : IsRepresentableWith (HoldsViaSome @Etale) t)
    (sur : IsRepresentableWith (HoldsViaSome @Surjective) t) :
    let v := cmp(i,ρ;S,M(A,(s + 3),d))
    let j := (R.openComplement M(A,(s + 3),d)).2
    ∃ (Q : Scheme.{0}) (l : Q ⟶ B)
      (a : StackInGroupoids.Hom (schemeStack Q) (StackOver.twoFibreProduct j v).X),
      IsTwoCartesian a (schemeStackMap l) (StackOver.twoFibreProductFst j v).left t ∧
      IsProper l ∧ Unramified l ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (u w : Spec (.of K) ⟶ Q), u ≫ l = w ≫ l → u = w := by
  let v := cmp(i,ρ;S,M(A,(s + 3),d))
  let j := (R.openComplement M(A,(s + 3),d)).2
  let p := t.vcomp j.left
  obtain ⟨C, f, a, prest, sq⟩ := qrrMarkedSchemeModel W B p
  have cl := ((isStackRegularClosedImmersionOfCodimension_iff 2 i.left).mp hi).1
  obtain ⟨Q, l, q, closed, sq'⟩ := exists_scheme_closed_chart i.left cl a
  have cq : IsTwoCartesian a (schemeStackMap f) ρ.left p := by rw [hρ]; exact sq
  have outer : IsTwoCartesian q (schemeStackMap (l ≫ f)) v.left p := isTwoCartesian_paste_top sq' cq
  obtain ⟨w, hw, -⟩ := exists_isTwoCartesian_of_paste
    (isTwoCartesian_swap (twoFibreProduct_cartesian j v)) (t := t) (Iso.refl _) outer
  have ep := IsRepresentableWith.etale_comp t j.left et
    (isRepresentableWith_etale_of_representableOpenImmersion (chowLocalizationOpenComplementRepresentable _ R))
  have eq := isRepresentableWith_etale_of_twoCartesian (l ≫ f) v.left q p ep outer
  have sm := smooth_str_of_smooth_chart S dS.1 dS.2.1 q (isRepresentableWith_smooth_of_etale eq)
  have red : IsReduced Q := @Stacks.AlgebraicGeometry.isReduced_of_smooth _ _ _ sm inferInstance
  have sing := separatingNodes_chart_singular e hA W i sep sq sq'
  refine ⟨Q, l ≫ f, w, hw, inferInstance, unramified_of_reduced_into_nodes f l sing, ?_⟩
  intro K _ _ u w' he
  apply (cancel_mono l).mp
  exact subsingleton_singular_sections hA W R hone t sq K (u ≫ l) (w' ≫ l)
    (by simpa only [Category.assoc] using he) (fun z => sing (u z)) (fun z => sing (w' z))

end HodgeAtoms
