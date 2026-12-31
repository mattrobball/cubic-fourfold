module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
public import HodgeAtoms.Nodes.«def».chow.transverse_gysin.zero_divisor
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.smooth_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.node_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_smooth
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.closed_quotient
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

/-- On an étale atlas away from two nodes, a smooth divisor with the geometric separating locus represents the normalized pole zero test on all schemes over the atlas. -/
theorem separatingNodes_chart_equation (A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hP : Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m + 1)) S₀))) {s : ℕ} (d : H₂(A))
    (hA : IsSeparatedDMFiniteType M(A,(s + 3),d))
    {S : StackOver S₀} (hS : IsSeparatedDMFiniteType S) {b : ℤ} (dA : SmoothAlgebraicStackOfDimension M(A,(s + 3),d) b)
    (dS : SmoothAlgebraicStackOfDimension S (b - 1))
    (v : StackOver.Hom S M(A,(s + 3),d)) 
    (R : ClosedSubstack M(A,(s + 3),d).X)
    (hone : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (x : M(A,(s + 3),d).X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      ¬ R.objects.prop _ x → ∀ p q : (stableMapCurve A (s + 3) d).obj (CoGrothendieck.mk (Spec (.of K)) x),
        p ∉ (stableMapCurveBase (CoGrothendieck.mk (Spec (.of K)) x)).smoothLocus →
        q ∉ (stableMapCurveBase (CoGrothendieck.mk (Spec (.of K)) x)).smoothLocus → p = q)
    {B : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack B) (R.openComplement M(A,(s + 3),d)).1.X)
    (et : IsRepresentableWith (HoldsViaSome @Etale) t)
    (sur : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (hc : Stack.IsClosedImmersion (StackOver.twoFibreProductFst (R.openComplement M(A,(s + 3),d)).2 v).left)
    (geo : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (x : M(A,(s + 3),d).X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      ¬ R.objects.prop _ x →
      ((∃ y : S.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩,
        Nonempty (val(v.left,Spec (.of K),y) ≅ x)) ↔
        crossVanishing (stableMapPointedFamily (Y := A) (β := d) (CoGrothendieck.mk (Spec (.of K)) x)))) :
    let j := (R.openComplement M(A,(s + 3),d)).2
    ∀ (T : Scheme.{0}) (z : (schemeStack B).toSchPseudofunctor.obj ⟨op T⟩),
      let x := val(j.left,T,val(t,T,z))
      (∃ y : S.X.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (val(v.left,T,y) ≅ x)) ↔
        crossVanishing (stableMapPointedFamily (Y := A) (β := d) (CoGrothendieck.mk T x)) := by
  let X := M(A,(s + 3),d)
  let j := (R.openComplement X).2
  let p := t.vcomp j.left
  have ep := IsRepresentableWith.etale_comp t j.left et
    (isRepresentableWith_etale_of_representableOpenImmersion (chowLocalizationOpenComplementRepresentable X R))
  have sb := smooth_str_of_smooth_chart X dA.1 dA.2.1 p (isRepresentableWith_smooth_of_etale ep)
  obtain ⟨Q, l, q, closed, sq'⟩ := exists_scheme_closed_chart _ hc t
  let a := q.vcomp (StackOver.twoFibreProductSnd j v).left
  have outer : IsTwoCartesian a (schemeStackMap l) v.left p :=
    isTwoCartesian_paste_left (isTwoCartesian_swap (twoFibreProduct_cartesian j v)) sq' rfl rfl
  have ea := isRepresentableWith_etale_of_twoCartesian l v.left a p ep outer
  have sm := smooth_str_of_smooth_chart S dS.1 dS.2.1 a (isRepresentableWith_smooth_of_etale ea)
  have red : IsReduced Q := @Stacks.AlgebraicGeometry.isReduced_of_smooth _ _ _ sm inferInstance
  have lift (T : Scheme.{0}) (r : T ⟶ B) :
      (∃ y : S.X.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (val(v.left,T,y) ≅ val(p,T,⟨⟨r⟩⟩))) ↔
      ∃ z : T ⟶ Q, z ≫ l = r := by
    refine (IsTwoCartesian_essImage_iff outer T ⟨⟨r⟩⟩).trans ⟨?_, ?_⟩
    · rintro ⟨⟨⟨z⟩⟩, ⟨e⟩⟩
      exact ⟨z, Discrete.eq_of_hom (show Discrete.mk (z ≫ l) ⟶ Discrete.mk r from e.hom)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨⟨⟨z⟩⟩, ⟨Iso.refl _⟩⟩
  let W := chosenStableMapMarkedCotangentPresentation A (s + 3) d hA.1
  have := degreeStableMapProperty_isClosed A (s + 3) d
  obtain ⟨D, -⟩ := exists_presentation_sections_iff W
  obtain ⟨C, f, u, prest, cart⟩ := qrrMarkedSchemeModel W B p
  have eu := isRepresentableWith_etale_of_twoCartesian f W.π u p ep cart
  have sc := smooth_str_of_smooth_chart U(W,X) W.hU.1 (qrrMarkedSmooth A m hP (s + 3) d W)
    u (isRepresentableWith_smooth_of_etale eu)
  obtain ⟨δ, -, hδ⟩ := cart.exists_terminal_arrow
  let P := stableMapPointedFamily (schemePointObject p)
  let ψ : C ⟶ P.total := (D.point (schemePointObject u)).1 ≫ (stableMapCurve A (s + 3) d).map δ
  have iso : IsIso ψ := D.isIso_point_of_isTerminal δ hδ
  have smC : Smooth (U(W,X).str (schemePointObject u).fiber) := sc
  have smB : Smooth (X.str (schemePointObject p).fiber) := sb
  let c := inv ψ ≫ U(W,X).str (schemePointObject u).fiber
  have sC : Smooth c := by unfold c; infer_instance
  have base (T : Scheme.{0}) (r : T ⟶ B) :
      let F := stableMapPointedFamily (Y := A) (β := d) (CoGrothendieck.mk T val(p,T,⟨⟨r⟩⟩))
      ∃ φ : F.total ⟶ P.total, IsPullback φ F.toBase P.toBase r ∧
        ∀ i, F.marking i ≫ φ = r ≫ P.marking i := by
    obtain ⟨γ, hγ⟩ := exists_schemePointObject_arrow_of_iso p _ r ⟨Iso.refl _⟩
    have hsq := stableMapCurve_isPullback γ
    rw [hγ] at hsq
    exact ⟨_, hsq, fun i => (stableMapCurveMark_natural i γ).trans (congrArg (· ≫ P.marking i) hγ)⟩
  rintro _ T ⟨⟨r⟩⟩
  obtain ⟨φ, sq, marks⟩ := base T r
  refine (lift T r).trans (crossVanishing_of_smooth_total P
    (stableMapPointedFamily_genusZero _) (X.str (schemePointObject p).fiber) c l ?_ r (stableMapPointedFamily (Y := A) (β := d) (CoGrothendieck.mk T val(p,T,⟨⟨r⟩⟩))) φ sq marks)
  intro K _ _ g
  let L := Spec (.of K)
  let y := val(p,L,⟨⟨g⟩⟩)
  have out : ¬ R.objects.prop ⟨op L⟩ y := by
    intro hy
    apply (val(t,L,⟨⟨g⟩⟩)).property K (𝟙 L)
    exact R.isClosedUnderMapObj.map_obj hy (𝟙 L).op.toLoc
  obtain ⟨φ', sqg, markg⟩ := base L g
  exact ⟨stableMapPointedFamily (Y := A) (β := d) (CoGrothendieck.mk L y), φ', sqg, markg,
    hone K y out, (lift L g).symm.trans (geo K y out)⟩

end HodgeAtoms
