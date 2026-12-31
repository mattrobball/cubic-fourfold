module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_regular_immersion
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_test
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.pullback_open_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api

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

/-- An open part of a regularly embedded closed subscheme is regularly embedded in the ambient scheme. -/
theorem isRegularImmersion_comp_of_isOpenImmersion {W V P : Scheme.{0}} (k : W ⟶ V) [IsOpenImmersion k] (j : V ⟶ P)
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsClosedImmersion (k ≫ j)] {c : ℕ}
    (hj : j.IsRegularImmersion c) : (k ≫ j).IsRegularImmersion c := by
  obtain ⟨O, hO, hOk⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.mp k.isOpenEmbedding.isOpen_range
  let o : P.Opens := ⟨O, hO⟩
  have hreg : (pullback.snd j o.ι).IsRegularImmersion c :=
    Stack.isRegularImmersion_of_isPullback_flat (IsPullback.of_hasPullback j o.ι).flip hj
  have hrange : Set.range k = Set.range (pullback.fst j o.ι) := by
    rw [IsOpenImmersion.range_pullbackFst, Scheme.Opens.opensRange_ι]
    exact hOk.symm
  let e : W ≅ pullback j o.ι := IsOpenImmersion.isoOfRangeEq k (pullback.fst j o.ι) hrange
  have he : e.hom ≫ pullback.fst j o.ι = k := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange
  have hcomp : (e.hom ≫ pullback.snd j o.ι) ≫ o.ι = k ≫ j := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, he]
  have hreg' : (e.hom ≫ pullback.snd j o.ι).IsRegularImmersion c :=
    Stack.isRegularImmersion_of_isPullback_flat (i := pullback.snd j o.ι) (g := e.hom) (r := 𝟙 _)
      (IsPullback.of_vert_isIso ⟨by simp⟩) hreg
  have := (Scheme.Hom.isRegularImmersion_iff_of_comp_eq (k ≫ j) (e.hom ≫ pullback.snd j o.ι) o.ι hcomp (d := c)).mpr
    (Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion.mp hreg')
  exact this

/-- The base change to a scheme of a map of stacks that is an open immersion is an open immersion of schemes. -/
theorem isOpenImmersion_of_isTwoCartesian {S N : StackInGroupoids.{0}} (σ : StackInGroupoids.Hom S N)
    (hopen : representableOpenImmersion N.toSchPseudofunctor S.toSchPseudofunctor σ) {V W : Scheme.{0}}
    (q : StackInGroupoids.Hom (schemeStack V) N) (k : W ⟶ V) (r : StackInGroupoids.Hom (schemeStack W) S)
    (sq : IsTwoCartesian r (schemeStackMap k) σ q) : IsOpenImmersion k := by
  obtain ⟨U, ι, φ, hι, hφ, ⟨e⟩, -⟩ := representableOpenImmersion_pullback_representation q σ hopen
  have h₀ := isTwoCartesian_vcomp_fiberwiseEquiv hφ (stackTwoFibreProductCartesianCell σ q).1
  have h₁ : IsTwoCartesian (φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} σ q)) (schemeStackMap ι) σ q :=
    isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot e (Iso.refl _) (isTwoCartesian_swap h₀))
  obtain ⟨c, hcb, hc⟩ := h₁.exists_terminal_arrow
  obtain ⟨c', hc'b, hc'⟩ := sq.exists_terminal_arrow
  obtain ⟨μ, hμ, -⟩ := (terminal_arrow_iff c).1 hc (schemePointObject r) c'
  have hpb := isPullback_of_terminal_arrows c hc c' hc' (𝟙 (schemePointObject q)) μ
    ((Category.comp_id c').trans hμ.symm)
  rw [hcb, hc'b] at hpb
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb hι

/-- An open and closed substack of a regularly embedded substack is regularly embedded, of the same codimension. -/
theorem isStackRegularClosedImmersionOfCodimension_comp_open {S N T : StackOver S₀} {c : ℕ}
    (_ : IsSeparatedDMFiniteType S) (_ : IsSeparatedDMFiniteType N) (hT : IsSeparatedDMFiniteType T)
    (σ : StackOver.Hom S N) (hσ : HodgeAtoms.Stack.IsClosedImmersion σ.left)
    (hopen : representableOpenImmersion N.X.toSchPseudofunctor S.X.toSchPseudofunctor σ.left)
    (i : StackOver.Hom N T) (hi : IsStackRegularClosedImmersionOfCodimension c i.left) :
    IsStackRegularClosedImmersionOfCodimension c cmp(σ,i;S,T).left := by
  obtain ⟨hci, ⟨a⟩, -⟩ := (isStackRegularClosedImmersionOfCodimension_iff c i.left).mp hi
  obtain ⟨V, j, q, hj, sq⟩ := exists_scheme_closed_chart i.left hci a.map
  obtain ⟨W, k, r, hk, sq'⟩ := exists_scheme_closed_chart σ.left hσ q
  have : AlgebraicGeometry.IsClosedImmersion j := hj
  have : AlgebraicGeometry.IsClosedImmersion k := hk
  have : IsOpenImmersion k := isOpenImmersion_of_isTwoCartesian σ.left hopen q k r sq'
  have hreg : j.IsRegularImmersion c :=
    isRegularImmersion_of_isStackRegularClosedImmersionOfCodimension_smooth hi a.map a.isSmooth j q sq
  have hker := Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion.mp
    (isRegularImmersion_comp_of_isOpenImmersion k j hreg)
  have sq'' : IsTwoCartesian r (schemeStackMap (k ≫ j)) (σ.left.vcomp i.left) a.map := by
    have := isTwoCartesian_paste_top sq' sq
    rwa [← schemeStackMap_comp_eq] at this
  exact isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square a (k ≫ j) r sq'' hker
    (fun a => isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack hT.2.2 a)

end HodgeAtoms
