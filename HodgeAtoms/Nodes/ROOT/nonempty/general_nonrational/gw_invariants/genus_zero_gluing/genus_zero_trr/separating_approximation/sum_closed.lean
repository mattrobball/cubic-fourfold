module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.geometry
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.bundle_total_map_of_pullback
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.open_complement
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.cartesian_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- The product of closed loci in a Cartesian square is closed and its fibre dimension is at most the sum of the two bounds. -/
theorem schemeOpenSum_closed {B W X Y : StackOver S₀}
    (p : StackOver.Hom W X) (q : StackOver.Hom W Y)
    (π : StackOver.Hom W B) (f : StackOver.Hom X B) (g : StackOver.Hom Y B)
    (hc : IsTwoCartesian p.left q.left f.left g.left)
    (hp : Cell(W,B;p.left.vcomp f.left,π.left))
    (Z₁ : ClosedSubstack X.X) (Z₂ : ClosedSubstack Y.X) {n₁ n₂ : ℕ}
    (h₁ : IsFibreDimensionLE cmp((Z₁.inclusionOver X),f;(Z₁.toStackOver X),B) n₁)
    (h₂ : IsFibreDimensionLE cmp((Z₂.inclusionOver Y),g;(Z₂.toStackOver Y),B) n₂) :
    ∃ Z : ClosedSubstack W.X, IsFibreDimensionLE cmp((Z.inclusionOver W),π;(Z.toStackOver W),B) (n₁ + n₂) ∧
    ∀ (T : Scheme.{0}) (x : W.X.toSchPseudofunctor.obj ⟨op T⟩),
      Z.objects.prop ⟨op T⟩ x ↔ Z₁.objects.prop ⟨op T⟩ ((p.left.app ⟨op T⟩).toFunctor.obj x) ∧
        Z₂.objects.prop ⟨op T⟩ ((q.left.app ⟨op T⟩).toFunctor.obj x) := by
  let P := Z₁.inverseImage p.left
  let A := P.toStackOver W
  let i := P.inclusionOver W
  let b := cmp(i,q;A,Y)
  let I := Z₂.inverseImage b.left
  let D := I.toStackOver A
  let j := I.inclusionOver A
  let k := cmp(j,i;D,W)
  have hk : IsClosedImmersion k.left := by
    have hj : IsClosedImmersion j.left := I.isClosedImmersion
    have hi : IsClosedImmersion i.left := P.isClosedImmersion
    rw [isClosedImmersion_iff_isRepresentableWith] at hj hi ⊢
    refine ⟨hj.1, hi.2.1, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := hi.2.2 T t
    obtain ⟨Q, φ, hf, hpb⟩ := spaceRep_vcomp_of_representable j.left i.left t hj R
    refine ⟨Q, ?_⟩
    let z := hR.rep.fst (𝟙 (yoneda.obj T))
    have hz : IsIso z := (hR.rep.isPullback (𝟙 (yoneda.obj T))).isIso_fst_of_isIso
    obtain ⟨L, l, r, hl, hr⟩ := hpb _ z
    have hl' : IsIso l := hl.isIso_fst_of_isIso
    have : MorphismProperty.RespectsIso @AlgebraicGeometry.IsClosedImmersion.{0} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have : MorphismProperty.IsStableUnderComposition @AlgebraicGeometry.IsClosedImmersion.{0} :=
      ⟨fun _ _ h₁ h₂ => by
        have : AlgebraicGeometry.IsClosedImmersion _ := h₁
        have : AlgebraicGeometry.IsClosedImmersion _ := h₂
        exact inferInstanceAs (AlgebraicGeometry.IsClosedImmersion _)⟩
    let C := MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{0}
    have : MorphismProperty.RespectsIso C := MorphismProperty.relative_respectsIso _
    have : MorphismProperty.IsStableUnderComposition C :=
      MorphismProperty.relative_isStableUnderComposition _
    have hφ : C φ := by
      rw [← C.cancel_left_of_respectsIso l, hl.w, C.cancel_right_of_respectsIso]
      exact hr
    rw [hf]
    exact C.comp_mem _ _ hφ hR
  obtain ⟨Z, e, he, heq, hz⟩ := closedSubstack_of_stackClosedImmersion k hk
  refine ⟨Z, ?_, ?_⟩
  · let X₁ := Z₁.toStackOver X
    let X₂ := Z₂.toStackOver Y
    let i₁ := Z₁.inclusionOver X
    let i₂ := Z₂.inclusionOver Y
    let f₁ := cmp(i₁,f;X₁,B)
    let f₂ := cmp(i₂,g;X₂,B)
    obtain ⟨r, ⟨hr⟩⟩ := cartier_inverseImage_isTwoCartesian p Z₁
    obtain ⟨s, ⟨hs⟩⟩ := cartier_inverseImage_isTwoCartesian b Z₂
    have hr' : IsTwoCartesian r.left i.left i₁.left p.left :=
      HodgeAtoms.isTwoCartesian_of_squareAt hr
    have hA : IsTwoCartesian r.left b.left f₁.left g.left := isTwoCartesian_paste_top hr' hc
    have hD : IsTwoCartesian s.left (j.left.vcomp r.left) f₂.left f₁.left :=
      isTwoCartesian_paste_top (HodgeAtoms.isTwoCartesian_of_squareAt hs) (isTwoCartesian_swap hA)
    have hcell : Cell(D,B;(j.left.vcomp r.left).vcomp f₁.left,
        e.left.vcomp ((Z.inclusionOver W).left.vcomp π.left)) := by
      obtain ⟨η⟩ := nonempty_iso_of_isTwoCartesian hr'
      obtain ⟨θ⟩ := hp
      have he' : e.left.vcomp (Z.inclusionOver W).left = j.left.vcomp i.left :=
        congrArg (fun t : StackOver.Hom D W => t.left) heq
      let J : D.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor := j.left
      let R : A.X.toSchPseudofunctor ⟶ X₁.X.toSchPseudofunctor := r.left
      let L : X₁.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := i₁.left
      let F : X.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := f.left
      let M : A.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor := i.left
      let Q : W.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := p.left
      let G : W.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := π.left
      let E : D.X.toSchPseudofunctor ⟶ (Z.toStackOver W).X.toSchPseudofunctor := e.left
      let N : (Z.toStackOver W).X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor := (Z.inclusionOver W).left
      have hEN : E ≫ N = J ≫ M := he'
      have hRM : R ≫ L ≅ M ≫ Q := η
      have hQG : Q ≫ F ≅ G := θ
      exact ⟨(α_ J R (L ≫ F)) ≪≫ Bicategory.whiskerLeftIso J
        ((α_ R L F).symm ≪≫ Bicategory.whiskerRightIso hRM F ≪≫
          α_ M Q F ≪≫ Bicategory.whiskerLeftIso M hQG) ≪≫
        (α_ J M G).symm ≪≫ Bicategory.whiskerRightIso (eqToIso hEN.symm) G ≪≫ α_ E N G⟩
    apply (isFibreDimensionLE_iff _ _).mpr
    intro T t
    obtain ⟨U, u, a, hu, hn, ha⟩ := (isFibreDimensionLE_iff _ _).mp h₁ T t
    obtain ⟨V, v, c, hv, hm, hc'⟩ := (isFibreDimensionLE_iff _ _).mp h₂ U (a.vcomp f₁.left)
    obtain ⟨d, hd, -⟩ := exists_isTwoCartesian_of_paste hD (t := a) (Iso.refl _) hc'
    refine ⟨V, v ≫ u, d.vcomp e.left, inferInstance, ?_, ?_⟩
    · rw [Nat.add_comm]
      exact RelativeDimensionLE.comp v u
    · rw [schemeStackMap_comp_eq]
      have H := isTwoCartesian_swap (isTwoCartesian_paste_top hd ha)
      obtain ⟨γ⟩ := hcell
      have H' := isTwoCartesian_of_iso_bottom γ H
      exact isTwoCartesian_swap (isTwoCartesian_postcomp_left_of_equiv (e := e.left)
        (bot' := (Z.inclusionOver W).left.vcomp π.left) H'
        (fun V => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp he V.as.unop) rfl)
  · intro T x
    rw [hz T x, ← Z₁.mem_inverseImage_iff]
    have hP : (P.objects.prop ⟨op T⟩).IsClosedUnderIsomorphisms :=
      P.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    have hZ : (Z₂.objects.prop ⟨op T⟩).IsClosedUnderIsomorphisms :=
      Z₂.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    constructor
    · rintro ⟨y, ⟨l⟩⟩
      let z := (j.left.app ⟨op T⟩).toFunctor.obj y
      have hy : I.objects.prop ⟨op T⟩ z := y.property
      refine ⟨(P.objects.prop _).prop_of_iso l z.property, ?_⟩
      apply (Z₂.objects.prop _).prop_of_iso ((q.left.app ⟨op T⟩).toFunctor.mapIso l)
      exact (Z₂.mem_inverseImage_iff b.left _ z).mp hy
    · rintro ⟨hx, hy⟩
      let z : A.X.toSchPseudofunctor.obj ⟨op T⟩ := ⟨x, hx⟩
      have h : I.objects.prop ⟨op T⟩ z := (Z₂.mem_inverseImage_iff b.left _ z).mpr hy
      exact ⟨⟨z, h⟩, ⟨Iso.refl _⟩⟩

end HodgeAtoms.Stack
