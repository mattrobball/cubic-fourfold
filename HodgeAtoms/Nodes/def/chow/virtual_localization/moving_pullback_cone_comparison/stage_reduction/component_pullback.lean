module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction.component_pullback_lift_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction.component_pullback.identity_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction.component_pullback.pasted_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackExists
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Let the closed immersion `w : W ⟶ Z` factor through an open and closed substack `j : Z₁ ⟶ Z`.
The pullback along `w`, given by a conormal surjection, of a class pushed forward from `Z₁` is the
pullback of the class along the factor `w₁ : W ⟶ Z₁`, given by the same conormal surjection. -/
theorem virtualPullback_push_of_open_closed {k : Type} [Field k]
    {W Z Z₁ : StackOver (Spec (CommRingCat.of k))}
    (hW : IsSeparatedDMFiniteType W) (hZ : IsSeparatedDMFiniteType Z)
    (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (w : StackOver.Hom W Z) (w₁ : StackOver.Hom W Z₁) (j : StackOver.Hom Z₁ Z)
    (hj : representableOpenImmersion Z.X.toSchPseudofunctor Z₁.X.toSchPseudofunctor j.left)
    (hjc : HodgeAtoms.Stack.IsClosedImmersion j.left)
    (hjp : IsProperMorphismDMStacks hZ₁ hZ j)
    (κ : (w₁.left ≫ j.left : W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) ≅ w.left)
    {F₀ X₀ : StackInGroupoids.{0}} {f : StackInGroupoids.Hom F₀ X₀}
    {N : StackFiniteLocallyFreeModule F₀} (ν : StackConormalSurjection f N) {c : ℕ}
    (hN : ∀ (x : F₀.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = c)
    (pW : StackInGroupoids.Hom W.X F₀) (pZ : StackInGroupoids.Hom Z.X X₀)
    (cell : (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW) ≫
        (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ))
    (cartesian : IsTwoCartesian pW w.left f pZ)
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) pZ)
    (closed : HodgeAtoms.Stack.IsClosedImmersion f)
    (G : NormalConeEmbeddingInBundle w hW c (stackFiniteLocallyFree_pullback pW N))
    (hG : G.IsInducedBy pZ cell ν) :
    ∃ (cell₁ : (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW) ≫
        (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor from w₁.left) ≫
        (show Z₁.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from j.left.vcomp pZ))
      (G₁ : NormalConeEmbeddingInBundle w₁ hW c (stackFiniteLocallyFree_pullback pW N)),
      IsTwoCartesian pW w₁.left f (j.left.vcomp pZ) ∧
      IsRepresentableWith (HoldsViaSome @Smooth) (j.left.vcomp pZ) ∧
      G₁.IsInducedBy (j.left.vcomp pZ) cell₁ ν ∧
      ∀ (a : ℤ) (x : rationalChowGroup Z₁.X a),
        normalConeBundleVirtualPullback G hZ a (chowProperPushforward k a hZ₁ hZ j hjp x) =
          normalConeBundleVirtualPullback G₁ hZ₁ a x := by
  classical
  have hjFF : ∀ b : LocallyDiscrete AlgebraicGeometry.Schemeᵒᵖ,
      (j.left.app b).toFunctor.Full ∧ (j.left.app b).toFunctor.Faithful :=
    fun S => (isClosedImmersion_fibrewise_fullyFaithful j.left hjc S.as.unop).symm
  have hfFF : ∀ b : LocallyDiscrete AlgebraicGeometry.Schemeᵒᵖ,
      (f.app b).toFunctor.Full ∧ (f.app b).toFunctor.Faithful :=
    fun S => (isClosedImmersion_fibrewise_fullyFaithful f closed S.as.unop).symm
  have hlp : (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from
      ((𝟙 W.toOver : StackOver.Hom W W).left).vcomp pW) ≅ pW :=
    λ_ (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW)
  -- The square `(id W, w₁, w, j)` is 2-Cartesian because `j` is fully faithful.
  have hS1 : IsTwoCartesian ((𝟙 W.toOver : StackOver.Hom W W).left) w₁.left w.left j.left :=
    isTwoCartesian_id_of_fullyFaithful w₁.left j.left hjFF κ
  -- Paste with the given Cartesian square.
  have hcart1 : IsTwoCartesian pW w₁.left f (j.left.vcomp pZ) := by
    have h := isTwoCartesian_paste_left (top' := ((𝟙 W.toOver : StackOver.Hom W W).left).vcomp pW)
      (bottom' := j.left.vcomp pZ) cartesian hS1 rfl rfl
    exact isTwoCartesian_of_iso_top_bot hlp (Iso.refl _) h
  -- `j` is representable smooth (it is a representable open immersion) and flat of
  -- pure relative dimension zero.
  have hjSmooth : IsRepresentableWith (HoldsViaSome @Smooth) j.left := by
    have he := isRepresentableWith_etale_of_representableOpenImmersion hj
    refine ⟨he.1, he.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := he.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  have hjSmoothZ : IsRepresentableWith (HoldsViaSome @Smooth) (j.left.vcomp pZ) :=
    compositionRepresentableSmooth j.left pZ hjSmooth smooth
  obtain ⟨hjFlat, hjPure⟩ := representableOpenImmersion_flat_pure_zero j.left hj
  obtain ⟨hidWflat, hidWpure, hidWid⟩ := rationalChowFlatPullback_id W hW
  obtain ⟨hidZ1flat, hidZ1pure, hidZ1id⟩ := rationalChowFlatPullback_id Z₁ hZ₁
  -- The cell of `hS1` supplied by cartesianness, with its lift equivalence.
  obtain ⟨cellp, hcellp⟩ := hS1.exists_lift_isEquivalence
  -- The given cell also has lift equivalence, since `f` is fibrewise fully faithful.
  have hbase : ∀ b : AlgebraicGeometry.Schemeᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift f pZ pW w.left cell).app ⟨b⟩).toFunctor.IsEquivalence :=
    isEquivalence_lift_of_isTwoCartesian_cell cartesian hfFF cell
  let α : (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from
      ((𝟙 W.toOver : StackOver.Hom W W).left).vcomp pW) ≅
      (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW) := hlp
  let β : (show Z₁.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from j.left.vcomp pZ) ≅
      (show Z₁.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from j.left.vcomp pZ) := Iso.refl _
  obtain ⟨cell₁, hcell₁⟩ := exists_pasted_cell (C := SchPseudofunctor)
    (q := (show W.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor from
      ((𝟙 W.toOver : StackOver.Hom W W).left)))
    (pW := (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW))
    (f := (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f))
    (i := (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left))
    (pZ := (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ))
    (i₁ := (show W.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor from w₁.left))
    (p := (show Z₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from j.left)) α β cell cellp
  -- The induced embedding after smooth base change along `j`.
  obtain ⟨G₁, hG₁⟩ := exists_isInducedBy_of_smooth_base_change (cell₁ := cell₁) hbase smooth hN ν G
    j (𝟙 W.toOver) cellp hcellp hjSmooth hZ hZ₁ α β
  -- The identity square `(id Z₁, id Z₁, j, j)` is 2-Cartesian.
  have hsqid : IsTwoCartesian ((𝟙 Z₁.toOver : StackOver.Hom Z₁ Z₁).left)
      ((𝟙 Z₁.toOver : StackOver.Hom Z₁ Z₁).left) j.left j.left :=
    isTwoCartesian_id_of_fullyFaithful (𝟙 Z₁.X.toSchPseudofunctor) j.left hjFF
      (λ_ (show Z₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from j.left))
  refine ⟨cell₁, G₁, hcart1, hjSmoothZ, hG₁, fun a x => ?_⟩
  have hcomp := normalConeBundleVirtualPullback_flatPullback_of_isInducedBy (cell₁ := cell₁)
    hbase closed smooth G hG j (𝟙 W.toOver) cellp hcellp hjSmooth hZ₁ α β hcell₁
    G₁ hG₁ hZ 0 hjFlat hjPure hidWflat hidWpure a
    (chowProperPushforward k a hZ₁ hZ j hjp x)
  have hbc := chowProperPushforward_flatPullback_of_isTwoCartesian hZ₁ hZ hZ₁ hZ₁
    j hjp j hjFlat 0 hjPure (𝟙 Z₁.toOver) hidZ1flat hidZ1pure (𝟙 Z₁.toOver)
    (dmStackProperIdentity Z₁ hZ₁) hsqid a
  have hflatpush : rationalChowFlatPullback hZ₁ hZ j hjFlat 0 hjPure a
        (chowProperPushforward k a hZ₁ hZ j hjp x) =
      rationalChowReindex (Int.add_zero a).symm x := by
    have hbcx := LinearMap.congr_fun hbc x
    simp only [LinearMap.comp_apply] at hbcx
    rw [hbcx]
    have hid := LinearMap.congr_fun (chowProperPushforward_id k (a + ((0 : ℕ) : ℤ)) hZ₁).2
      (rationalChowFlatPullback hZ₁ hZ₁ (𝟙 Z₁.toOver) hidZ1flat 0 hidZ1pure a x)
    simp only [LinearMap.id_apply] at hid
    refine hid.trans ?_
    refine Eq.trans ?_ (congrArg (fun y => rationalChowReindex (Int.add_zero a).symm y)
      (hidZ1id a x))
    exact ((rationalChowReindex_trans _ _ _).trans (rationalChowReindex_self _ _)).symm
  have vp_reindex : ∀ {m n : ℤ} (h : m = n) (z : rationalChowGroup Z₁.X m),
      normalConeBundleVirtualPullback G₁ hZ₁ n (rationalChowReindex (X := Z₁.X) h z) =
        rationalChowReindex (X := W.X) (show m - (c : ℤ) = n - (c : ℤ) by omega)
          (normalConeBundleVirtualPullback G₁ hZ₁ m z) := by
    intro m n h z
    subst h
    rw [rationalChowReindex_rfl, rationalChowReindex_rfl]
  have hflatidW : ∀ (e : a - (c : ℤ) + ((0 : ℕ) : ℤ) = a + ((0 : ℕ) : ℤ) - (c : ℤ)),
      rationalChowReindex e (rationalChowFlatPullback hW hW (𝟙 W.toOver) hidWflat 0
        hidWpure (a - (c : ℤ))
        (normalConeBundleVirtualPullback G hZ a (chowProperPushforward k a hZ₁ hZ j hjp x))) =
      rationalChowReindex (show a - (c : ℤ) = a + ((0 : ℕ) : ℤ) - (c : ℤ) by ring)
        (normalConeBundleVirtualPullback G hZ a (chowProperPushforward k a hZ₁ hZ j hjp x)) := by
    intro e
    have h1 : rationalChowFlatPullback hW hW (𝟙 W.toOver) hidWflat 0 hidWpure (a - (c : ℤ))
          (normalConeBundleVirtualPullback G hZ a (chowProperPushforward k a hZ₁ hZ j hjp x)) =
        rationalChowReindex (Int.add_zero (a - (c : ℤ))).symm
          (normalConeBundleVirtualPullback G hZ a (chowProperPushforward k a hZ₁ hZ j hjp x)) := by
      refine Eq.trans ?_ (congrArg
        (fun y => rationalChowReindex (Int.add_zero (a - (c : ℤ))).symm y)
        (hidWid (a - (c : ℤ)) _))
      exact ((rationalChowReindex_trans _ _ _).trans (rationalChowReindex_self _ _)).symm
    exact (congrArg (fun y => rationalChowReindex e y) h1).trans (rationalChowReindex_trans _ _ _)
  apply rationalChowReindex_injective (X := W.X)
    (show a - (c : ℤ) = a + ((0 : ℕ) : ℤ) - (c : ℤ) by ring)
  calc rationalChowReindex (show a - (c : ℤ) = a + ((0 : ℕ) : ℤ) - (c : ℤ) by ring)
        (normalConeBundleVirtualPullback G hZ a (chowProperPushforward k a hZ₁ hZ j hjp x))
      = rationalChowReindex (show a - (c : ℤ) + ((0 : ℕ) : ℤ) =
            a + ((0 : ℕ) : ℤ) - (c : ℤ) by ring)
          (rationalChowFlatPullback hW hW (𝟙 W.toOver) hidWflat 0 hidWpure (a - (c : ℤ))
            (normalConeBundleVirtualPullback G hZ a (chowProperPushforward k a hZ₁ hZ j hjp x))) :=
        (hflatidW _).symm
    _ = normalConeBundleVirtualPullback G₁ hZ₁ (a + ((0 : ℕ) : ℤ))
          (rationalChowFlatPullback hZ₁ hZ j hjFlat 0 hjPure a
            (chowProperPushforward k a hZ₁ hZ j hjp x)) := hcomp
    _ = normalConeBundleVirtualPullback G₁ hZ₁ (a + ((0 : ℕ) : ℤ))
          (rationalChowReindex (Int.add_zero a).symm x) := by rw [hflatpush]
    _ = rationalChowReindex (show a - (c : ℤ) = a + ((0 : ℕ) : ℤ) - (c : ℤ) by ring)
          (normalConeBundleVirtualPullback G₁ hZ₁ a x) :=
        vp_reindex (Int.add_zero a).symm x

end HodgeAtoms
