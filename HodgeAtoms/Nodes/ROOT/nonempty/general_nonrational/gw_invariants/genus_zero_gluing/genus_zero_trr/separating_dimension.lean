module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_dimension.scheme
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.etale_smooth_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_over_c_independence
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.strict_transform_closed_substack
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_comp_of_flat
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_regular_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.of_moduli_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.fibre_rank
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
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

/-- A map over the base between stacks, given on smooth atlases by a map of schemes, commutes with the structure maps
of the atlases. -/
theorem atlasStr_eq_comp_of_iso {X Y : StackOver S₀} (f : StackOver.Hom X Y) (a : SmoothAtlas X.X.toSchPseudofunctor)
    (c : SmoothAtlas Y.X.toSchPseudofunctor) (w : a.U ⟶ c.U)
    (e : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (a.map.vcomp f.left) ((schemeStackMap w).vcomp c.map))) :
    X.atlasStr a = w ≫ Y.atlasStr c := by
  obtain ⟨e⟩ := e
  have hf : f.left.vcomp Y.toBase = X.toBase := Over.w f
  have h : a.map.vcomp X.toBase = (schemeStackMap w).vcomp (c.map.vcomp Y.toBase) := by
    rw [← hf]
    refine HodgeAtoms.hom_schemeStack_eq_of_iso ?_
    exact (@Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ a.map f.left Y.toBase).symm ≪≫
      @Bicategory.whiskerRightIso SchPseudofunctor.{0} _ _ _ _ _ _ e Y.toBase ≪≫
      @Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ (schemeStackMap w) c.map Y.toBase
  rw [vcomp_eq_schemeStackMap_atlasStr, vcomp_eq_schemeStackMap_atlasStr, ← schemeStackMap_comp_eq] at h
  exact strictTransform_schemeStackMap_injective h

/-- The total space of a flat family of curves over a smooth stack of dimension `b` has an étale surjective chart that
is smooth of relative dimension `b + 1` over the complex numbers; if `b` is negative the chart is empty. -/
theorem exists_etale_atlas_smoothOfRelativeDimension_succ {T B : StackOver S₀} {b : ℤ} (hT : IsSeparatedDMFiniteType T)
    (hB : IsSeparatedDMFiniteType B) (dB : SmoothAlgebraicStackOfDimension B b) (sT : IsSmoothOver T)
    (ρ : StackOver.Hom T B) (hρ : IsFlatMorphismDMStacks ρ.left) (h1 : IsPureRelativeDimensionDMStacks ρ.left 1) :
    ∃ c : SmoothAtlas T.X.toSchPseudofunctor, IsRepresentableWith (HoldsViaSome @Etale) c.map ∧
      ((∃ n : ℕ, b = n ∧ SmoothOfRelativeDimension (n + 1) (T.atlasStr c)) ∨ IsEmpty c.U) := by
  obtain ⟨UB, pB, hBE, hBS⟩ := hB.1.exists_etale_atlas
  let cB : SmoothAtlas B.X.toSchPseudofunctor := ⟨UB, pB, isRepresentableWith_smooth_of_etale hBE, hBS⟩
  obtain ⟨⟨U, p, hpE, hpS⟩, hp⟩ := h1 UB pB
  have hw1 := hp U p hpE hpS
  have hwf := hρ.flat_of_test_atlas UB pB U p hpE hpS
  have hws := delta_flat_strongTrans_eq_schemeStackMap
    (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} ρ.left pB))
  generalize yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj UB)
    (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} ρ.left pB))) = w at hw1 hwf hws
  let q : StackInGroupoids.Hom (twoFibreProductStack ρ.left pB) T.X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} ρ.left pB
  let p' : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack ρ.left pB) := p
  have hqE : IsRepresentableWith (HoldsViaSome @Etale) q := isRepresentableEtale_twoFiberProduct_fst hBE T.X.isGroupoid ρ.left
  have hqS : IsRepresentableWith (HoldsViaSome @Surjective) q :=
    twoFiberProductFst_isRepresentableWith_gen ρ.left pB T.X.isGroupoid (schemeStack UB).isGroupoid hBS
  have haE : IsRepresentableWith (HoldsViaSome @Etale) (p'.vcomp q) := compositionRepresentableEtale p' q hpE hqE
  let c : SmoothAtlas T.X.toSchPseudofunctor := ⟨U, p'.vcomp q, isRepresentableWith_smooth_of_etale haE,
    compositionRepresentableSurjective p' q hpE hpS hqS⟩
  refine ⟨c, haE, ?_⟩
  have hstr : T.atlasStr c = w ≫ B.atlasStr cB := by
    refine atlasStr_eq_comp_of_iso ρ c cB w ?_
    rw [← hws]
    exact ⟨@Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ p q ρ.left ≪≫
      @Bicategory.whiskerLeftIso SchPseudofunctor.{0} _ _ _ _ p _ _ (twoFibreProductComm.{0, 1} ρ.left pB) ≪≫
      (@Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ p
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} ρ.left pB) pB).symm⟩
  have : LocallyOfFiniteType (B.atlasStr cB) := atlasStr_locallyOfFiniteType_of_isFiniteTypeStack hB.2.2 cB
  rcases lt_or_ge b 0 with hb | hb
  · right
    have := isEmpty_atlas_of_hasDimensionAt_neg dB.1 hB.2.2 cB hBE hBS dB.2.2 hb
    exact Function.isEmpty (β := cB.U) w
  · left
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    refine ⟨n, rfl, ?_⟩
    have h2 : SmoothOfRelativeDimension n (B.atlasStr cB) :=
      smoothOfRelativeDimension_of_atlas dB.1 _ cB.map (vcomp_eq_schemeStackMap_atlasStr cB) hBE hBS
        ((isSmoothOver_iff_forall_atlas B dB.1).mp dB.2.1 cB) rfl dB.2.2
    have hsm : Smooth (T.atlasStr c) := (isSmoothOver_iff_forall_atlas T hT.1.isAlgebraicStack).mp sT c
    rw [hstr] at hsm ⊢
    have : LocallyOfFiniteType w := locallyOfFiniteType_of_comp w (B.atlasStr cB)
    exact (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).2 ⟨hsm,
      pureRelativeDimension_comp_of_flat w _ 1 n hwf inferInstance inferInstance hw1
        ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).1 h2).2⟩

/-- A stack with an étale surjective chart that is smooth of relative dimension `m` over the complex numbers has
dimension `m` at every geometric point. -/
theorem hasDimensionAt_of_smoothOfRelativeDimension_atlas {N : StackOver S₀} (a : SmoothAtlas N.X.toSchPseudofunctor)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a.map) {m : ℤ}
    (hm : Nonempty a.U → ∃ n : ℕ, m = n ∧ SmoothOfRelativeDimension n (N.atlasStr a)) (x : GeometricPoint N.X) :
    HasDimensionAt N x m := by
  obtain ⟨ι, ⟨φ⟩⟩ := a.lift_geometricPoint x.K ((x.point.app ⟨op (Spec (.of x.K))⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩)
  obtain ⟨n, rfl, hn⟩ := hm ⟨ι (IsLocalRing.closedPoint x.K)⟩
  have : Smooth (N.atlasStr a) := SmoothOfRelativeDimension.smooth n _
  refine hasDimensionAt_of_etale_atlas_lift N (Over.mk (N.atlasStr a))
    (Over.homMk a.map (vcomp_eq_schemeStackMap_atlasStr a)) ?_ ha a.isSurjective x ι φ n ?_
  · exact (inferInstance : LocallyOfFiniteType (N.atlasStr a))
  · rw [← tauCeti_topologicalKrullDimAt_eq_stacks]
    exact topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_specField (N.atlasStr a) hn _

/-- **The dimension of the nodes.** An open part of a smooth substack that is regularly embedded with codimension two
in a smooth family of curves has dimension one less than the base of the family. -/
theorem smoothOfDimension_of_regular_in_curve {S N T B : StackOver S₀} {b : ℤ} (hS : IsSeparatedDMFiniteType S)
    (hN : IsSeparatedDMFiniteType N) (hT : IsSeparatedDMFiniteType T) (hB : IsSeparatedDMFiniteType B)
    (dB : SmoothAlgebraicStackOfDimension B b) (sT : IsSmoothOver T) (sN : IsSmoothOver N) (ρ : StackOver.Hom T B)
    (hρ : IsFlatMorphismDMStacks ρ.left) (h1 : IsPureRelativeDimensionDMStacks ρ.left 1) (σ : StackOver.Hom S N)
    (hσ : representableOpenImmersion N.X.toSchPseudofunctor S.X.toSchPseudofunctor σ.left)
    (i : StackOver.Hom N T) (hi : IsStackRegularClosedImmersionOfCodimension 2 i.left) :
    SmoothAlgebraicStackOfDimension S (b - 1) := by
  have hσ' : σ.left.vcomp N.toBase = S.toBase := Over.w σ
  refine smoothAlgebraicStackOfDimension_of_representableEtale (Z := N) σ.left ⟨eqToIso hσ'⟩
    (isRepresentableWith_etale_of_representableOpenImmersion hσ) hS.1.isAlgebraicStack
    ⟨hN.1.isAlgebraicStack, sN, ?_⟩
  obtain ⟨c, hcE, hc⟩ := exists_etale_atlas_smoothOfRelativeDimension_succ hT hB dB sT ρ hρ h1
  obtain ⟨hcl, -, -⟩ := (isStackRegularClosedImmersionOfCodimension_iff 2 i.left).mp hi
  obtain ⟨Q, j, hj, q, hsq, hqE, hqS, hqsm⟩ := exists_isClosedImmersion_chart hcl c hcE c.isSurjective
  have : AlgebraicGeometry.IsClosedImmersion j := hj
  let a : SmoothAtlas N.X.toSchPseudofunctor := ⟨Q, q, hqsm, hqS⟩
  have hstr : N.atlasStr a = j ≫ T.atlasStr c := atlasStr_eq_comp_of_iso i a c j hsq.twoCell
  have hreg : j.ker.IsLocallyRegular 2 := Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion.mp
    (isRegularImmersion_of_isStackRegularClosedImmersionOfCodimension_smooth hi c.map c.isSmooth j q hsq)
  have hsm : Smooth (N.atlasStr a) := (isSmoothOver_iff_forall_atlas N hN.1.isAlgebraicStack).mp sN a
  refine hasDimensionAt_of_smoothOfRelativeDimension_atlas a hqE ?_
  rintro ⟨z⟩
  rcases hc with ⟨n, rfl, hn⟩ | he
  · rw [hstr] at hsm ⊢
    obtain ⟨h2, h3⟩ := smoothOfRelativeDimension_sub_of_isLocallyRegular j hreg (T.atlasStr c) (m := n + 1)
    have := h3 ⟨z⟩
    exact ⟨n + 1 - 2, by omega, h2⟩
  · exact (he.false (j z)).elim

end HodgeAtoms
