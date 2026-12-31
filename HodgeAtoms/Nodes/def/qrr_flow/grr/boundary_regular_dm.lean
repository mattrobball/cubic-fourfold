module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import StacksFrontier.Topology.Dimension.Krull
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.fiberwise_equiv_two_cartesian_square
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_over_c_independence
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition.dimension_independence
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.smooth_chart_str
import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cartier
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.MovingFamilyClosedPoints
import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.LocalFiniteness

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack

set_option linter.style.haveILetI false

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The structure map of any smooth atlas of a finite-type stack over `Spec ℂ` is locally of
finite type. This is the descent argument of
`isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack`, keeping local finite typeness instead
of local Noetherianness of the atlas scheme. -/
theorem atlasStr_locallyOfFiniteType_of_isFiniteTypeStack
    {𝒳 : StackOver (Spec (CommRingCat.of ℂ))}
    (h𝒳 : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) :
    LocallyOfFiniteType (𝒳.atlasStr A) := by
  obtain ⟨_, A₀, -, hA₀_lft⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff 𝒳).mp h𝒳
  obtain ⟨R, π, hv_sm, hv_surj⟩ :=
    SmoothAtlas.atlasPullback_smooth_surj_etale_presentation 𝒳.X A₀ A.map
  let v : π.U ⟶ A.U := yoneda.preimage (π.a ≫ R.toBase)
  let w : π.U ⟶ A₀.U := yoneda.preimage (π.a ≫ R.toSource)
  have hv : yoneda.map v = π.a ≫ R.toBase := yoneda.map_preimage _
  have hw : yoneda.map w = π.a ≫ R.toSource := yoneda.map_preimage _
  have hw_sm : Smooth w :=
    (holdsViaEvery_iff_forall R.toSource).mp
      ((holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl)
        R.isAlgebraicSpace R.toSource).mp
        (holdsViaSome_smooth_toSource R (schemeStack A₀.U).isGroupoid A.isSmooth)) π
  let x := π.a.app (op π.U) (𝟙 π.U)
  let d := (R.equiv (op π.U)).obj
    (show ULift.{1} (Discrete (R.space.obj (op π.U))) from ⟨⟨x⟩⟩)
  have hb : d.snd = (show ULift.{1} (Discrete (π.U ⟶ A.U)) from ⟨⟨v⟩⟩) := by
    refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U) (op π.U)).injective ?_
    exact (congrArg (fun n : yoneda.obj π.U ⟶ yoneda.obj A.U =>
      n.app (op π.U) (𝟙 π.U)) hv).symm.trans (Category.id_comp v)
  have hs : d.fst = (show ULift.{1} (Discrete (π.U ⟶ A₀.U)) from ⟨⟨w⟩⟩) := by
    refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A₀.U) (op π.U)).injective ?_
    exact (congrArg (fun n : yoneda.obj π.U ⟶ yoneda.obj A₀.U =>
      n.app (op π.U) (𝟙 π.U)) hw).symm.trans (Category.id_comp w)
  have e : (A₀.map.app ⟨op π.U⟩).toFunctor.obj
      (show ULift.{1} (Discrete (π.U ⟶ A₀.U)) from ⟨⟨w⟩⟩) ≅
    (A.map.app ⟨op π.U⟩).toFunctor.obj
      (show ULift.{1} (Discrete (π.U ⟶ A.U)) from ⟨⟨v⟩⟩) :=
    (eqToIso (congrArg (A₀.map.app ⟨op π.U⟩).toFunctor.obj hs)).symm ≪≫ d.iso ≪≫
      eqToIso (congrArg (A.map.app ⟨op π.U⟩).toFunctor.obj hb)
  have hcomp : w ≫ 𝒳.atlasStr A₀ = v ≫ 𝒳.atlasStr A :=
    (StacksBridge.str_atlasMap 𝒳 A₀ π.U w).symm.trans
      ((StacksBridge.str_eq_of_hom 𝒳 e.hom).trans (StacksBridge.str_atlasMap 𝒳 A π.U v))
  have : Smooth v := hv_sm
  have : Surjective v := hv_surj
  have : Smooth w := hw_sm
  have : LocallyOfFiniteType (𝒳.atlasStr A₀) := hA₀_lft
  have : LocallyOfFiniteType (v ≫ 𝒳.atlasStr A) :=
    hcomp ▸ (inferInstance : LocallyOfFiniteType (w ≫ 𝒳.atlasStr A₀))
  exact Stacks.AlgebraicGeometry.locallyOfFiniteType_of_comp_of_fppf v (𝒳.atlasStr A)

/-- Every point of a scheme in universe `0` is the image of the closed point under a morphism
from the spectrum of an algebraically closed field (the algebraic closure of the residue field
of an affine neighbourhood). -/
theorem exists_geometric_lift {U : Scheme.{0}} (x : U) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (ι : Spec (CommRingCat.of K) ⟶ U),
      ι.base (IsLocalRing.closedPoint K) = x := by
  obtain ⟨R, f, _hf, y, hy⟩ := U.exists_Spec_apply_eq x
  haveI : y.asIdeal.IsPrime := y.isPrime
  let K := AlgebraicClosure (FractionRing (R ⧸ y.asIdeal))
  let φ : R →+* K :=
    (algebraMap (FractionRing (R ⧸ y.asIdeal)) K).comp
      ((algebraMap (R ⧸ y.asIdeal) (FractionRing (R ⧸ y.asIdeal))).comp
        (Ideal.Quotient.mk y.asIdeal))
  refine ⟨K, inferInstance, inferInstance, Spec.map (CommRingCat.ofHom φ) ≫ f, ?_⟩
  have hmax : IsLocalRing.maximalIdeal K = ⊥ := by
    ext a
    simp [IsLocalRing.mem_maximalIdeal, isUnit_iff_ne_zero]
  have hinjK : Function.Injective (algebraMap (FractionRing (R ⧸ y.asIdeal)) K) :=
    RingHom.injective _
  have hinjF : Function.Injective
      (algebraMap (R ⧸ y.asIdeal) (FractionRing (R ⧸ y.asIdeal))) :=
    IsFractionRing.injective _ _
  have hψ : ∀ {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B),
      Function.Injective ψ → Ideal.comap ψ (⊥ : Ideal B) = ⊥ := by
    intro A B _ _ ψ hinj
    ext a
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    constructor
    · intro h
      have h0 : ψ a = ψ 0 := by rw [map_zero]; exact h
      exact hinj h0
    · intro h; rw [h, map_zero]
  have hker : Ideal.comap φ (IsLocalRing.maximalIdeal K) = y.asIdeal := by
    rw [hmax]
    have comap_comp : ∀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
        (g : B →+* C) (f : A →+* B) (I : Ideal C),
        Ideal.comap (g.comp f) I = Ideal.comap f (Ideal.comap g I) := by
      intro A B C _ _ _ g f I
      ext a
      simp [Ideal.mem_comap]
    show Ideal.comap ((algebraMap (FractionRing (R ⧸ y.asIdeal)) K).comp
      ((algebraMap (R ⧸ y.asIdeal) (FractionRing (R ⧸ y.asIdeal))).comp
        (Ideal.Quotient.mk y.asIdeal))) ⊥ = y.asIdeal
    rw [comap_comp, hψ _ hinjK, comap_comp, hψ _ hinjF]
    ext a
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem
  show f.base ((Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint K)) = x
  rw [← hy]
  congr 1
  apply PrimeSpectrum.ext
  show (IsLocalRing.closedPoint K).comap φ = y.asIdeal
  rw [PrimeSpectrum.comap]
  exact hker

set_option backward.isDefEq.respectTransparency false in
/-- Measuring the dimension of a stack at a geometric point on an étale atlas: if `𝒳` has
dimension `e` at every geometric point and `ι` lifts a point `x` of the atlas scheme from an
algebraically closed field, then the local topological dimension of the atlas scheme at `x`
is a natural number `m` with `e = m`. -/
theorem exists_topologicalKrullDimAt_eq_of_atlas_point
    {𝒳 : StackOver (Spec (CommRingCat.of ℂ))} (h𝒳 : IsAlgebraicStack 𝒳.X)
    {U : Scheme.{0}} (f : U ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType f]
    (a : StackInGroupoids.Hom (schemeStack U) 𝒳.X)
    (hcomm : a.vcomp 𝒳.toBase = schemeStackMap f)
    (ha_et : IsRepresentableWith (HoldsViaSome @Etale) a)
    (ha_surj : IsRepresentableWith (HoldsViaSome @Surjective) a)
    {e : ℤ} (hdim : ∀ x : GeometricPoint 𝒳.X, HasDimensionAt 𝒳 x e)
    {K : Type} [Field K] [IsAlgClosed K] (ι : Spec (CommRingCat.of K) ⟶ U) (x : U)
    (hι : ι.base (IsLocalRing.closedPoint K) = x) :
    ∃ m : ℕ, Stacks.topologicalKrullDimAt U x = ((m : ℕ∞) : WithBot ℕ∞) ∧ e = (m : ℤ) := by
  let ξ : GeometricPoint 𝒳.X :=
    { K := K
      point := HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι) ≫ a }
  let φ : (a.app (.mk (op (Spec (CommRingCat.of K))))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
          (op (Spec (CommRingCat.of K)))).symm ι) ≅
      (ξ.point.app (.mk (op (Spec (CommRingCat.of K))))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of K)))
          (op (Spec (CommRingCat.of K)))).symm (𝟙 _)) :=
    eqToIso (congrArg ((a.app (.mk (op (Spec (CommRingCat.of K))))).toFunctor.obj)
      (ULift.ext (Discrete.ext (Category.id_comp ι).symm)))
  let p : StackOver.Hom ⟨schemeStack U, schemeStackMap f⟩ 𝒳 := Over.homMk a hcomm
  have hlft : LocallyOfFiniteType (Over.mk f).hom := inferInstanceAs (LocallyOfFiniteType f)
  obtain ⟨m, hm, hme⟩ := topologicalKrullDimAt_eq_of_hasDimensionAt_etale_atlas 𝒳 h𝒳
    (Over.mk f) p hlft ha_et ha_surj ξ (hdim ξ) ι φ
  have hm' : Stacks.topologicalKrullDimAt U (ι.base (IsLocalRing.closedPoint K)) =
      ((m : ℕ∞) : WithBot ℕ∞) := hm
  rw [hι] at hm'
  exact ⟨m, hm', hme⟩

set_option backward.isDefEq.respectTransparency false in
/-- An atlas scheme which is smooth over `Spec ℂ` and measures the constant dimension `e = n`
of the stack at every geometric point is smooth of relative dimension `n`. -/
theorem smoothOfRelativeDimension_of_atlas
    {𝒳 : StackOver (Spec (CommRingCat.of ℂ))} (h𝒳 : IsAlgebraicStack 𝒳.X)
    {U : Scheme.{0}} (f : U ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType f]
    (a : StackInGroupoids.Hom (schemeStack U) 𝒳.X)
    (hcomm : a.vcomp 𝒳.toBase = schemeStackMap f)
    (ha_et : IsRepresentableWith (HoldsViaSome @Etale) a)
    (ha_surj : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (hsm : Smooth f)
    {e : ℤ} {n : ℕ} (he : e = (n : ℤ))
    (hdim : ∀ x : GeometricPoint 𝒳.X, HasDimensionAt 𝒳 x e) :
    SmoothOfRelativeDimension n f := by
  rw [TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq]
  refine ⟨hsm, fun x hx => ?_⟩
  obtain ⟨K, instK, instKalg, ι, hι⟩ := exists_geometric_lift x
  letI := instK
  letI := instKalg
  obtain ⟨m, hm, hme⟩ := exists_topologicalKrullDimAt_eq_of_atlas_point h𝒳 f a hcomm
    ha_et ha_surj hdim ι x hι
  have hmn : m = n := by
    have h : (m : ℤ) = (n : ℤ) := by rw [← hme, he]
    exact_mod_cast h
  rw [← Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point f x hx,
    hm, hmn]
  rfl

/-- If a stack has negative dimension `e` at every geometric point, then every étale atlas
scheme of it is empty (a point of the atlas would give a geometric point of dimension a
natural number). -/
theorem isEmpty_atlas_of_hasDimensionAt_neg
    {𝒳 : StackOver (Spec (CommRingCat.of ℂ))} (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ha_et : IsRepresentableWith (HoldsViaSome @Etale) A.map)
    (ha_surj : IsRepresentableWith (HoldsViaSome @Surjective) A.map)
    {e : ℤ} (hdim : ∀ x : GeometricPoint 𝒳.X, HasDimensionAt 𝒳 x e) (he : e < 0) :
    IsEmpty A.U := by
  by_contra hne
  rw [not_isEmpty_iff] at hne
  obtain ⟨x0⟩ := hne
  haveI : Nonempty A.U := ⟨x0⟩
  haveI : LocallyOfFiniteType (𝒳.atlasStr A) :=
    atlasStr_locallyOfFiniteType_of_isFiniteTypeStack hft A
  haveI : JacobsonSpace A.U := LocallyOfFiniteType.jacobsonSpace (𝒳.atlasStr A)
  obtain ⟨x, _, _hx⟩ := Stacks.AlgebraicGeometry.exists_isClosed_singleton_mem
    (S := (Set.univ : Set A.U)) Set.univ_nonempty isClosed_univ
  obtain ⟨K, instK, instKalg, ι, hι⟩ := exists_geometric_lift x
  letI := instK
  letI := instKalg
  obtain ⟨m, -, hm⟩ := exists_topologicalKrullDimAt_eq_of_atlas_point h𝒳 (𝒳.atlasStr A)
    A.map (vcomp_eq_schemeStackMap_atlasStr A) ha_et ha_surj hdim ι x hι
  omega

set_option backward.isDefEq.respectTransparency false in
/-- Pulling a stack closed immersion back to a smooth atlas of the target: there is a scheme
closed immersion `j₀` into the atlas scheme and a 2-Cartesian square over the closed
immersion and the atlas, whose top map is representable étale, surjective and smooth whenever
the atlas itself is representable étale and surjective. -/
theorem exists_isClosedImmersion_chart {Z X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom Z X} (hi : IsClosedImmersion i)
    (c : SmoothAtlas X.toSchPseudofunctor)
    (hc_et : IsRepresentableWith (HoldsViaSome @Etale) c.map)
    (hc_surj : IsRepresentableWith (HoldsViaSome @Surjective) c.map) :
    ∃ (Q : Scheme.{u}) (j₀ : Q ⟶ c.U) (_ : AlgebraicGeometry.IsClosedImmersion j₀)
      (b : StackInGroupoids.Hom (schemeStack Q) Z),
      IsTwoCartesian b (schemeStackMap j₀) i c.map ∧
        IsRepresentableWith (HoldsViaSome @Etale) b ∧
        IsRepresentableWith (HoldsViaSome @Surjective) b ∧
        IsRepresentableWith (HoldsViaSome @Smooth) b := by
  obtain ⟨R, hR⟩ := hi.exists_spaceRep c.U c.map
  have hrepBase : yoneda.relativelyRepresentable R.toBase := hR.rep
  let g_id : yoneda.obj c.U ⟶ yoneda.obj c.U := 𝟙 _
  let Q : Scheme.{u} := hrepBase.pullback g_id
  let j₀ : Q ⟶ c.U := hrepBase.snd g_id
  have hpb : IsPullback (hrepBase.fst g_id) (yoneda.map j₀) R.toBase g_id :=
    hrepBase.isPullback g_id
  have hj : AlgebraicGeometry.IsClosedImmersion j₀ :=
    hR.property g_id (hrepBase.fst g_id) j₀ hpb
  haveI : AlgebraicGeometry.IsClosedImmersion j₀ := hj
  haveI : IsIso (hrepBase.fst g_id) := hpb.isIso_fst_of_isIso
  let eZ : yoneda.obj Q ≅ R.space := asIso (hrepBase.fst g_id)
  have heZ : eZ.hom ≫ R.toBase = yoneda.map j₀ := by
    simpa [eZ, g_id] using hpb.w
  let thinDiscrete : ∀ (Q' : SchemePresheaf.{u}) (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q').obj b) (k l : x ⟶ y),
      k = l := by
    intro Q' b x y k l
    let x' : ULift.{u + 1} (Discrete (Q'.obj b.as)) := x
    let y' : ULift.{u + 1} (Discrete (Q'.obj b.as)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
  have thinR : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} i c.map).obj b) (k l : x ⟶ y),
      k = l := by
    intro b x y k l
    let _ := R.isEquivalence b.as
    exact (R.equiv b.as).asEquivalence.inverse.map_injective (thinDiscrete R.space b _ _ _ _)
  let eCStrong : (schemeStack Q).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
    HodgeAtoms.Stack.ofPresheafHom eZ.hom
  let vR : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} i c.map := {
    app b := (R.equiv b.as).toCatHom
    naturality u := Cat.Hom.isoMk (R.naturality u.as)
    naturality_naturality _ := by ext x; exact thinR _ _ _ _ _
    naturality_id _ := by ext x; exact thinR _ _ _ _ _ }
  let rC : (schemeStack Q).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} i c.map := eCStrong ≫ vR
  let b : (schemeStack Q).toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
    rC ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i c.map
  let cStrong : (schemeStack Q).toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map j₀)
  have hSndObj : ∀ (b' : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (schemeStack Q).toSchPseudofunctor.obj b'),
      ((rC ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i c.map).app b').toFunctor.obj x =
        (cStrong.app b').toFunctor.obj x := by
    intro b' x
    have hx : pt (yoneda.obj c.U)
        (((rC ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i c.map).app b').toFunctor.obj x) =
        pt (yoneda.obj c.U) ((cStrong.app b').toFunctor.obj x) := by
      have h1 := congrArg (fun (φ : yoneda.obj Q ⟶ yoneda.obj c.U) =>
        φ.app b'.as x.down.as) heZ
      exact h1
    cases y1 : ((rC ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i c.map).app b').toFunctor.obj x with
    | up d1 =>
      cases d1 with
      | mk f1 =>
        cases y2 : (cStrong.app b').toFunctor.obj x with
        | up d2 =>
          cases d2 with
          | mk f2 =>
            rw [y1, y2] at hx
            change f1 = f2 at hx
            subst hx
            rfl
  have hk : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, ((rC.app T).toFunctor).IsEquivalence := by
    intro T
    have hvR : ((vR.app T).toFunctor).IsEquivalence := R.isEquivalence T.as
    have heC : ((eCStrong.app T).toFunctor).IsEquivalence := by
      refine { essSurj := ⟨?_⟩, full := ⟨?_⟩, faithful := ⟨?_⟩ }
      · exact fun {_ _ _ _} _ => thinDiscrete (yoneda.obj Q) T _ _ _ _
      · intro x y f
        have h2 : eZ.hom.app T.as x.down.as = eZ.hom.app T.as y.down.as :=
          Discrete.eq_of_hom f
        have h3 : x.down.as = y.down.as := by
          have h4 := congrArg (eZ.inv.app T.as) h2
          simpa using h4
        exact ⟨eqToHom (ULift.ext (Discrete.ext h3)), thinDiscrete R.space T _ _ _ _⟩
      · intro y
        refine ⟨⟨⟨eZ.inv.app T.as y.down.as⟩⟩, ⟨?_⟩⟩
        apply eqToIso
        apply ULift.ext
        apply Discrete.ext
        have h := ConcreteCategory.congr_hom (Iso.inv_hom_id_app eZ T.as) y.down.as
        exact h
    have hcomp : (rC.app T).toFunctor =
        (eCStrong.app T).toFunctor ⋙ (vR.app T).toFunctor := rfl
    rw [hcomp]
    exact Functor.isEquivalence_trans _ _
  obtain ⟨d, rightLeg, ecell, -, square, hapex, hfst, hsnd, -⟩ :=
    fiberwiseEquiv_twoCartesianSquare (fun T => inferInstance) (fun T => inferInstance)
      (fun T => inferInstance) i c.map rC hk b (Iso.refl _)
  have hd_eq : d = HodgeAtoms.schemeStackMap j₀ := by
    apply strongTrans_eq_of_pt
    intro V x
    cases hx : x with
    | up dx =>
      cases dx with
      | mk k =>
        have hobj : ((rC ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i c.map).app
              (⟨op V⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)).toFunctor.obj
              (show ULift.{u + 1} (Discrete (V ⟶ Q)) from ⟨⟨k⟩⟩) =
            (d.app (⟨op V⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)).toFunctor.obj
              (show ULift.{u + 1} (Discrete (V ⟶ Q)) from ⟨⟨k⟩⟩) :=
          ULift.ext (Discrete.ext (Discrete.eq_of_hom ((rightLeg.hom.as.app
            (⟨op V⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)).toNatTrans.app _)))
        rw [← hobj, hSndObj]
        rfl
  subst hd_eq
  have hsq : IsTwoCartesian b (HodgeAtoms.schemeStackMap j₀) i c.map :=
    ⟨square, hapex, hfst, hsnd⟩
  have hRep : ∀ {P : BaseHomProperty.{u}}, IsRepresentableWith P c.map →
      IsRepresentableWith P b := by
    intro P hP
    obtain ⟨_, _, _, sqApex, sqFst, sqSnd, sqComm, sqEquiv⟩ := square
    subst hapex
    have hfst' : sqFst = b := eq_of_heq hfst
    let L : (schemeStack Q).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} i c.map :=
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i c.map sqFst sqSnd sqComm
    have hL : ∀ b' : LocallyDiscrete Scheme.{u}ᵒᵖ, (L.app b').toFunctor.IsEquivalence := by
      rintro ⟨b'⟩
      let G := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (i.app ⟨b'⟩).toFunctor (c.map.app ⟨b'⟩).toFunctor
        ((schemeStack Q).toSchPseudofunctor.obj ⟨b'⟩)).obj
        { fst := (sqFst.app ⟨b'⟩).toFunctor
          snd := (sqSnd.app ⟨b'⟩).toFunctor
          iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sqComm ⟨b'⟩) }
      have hG : G.IsEquivalence := sqEquiv b'
      let eG : G ≅ (L.app ⟨b'⟩).toFunctor :=
        NatIso.ofComponents (fun x =>
          CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            change (i.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
                (sqComm.hom.as.app ⟨b'⟩).toNatTrans.app x =
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sqComm ⟨b'⟩)).app x).hom ≫
                (c.map.app ⟨b'⟩).toFunctor.map (𝟙 _)
            simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
              CategoryTheory.Functor.map_id, Category.id_comp]
            exact (Category.comp_id _).symm))
          (fun m => by
            apply CategoricalPullback.hom_ext <;>
              exact (Category.comp_id _).trans (Category.id_comp _).symm)
      exact Functor.isEquivalence_of_iso eG
    let e := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ L hL
    have hfstP : IsRepresentableWith P (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i c.map) :=
      twoFiberProductFst_isRepresentableWith_gen i c.map (fun _ => inferInstance) (fun _ => inferInstance) hP
    have hcomp : IsRepresentableWith P
        (L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i c.map) :=
      IsRepresentableWith.comp_equivalence e hfstP
    rw [← hfst']
    exact isRepresentableWith_of_iso
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} i c.map sqFst sqSnd sqComm) hcomp
  exact ⟨Q, j₀, hj, b, hsq, hRep hc_et, hRep hc_surj, hRep c.isSmooth⟩

set_option backward.isDefEq.respectTransparency false in
/-- Auxiliary form of `isStackRegularClosedImmersionOfCodimension_one_of_smooth`, taking the
codimension-one chart regularity statement for smooth scheme charts as a hypothesis. Once
`HodgeAtoms.isLocallyRegular_one_of_smooth` (board job #148760) is available, the main theorem
below is this auxiliary statement applied to it. -/
theorem isStackRegularClosedImmersionOfCodimension_one_of_smooth_aux
    {X Z : StackOver (Spec (CommRingCat.of ℂ))} (d : ℤ)
    (hX : IsSeparatedDMFiniteType X) (hZ : IsSeparatedDMFiniteType Z)
    (sX : SmoothAlgebraicStackOfDimension X (d+1)) (sZ : SmoothAlgebraicStackOfDimension Z d)
    (i : StackOver.Hom Z X) (hi : Stack.IsClosedImmersion i.left)
    (hreg : ∀ {U V : Scheme.{0}} (n : ℕ) (j : V ⟶ U) [AlgebraicGeometry.IsClosedImmersion j]
      (f : U ⟶ Spec (CommRingCat.of ℂ)) [SmoothOfRelativeDimension (n+1) f]
      [SmoothOfRelativeDimension n (j ≫ f)], j.ker.IsLocallyRegular 1) :
    IsStackRegularClosedImmersionOfCodimension 1 i.left := by
  obtain ⟨hXalg, hXsm, hXdim⟩ := sX
  obtain ⟨hZalg, hZsm, hZdim⟩ := sZ
  obtain ⟨hXDM, -, hXft⟩ := hX
  obtain ⟨hZDM, -, hZft⟩ := hZ
  obtain ⟨U0, p0, hp0_et, hp0_surj⟩ := hXDM.exists_etale_atlas
  have holdsMono : ∀ {F G : SchPseudofunctor.{0}} {m : F.StrongTrans G}
      {P Q : MorphismProperty Scheme.{0}},
      (∀ {A B : Scheme.{0}} (g : A ⟶ B), P g → Q g) →
      IsRepresentableWith (HoldsViaSome P) m → IsRepresentableWith (HoldsViaSome Q) m := by
    intro F G m P Q hPQ hm
    refine ⟨hm.1, hm.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hm.2.2 T t
    exact ⟨R, π, hPQ _ hπ⟩
  let c : SmoothAtlas X.X.toSchPseudofunctor :=
    { U := U0
      map := p0
      isSmooth := holdsMono (fun g hg => by haveI := hg; infer_instance) hp0_et
      isSurjective := hp0_surj }
  have hc_et : IsRepresentableWith (HoldsViaSome @Etale) c.map := hp0_et
  have hc_surj : IsRepresentableWith (HoldsViaSome @Surjective) c.map := hp0_surj
  obtain ⟨Q, j₀, hj₀, b, hsq, hb_et, hb_surj, hb_sm⟩ :=
    exists_isClosedImmersion_chart hi c hc_et hc_surj
  haveI : AlgebraicGeometry.IsClosedImmersion j₀ := hj₀
  let B : SmoothAtlas Z.X.toSchPseudofunctor :=
    { U := Q, map := b, isSmooth := hb_sm, isSurjective := hb_surj }
  have hBstr : Z.atlasStr B = j₀ ≫ X.atlasStr c := by
    obtain ⟨e'⟩ := IsTwoCartesian.twoCell hsq
    have hstr12 : X.str ((((HodgeAtoms.schemeStackMap j₀).vcomp c.map).app (.mk (op Q))).toFunctor.obj
          (show ULift.{1} (Discrete (Q ⟶ Q)) from ⟨⟨𝟙 Q⟩⟩)) =
        X.str ((((b.vcomp i.left).app (.mk (op Q))).toFunctor.obj
          (show ULift.{1} (Discrete (Q ⟶ Q)) from ⟨⟨𝟙 Q⟩⟩))) := by
      have hiso := (X.toBase.app (.mk (op Q))).toFunctor.mapIso
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e' (.mk (op Q)))).symm.app
          (show ULift.{1} (Discrete (Q ⟶ Q)) from ⟨⟨𝟙 Q⟩⟩))
      exact Discrete.eq_of_hom hiso.hom
    have hL : (((HodgeAtoms.schemeStackMap j₀).vcomp c.map).app (.mk (op Q))).toFunctor.obj
          (show ULift.{1} (Discrete (Q ⟶ Q)) from ⟨⟨𝟙 Q⟩⟩) =
        (c.map.app (.mk (op Q))).toFunctor.obj
          (show ULift.{1} (Discrete (Q ⟶ c.U)) from ⟨⟨j₀⟩⟩) := by
      show (c.map.app (.mk (op Q))).toFunctor.obj
        (((HodgeAtoms.schemeStackMap j₀).app (.mk (op Q))).toFunctor.obj
          (show ULift.{1} (Discrete (Q ⟶ Q)) from ⟨⟨𝟙 Q⟩⟩)) = _
      rw [HodgeAtoms.Stack.schemeStackMap_app_id]
    have hstr1 : X.str ((c.map.app (.mk (op Q))).toFunctor.obj
        (show ULift.{1} (Discrete (Q ⟶ c.U)) from ⟨⟨j₀⟩⟩)) = j₀ ≫ X.atlasStr c :=
      str_schemeStack_app X c.map j₀
    have hstr3 : X.str ((i.left.app (.mk (op Q))).toFunctor.obj
        ((b.app (.mk (op Q))).toFunctor.obj
          (show ULift.{1} (Discrete (Q ⟶ Q)) from ⟨⟨𝟙 Q⟩⟩))) =
        Z.str ((b.app (.mk (op Q))).toFunctor.obj
          (show ULift.{1} (Discrete (Q ⟶ Q)) from ⟨⟨𝟙 Q⟩⟩)) :=
      StackOver.Hom.str_app i Q _
    exact hstr3.symm.trans (hstr12.symm.trans ((congrArg X.str hL).trans hstr1))
  have hcomm_b : b.vcomp Z.toBase = HodgeAtoms.schemeStackMap (j₀ ≫ X.atlasStr c) := by
    apply strongTrans_eq_of_pt
    intro V y
    cases hy : y with
    | up dy =>
      cases dy with
      | mk k =>
        show Z.str ((b.app (.mk (op V))).toFunctor.obj
            (show ULift.{1} (Discrete (V ⟶ Q)) from ⟨⟨k⟩⟩)) =
          pt (yoneda.obj (Spec (CommRingCat.of ℂ)))
            (((HodgeAtoms.schemeStackMap (j₀ ≫ X.atlasStr c)).app
              (.mk (op V))).toFunctor.obj
              (show ULift.{1} (Discrete (V ⟶ Q)) from ⟨⟨k⟩⟩))
        rw [str_schemeStack_app, pt_schemeStackMap_apply]
        exact congrArg (k ≫ ·) hBstr
  haveI : LocallyOfFiniteType (X.atlasStr c) :=
    atlasStr_locallyOfFiniteType_of_isFiniteTypeStack hXft c
  haveI : LocallyOfFiniteType (j₀ ≫ X.atlasStr c) := by
    have h := atlasStr_locallyOfFiniteType_of_isFiniteTypeStack hZft B
    rwa [hBstr] at h
  have hsmc : Smooth (X.atlasStr c) := (isSmoothOver_iff_forall_atlas X hXalg).mp hXsm c
  have hsmit : Smooth (j₀ ≫ X.atlasStr c) := by
    have h : Smooth (Z.atlasStr B) := (isSmoothOver_iff_forall_atlas Z hZalg).mp hZsm B
    rwa [hBstr] at h
  have hnoeth : ∀ a : SmoothAtlas X.X.toSchPseudofunctor, IsLocallyNoetherian a.U :=
    fun a => isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack hXft a
  by_cases hd : 0 ≤ d
  · have hd_eq : d = (d.toNat : ℤ) := (Int.toNat_of_nonneg hd).symm
    haveI : SmoothOfRelativeDimension (d.toNat + 1) (X.atlasStr c) :=
      smoothOfRelativeDimension_of_atlas hXalg (X.atlasStr c) c.map
        (vcomp_eq_schemeStackMap_atlasStr c) hc_et hc_surj hsmc
          (show d + 1 = ((d.toNat + 1 : ℕ) : ℤ) by
            rw [Nat.cast_add, Nat.cast_one, ← hd_eq]) hXdim
    haveI : SmoothOfRelativeDimension d.toNat (j₀ ≫ X.atlasStr c) :=
      smoothOfRelativeDimension_of_atlas hZalg (j₀ ≫ X.atlasStr c) b hcomm_b hb_et hb_surj
        hsmit hd_eq hZdim
    exact isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square c j₀ b hsq
      (hreg d.toNat j₀ (X.atlasStr c)) hnoeth
  · have hd0 : d < 0 := by omega
    have hQempty : IsEmpty Q :=
      isEmpty_atlas_of_hasDimensionAt_neg hZalg hZft B hb_et hb_surj hZdim hd0
    haveI : SmoothOfRelativeDimension 0 (j₀ ≫ X.atlasStr c) := by
      rw [TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq]
      refine ⟨?_, fun x _ => (hQempty.false x).elim⟩
      haveI := hQempty
      infer_instance
    classical
    by_cases hd1 : d = -1
    · by_cases hU : IsEmpty c.U
      · haveI : SmoothOfRelativeDimension 1 (X.atlasStr c) := by
          rw [TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq]
          refine ⟨?_, fun x _ => (hU.false x).elim⟩
          haveI := hU
          infer_instance
        exact isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square c j₀ b hsq
          (hreg 0 j₀ (X.atlasStr c)) hnoeth
      · have hregtop : j₀.ker.IsLocallyRegular 1 := by
          rw [Scheme.IdealSheafData.isLocallyRegular_iff]
          intro y hy
          have hsupp : ↑(j₀.ker.support) = (∅ : Set c.U) := by
            rw [Scheme.Hom.support_ker]
            have hrange : Set.range j₀.base = ∅ := by
              rw [Set.eq_empty_iff_forall_notMem]
              rintro z ⟨q, _⟩
              exact hQempty.false q
            rw [hrange, closure_empty]
          exact (Set.notMem_empty y (hsupp ▸ hy)).elim
        exact isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square c j₀ b hsq
          hregtop hnoeth
    · have hUempty : IsEmpty c.U :=
        isEmpty_atlas_of_hasDimensionAt_neg hXalg hXft c hc_et hc_surj hXdim (show d + 1 < 0 by omega)
      haveI : SmoothOfRelativeDimension 1 (X.atlasStr c) := by
        rw [TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq]
        refine ⟨?_, fun x _ => (hUempty.false x).elim⟩
        haveI := hUempty
        infer_instance
      exact isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square c j₀ b hsq
        (hreg 0 j₀ (X.atlasStr c)) hnoeth

set_option backward.isDefEq.respectTransparency false in
/-- If `X` is a smooth algebraic stack of dimension `d+1` and `Z` one of dimension `d`, both
separated DM of finite type over `Spec ℂ`, and `i : Z → X` is a closed immersion of stacks over
`Spec ℂ`, then `i` is a regular closed immersion of stacks of codimension `1`. -/
@[blueprint "HodgeAtoms.isStackRegularClosedImmersionOfCodimension_one_of_smooth"]
theorem isStackRegularClosedImmersionOfCodimension_one_of_smooth
    {X Z : StackOver (Spec (CommRingCat.of ℂ))} (d : ℤ)
    (hX : IsSeparatedDMFiniteType X) (hZ : IsSeparatedDMFiniteType Z)
    (sX : SmoothAlgebraicStackOfDimension X (d+1)) (sZ : SmoothAlgebraicStackOfDimension Z d)
    (i : StackOver.Hom Z X) (hi : Stack.IsClosedImmersion i.left) :
    IsStackRegularClosedImmersionOfCodimension 1 i.left := by
  refine isStackRegularClosedImmersionOfCodimension_one_of_smooth_aux d hX hZ sX sZ i hi ?_
  intro U V n j _ f _ _
  exact isLocallyRegular_one_of_smooth n j f

end HodgeAtoms
