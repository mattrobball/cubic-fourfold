module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.generically_finite_principal_divisor_norm_pushforward.field_helpers
import StacksFrontier.AlgebraicGeometry.PullbackSections.Stalk
import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.SmallZariskiOpens
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_factorization_of_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_chart_pullback_germ_square
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_sub_pullback_principal.compatible_points
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_points_dense_preimage
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.induced_coarse_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_agreement_coarse_open_point_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.chart_pullback_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open scoped AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory

private theorem ratio_field_on_open {U X T : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (i : U ⟶ X) [IsOpenImmersion i] [Nonempty i.opensRange]
    (p : T ⟶ Spec X.functionField) (g : T ⟶ U)
    (h : g ≫ i = p ≫ X.fromSpecStalk (genericPoint X))
    (r : Γ(U, ⊤)) :
    p.appTop ((Scheme.ΓSpecIso X.functionField).inv
      (X.germToFunctionField i.opensRange ((IsOpenImmersion.ΓIsoTop i).hom r))) =
      g.appTop r := by
  have hi : ⊤ ≤ i ⁻¹ᵁ i.opensRange := by simp
  have hx : genericPoint X ∈ i.opensRange := Scheme.genericPoint_mem _
  have htop : ⊤ ≤ (X.fromSpecStalk (genericPoint X)) ⁻¹ᵁ i.opensRange := by
    exact Stacks.AlgebraicGeometry.le_preimage_fromSpecStalk_of_mem _ _ hx
  have hg : ⊤ ≤ g ⁻¹ᵁ ⊤ := by simp
  have hp : ⊤ ≤ p ⁻¹ᵁ ⊤ := by simp
  have he : i.appLE i.opensRange ⊤ hi ≫ g.appLE ⊤ ⊤ hg =
      (X.fromSpecStalk (genericPoint X)).appLE i.opensRange ⊤ htop ≫ p.appLE ⊤ ⊤ hp := by
    erw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    have hh (a b : T ⟶ X) (hab : a = b) (ha : ⊤ ≤ a ⁻¹ᵁ i.opensRange)
        (hb : ⊤ ≤ b ⁻¹ᵁ i.opensRange) :
        a.appLE i.opensRange ⊤ ha = b.appLE i.opensRange ⊤ hb := by subst b; rfl
    exact hh _ _ h _ _
  rw [← Stacks.AlgebraicGeometry.openImmersion_ΓIsoTop_inv i, Stacks.AlgebraicGeometry.fromSpecStalk_appLE_top (genericPoint X) hx] at he
  have top {A B : Scheme.{u}} (b : A ⟶ B) (hb : ⊤ ≤ b ⁻¹ᵁ ⊤) :
      b.appLE ⊤ ⊤ hb = b.appTop := Scheme.Hom.appLE_eq_app b
  erw [top g hg, top p hp] at he
  have hc := ConcreteCategory.congr_hom he ((IsOpenImmersion.ΓIsoTop i).hom r)
  simp only [ConcreteCategory.comp_apply, Iso.hom_inv_id_apply] at hc
  exact hc.symm


private theorem ratio_atlas_surjective {X : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (he : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    Function.Surjective (StackPoints.ofScheme p) := by
  let A : SmoothAtlas X.toSchPseudofunctor :=
    { U := U
      map := p
      isSmooth := ⟨he.1, he.2.1, fun S s => by
        obtain ⟨R, π, hπ⟩ := he.2.2 S s
        have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
        exact ⟨R, π, inferInstance⟩⟩
      isSurjective := hs }
  exact (points_atlas_and_space_agreement.2 A).2.2

private theorem ratio_whole_homeomorph {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (W : IntegralClosedSubstack X)
    (hw : W.W.objects.prop = ⊤) :
    ∃ e : StackPoints W.W.toStack ≃ₜ StackPoints X.X,
      ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack) (x : T),
        e (StackPoints.ofScheme t x) =
          StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) x := by
  let i : StackInGroupoids.Hom W.W.toStack X.X := (ClosedSubstack.inclusionOver X W.W).left
  let j : StackInGroupoids.Hom X.X W.W.toStack :=
    W.W.lift (Pseudofunctor.StrongTrans.id _) (fun T w => by rw [hw]; trivial)
  have cont {S T : StackInGroupoids.{u}} (f : StackInGroupoids.Hom S T) :
      Continuous (show StackPoints S → StackPoints T from stackPointsMap f) := by
    obtain ⟨g, hg, he⟩ := stackPoints_map_continuous f
    have h : g = stackPointsMap f := by
      funext z
      obtain ⟨a, rfl⟩ := Quot.exists_rep z
      exact (he a).trans (stackPointsMap_mk f a.S a.isSpecOfField a.x).symm
    rw [← h]
    exact hg
  have hi : Function.LeftInverse (stackPointsMap j) (stackPointsMap i) := by
    intro z
    obtain ⟨⟨T, h, ⟨x, hx⟩⟩, rfl⟩ := Quot.exists_rep z
    erw [stackPointsMap_mk, stackPointsMap_mk]
    rfl
  have hj : Function.RightInverse (stackPointsMap j) (stackPointsMap i) := by
    intro z
    obtain ⟨⟨T, h, x⟩, rfl⟩ := Quot.exists_rep z
    erw [stackPointsMap_mk, stackPointsMap_mk]
    rfl
  exact ⟨⟨⟨stackPointsMap i, stackPointsMap j, hi, hj⟩, cont i, cont j⟩,
    fun T t x => stackPointsMap_ofScheme_comp t i x⟩

private theorem ratio_atlas_generic {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (W : IntegralClosedSubstack X)
    (hw : W.W.objects.prop = ⊤) (ξ : StackPoints X.X) (hξ : IsGenericPoint ξ Set.univ) :
    ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)) := by
  obtain ⟨e, he⟩ := ratio_whole_homeomorph W hw
  obtain ⟨U, t, ht, hs⟩ := (closedSubstack_inherits_stack_properties X W).1.exists_etale_atlas
  refine ⟨U, t, ht, hs, hξ.def.trans (Set.eq_univ_of_forall (fun z => ?_)).symm⟩
  obtain ⟨x, hx⟩ := ratio_atlas_surjective t ht hs (e.symm z)
  exact ⟨x, (he U t x).symm.trans ((congrArg e hx).trans (e.apply_symm_apply z))⟩

private theorem ratio_generic_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IrreducibleSpace Y] {q : X → Y} (hc : Continuous q)
    (hd : ∀ A : Set Y, IsOpen A → Dense A → Dense (q ⁻¹' A))
    {x : X} (hx : IsGenericPoint x Set.univ) : IsGenericPoint (q x) Set.univ := by
  have : Nonempty X := ⟨x⟩
  have hq : DenseRange q := by
    rw [DenseRange, dense_iff_inter_open]
    intro U hU hne
    obtain ⟨y, hy⟩ := (hd U hU (hU.dense hne)).nonempty
    exact ⟨q y, hy, ⟨y, rfl⟩⟩
  simpa only [Set.image_univ, hq.closure_range] using hx.image hc


private theorem ratio_charts_at_point {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (x : StackPoints X) :
    ∃ (T U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X)
      (p : StackInGroupoids.Hom (schemeStack U) Y) (g : T ⟶ U) (z : T),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      StackPoints.ofScheme t z = x ∧
      Nonempty ((show (schemeStack T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor from t.vcomp φ) ≅
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g) ≫ p)) := by
  obtain ⟨S, s, he, hs⟩ := hX.exists_etale_atlas
  obtain ⟨U, p, hp, hps⟩ := hY.exists_etale_atlas
  obtain ⟨w, hw⟩ := ratio_atlas_surjective s he hs x
  obtain ⟨T, v, g, _, hv, ⟨z, hz⟩, ⟨e⟩⟩ :=
    exists_affine_etale_lift_through_atlas p hp hps (s.vcomp φ) w
  rw [HodgeAtoms.schemeStackMap_def, HodgeAtoms.schemeStackMap_def] at e
  let b := HodgeAtoms.Stack.ofPresheafHom (yoneda.map v)
  refine ⟨T, U, b.vcomp s, p, g, z, compositionRepresentableEtale b s
    (schemeMap_isRepresentableWith v hv) he, hp, ?_, ⟨(α_ b s φ) ≪≫ e⟩⟩
  exact (StackPoints.ofScheme_precomp s v z).trans ((congrArg (StackPoints.ofScheme s) hz).trans hw)

theorem ratio_chart_mem {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) X) (A : Set (StackPoints X))
    (h : ∀ z : T, StackPoints.ofScheme t z ∈ A)
    (S : Scheme.{u}) (a : AlgSpace.ofScheme.obj S ⟶ AlgSpace.ofScheme.obj T) (w : S) :
    dmFiniteTypeProperStacks.pointOfScheme X S
      ((HodgeAtoms.Stack.ofPresheafHom a.hom).vcomp t) w ∈ A := by
  let v : S ⟶ T := yoneda.preimage a.hom
  have hv : yoneda.map v = a.hom := yoneda.map_preimage _
  rw [← hv]
  exact (congrArg (fun x => x ∈ A) (StackPoints.ofScheme_precomp t v w)).mpr (h (v w))

private theorem ratio_chart_open {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) X) :
    Continuous (StackPoints.ofScheme t) := by
  rw [StackPoints.instTopologicalSpace]
  exact continuous_iSup_rng (i := T) (continuous_iSup_rng (i := t) continuous_coinduced_rng)

private theorem ratio_charts_restrict {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) {T U : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) X) (p : StackInGroupoids.Hom (schemeStack U) Y)
    (g : T ⟶ U) (z : T) (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (e : (show (schemeStack T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor from t.vcomp φ) ≅
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g) ≫ p))
    {A : Set (StackPoints X)} {B : Set (StackPoints Y)} (ha : IsOpen A) (hb : IsOpen B)
    (hz : StackPoints.ofScheme t z ∈ A) (hw : StackPoints.ofScheme p (g z) ∈ B) :
    ∃ (T' U' : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack T') X)
      (p' : StackInGroupoids.Hom (schemeStack U') Y) (g' : T' ⟶ U') (z' : T'),
      IsRepresentableWith (HoldsViaSome @Etale) t' ∧
      IsRepresentableWith (HoldsViaSome @Etale) p' ∧
      StackPoints.ofScheme t' z' = StackPoints.ofScheme t z ∧
      StackPoints.ofScheme p' (g' z') = StackPoints.ofScheme p (g z) ∧
      (∀ a : T', StackPoints.ofScheme t' a ∈ A) ∧
      (∀ b : U', StackPoints.ofScheme p' b ∈ B) ∧
      Nonempty ((show (schemeStack T').toSchPseudofunctor ⟶ Y.toSchPseudofunctor from t'.vcomp φ) ≅
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g') ≫ p')) := by
  let O : U.Opens := ⟨StackPoints.ofScheme p ⁻¹' B, hb.preimage (ratio_chart_open p)⟩
  let D : T.Opens :=
    ⟨StackPoints.ofScheme t ⁻¹' A, ha.preimage (ratio_chart_open t)⟩ ⊓ g ⁻¹ᵁ O
  let z' : D.toScheme := ⟨z, hz, hw⟩
  have hsub : Set.range (D.ι ≫ g) ⊆ Set.range O.ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨g (D.ι x), x.2.2⟩, rfl⟩
  let g' := IsOpenImmersion.lift O.ι (D.ι ≫ g) hsub
  have hg : g' ≫ O.ι = D.ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  let d := HodgeAtoms.Stack.ofPresheafHom (yoneda.map D.ι)
  let o := HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)
  let f := HodgeAtoms.Stack.ofPresheafHom (yoneda.map g)
  let f' := HodgeAtoms.Stack.ofPresheafHom (yoneda.map g')
  have he : d ≫ f ≅ f' ≫ o := Pseudofunctor.ofPresheafMapCompIsoOfEq
    (show yoneda.map D.ι ≫ yoneda.map g = yoneda.map g' ≫ yoneda.map O.ι by
      rw [← Functor.map_comp, ← Functor.map_comp, hg])
  refine ⟨D.toScheme, O.toScheme, d.vcomp t, o.vcomp p, g', z',
    compositionRepresentableEtale d t (schemeMap_isRepresentableWith D.ι (inferInstance : Etale D.ι)) ht,
    compositionRepresentableEtale o p (schemeMap_isRepresentableWith O.ι (inferInstance : Etale O.ι)) hp,
    StackPoints.ofScheme_precomp t D.ι z', ?_, ?_, ?_, ⟨?_⟩⟩
  · exact (StackPoints.ofScheme_precomp p O.ι (g' z')).trans
      (congrArg (StackPoints.ofScheme p) (congrArg (fun b : D.toScheme ⟶ U => b z') hg))
  · intro a
    exact (StackPoints.ofScheme_precomp t D.ι a).symm ▸ (show StackPoints.ofScheme t (D.ι a) ∈ A from a.2.1)
  · intro b
    exact (StackPoints.ofScheme_precomp p O.ι b).symm ▸ (show StackPoints.ofScheme p (O.ι b) ∈ B from b.2)
  · exact (α_ d t φ) ≪≫ whiskerLeftIso d e ≪≫ (α_ d f p).symm ≪≫
      whiskerRightIso he p ≪≫ (α_ f' o p)


private theorem ratio_chart_cell {X Y W V : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom W X) (j : StackInGroupoids.Hom V Y)
    (q : StackInGroupoids.Hom X Y) (φ : StackInGroupoids.Hom W V)
    (hφ : φ.vcomp j = i.vcomp q)
    {T U : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) W)
    (p : StackInGroupoids.Hom (schemeStack U) V) (g : T ⟶ U)
    (e : (show (schemeStack T).toSchPseudofunctor ⟶ V.toSchPseudofunctor from
        t.vcomp φ) ≅ (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g) ≫ p)) :
    Nonempty ((show (schemeStack T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor from
      (t.vcomp i).vcomp q) ≅ (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g) ≫ (p.vcomp j))) := by
  let b := HodgeAtoms.Stack.ofPresheafHom (yoneda.map g)
  let t' : (schemeStack T).toSchPseudofunctor ⟶ W.toSchPseudofunctor := t
  let i' : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor := i
  let j' : V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := j
  let q' : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := q
  let φ' : W.toSchPseudofunctor ⟶ V.toSchPseudofunctor := φ
  let p' : (schemeStack U).toSchPseudofunctor ⟶ V.toSchPseudofunctor := p
  have eh : (i' ≫ q') ≅ (φ' ≫ j') := eqToIso hφ.symm
  exact ⟨(α_ t' i' q') ≪≫ whiskerLeftIso t' eh ≪≫ (α_ t' φ' j').symm ≪≫
    whiskerRightIso e j' ≪≫ (α_ b p' j')⟩

private theorem ratio_generic_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} (h : IsGenericPoint x Set.univ) :
    IsGenericPoint (e x) Set.univ := by
  simpa only [Set.image_univ, e.surjective.range_eq, closure_univ] using h.image e.continuous

theorem ratio_charts_generic {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (hw : W.W.objects.prop = ⊤) (hv : V.W.objects.prop = ⊤)
    (q : StackInGroupoids.Hom X.X Y.X)
    (f : StackPoints X.X → StackPoints Y.X) (hc : Continuous f)
    (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X.X) (x : T),
      f (StackPoints.ofScheme t x) = StackPoints.ofScheme (t.vcomp q) x)
    (hd : ∀ A : Set (StackPoints Y.X), IsOpen A → Dense A → Dense (f ⁻¹' A))
    {A : Set (StackPoints W.W.toStack)} {B : Set (StackPoints V.W.toStack)}
    (ha : IsOpen A) (hda : Dense A) (hb : IsOpen B) (hdb : Dense B) :
    let i := (ClosedSubstack.inclusionOver X W.W).left
    let j := (ClosedSubstack.inclusionOver Y V.W).left
    ∃ (T U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack)
      (p : StackInGroupoids.Hom (schemeStack U) V.W.toStack) (g : T ⟶ U) (z : T),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsGenericPoint (StackPoints.ofScheme (t.vcomp i) z) Set.univ ∧
      IsGenericPoint (StackPoints.ofScheme (p.vcomp j) (g z)) Set.univ ∧
      (∀ a : T, StackPoints.ofScheme t a ∈ A) ∧
      (∀ b : U, StackPoints.ofScheme p b ∈ B) ∧
      Nonempty ((show (schemeStack T).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        (t.vcomp i).vcomp q) ≅ (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g) ≫ (p.vcomp j))) := by
  intro i j
  obtain ⟨eX, eXt⟩ := ratio_whole_homeomorph W hw
  obtain ⟨eY, eYt⟩ := ratio_whole_homeomorph V hv
  have : IrreducibleSpace (StackPoints W.W.toStack) := W.irreducible
  have : IrreducibleSpace (StackPoints V.W.toStack) := V.irreducible
  have : IrreducibleSpace (StackPoints Y.X) := eY.surjective.irreducibleSpace eY.continuous
  have : QuasiSober (StackPoints W.W.toStack) :=
    stackPoints_quasiSober (W.W.toStackOver X) (closedSubstack_inherits_stack_properties X W)
  have hmem : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : W.W.toStack.toSchPseudofunctor.obj S),
      V.W.objects.prop S (((i.vcomp q).app S).toFunctor.obj w) := by
    intro S w
    rw [hv]
    trivial
  let φ : StackInGroupoids.Hom W.W.toStack V.W.toStack := V.W.lift (i.vcomp q) hmem
  have hφ : φ.vcomp j = i.vcomp q := V.W.lift_comp_inclusion _ hmem
  have hir := IrreducibleSpace.isIrreducible_univ (StackPoints W.W.toStack)
  let ξ := hir.genericPoint
  have hξ : IsGenericPoint ξ Set.univ := hir.isGenericPoint_genericPoint isClosed_univ
  obtain ⟨T, U, t, p, g, z, ht, hp, hz, ⟨e⟩⟩ := ratio_charts_at_point φ
    (closedSubstack_inherits_stack_properties X W).1
    (closedSubstack_inherits_stack_properties Y V).1 ξ
  have htgen : IsGenericPoint (StackPoints.ofScheme t z) Set.univ := hz.symm ▸ hξ
  have hgen := ratio_generic_image eX htgen
  rw [eXt] at hgen
  have hgen' := ratio_generic_map hc hd hgen
  obtain ⟨cell⟩ := ratio_chart_cell i j q φ hφ t p g e
  have hpt : f (StackPoints.ofScheme (t.vcomp i) z) = eY (StackPoints.ofScheme p (g z)) := by
    rw [eYt, hf]
    exact (StackPoints.ofScheme_eq_of_modification cell.hom.as z).trans
      (StackPoints.ofScheme_precomp (p.vcomp j) g z)
  erw [hpt] at hgen'
  have hpgen : IsGenericPoint (StackPoints.ofScheme p (g z)) Set.univ := by
    simpa only [Homeomorph.symm_apply_apply] using ratio_generic_image eY.symm hgen'
  have hza := (htgen.mem_open_set_iff ha).mpr (by simpa using hda.nonempty)
  have hzb := (hpgen.mem_open_set_iff hb).mpr (by simpa using hdb.nonempty)
  obtain ⟨T', U', t', p', g', z', ht', hp', hzt, hzp, ha', hb', ⟨e'⟩⟩ :=
    ratio_charts_restrict φ t p g z ht hp e ha hb hza hzb
  refine ⟨T', U', t', p', g', z', ht', hp', ?_, ?_, ha', hb', ratio_chart_cell i j q φ hφ t' p' g' e'⟩
  · erw [← eXt, hzt]
    exact ratio_generic_image eX htgen
  · erw [← eYt, hzp]
    exact hgen'


private theorem ratio_regular_eval {T U : Scheme.{u}} (f : T ⟶ U)
    (s : globalFunctions (yoneda.obj U)) :
    representedGlobalSectionsEvaluation T (globalFunctionsMap (yoneda.map f) s) =
      f.appTop (representedGlobalSectionsEvaluation U s) := by
  rw [representedGlobalSectionsEvaluation_apply T]
  exact etaleChartPullback_globalFunctionsMap_eval f s _
    (representedGlobalSectionsEvaluation_apply U s).symm

private theorem ratio_generic_lift {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack X) (hw : W.W.objects.prop = ⊤)
    {T U : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack)
    {F : Type u} [Field F] (b : Spec (CommRingCat.of F) ⟶ T)
    (hgen : IsGenericPoint (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) (b (IsLocalRing.closedPoint F))) Set.univ) :
    let A := selectedCoarseDenseAffineOpen X W
    letI : AlgebraicGeometry.IsIntegral A.2.2.1 := (selectedCoarseDenseAffineOpen_properties X W).2.2
    ∀ (g : T ⟶ U) (i : U ⟶ A.2.2.1),
      yoneda.map (g ≫ i) ≫ A.2.2.2.1 = homOfStrongTrans (t.vcomp A.2.1.left) →
      ∃ p : Spec (CommRingCat.of F) ⟶ Spec A.2.2.1.functionField,
        (b ≫ g) ≫ i = p ≫ A.2.2.1.fromSpecStalk (genericPoint A.2.2.1) ∧
        A.2.2.2.1.app (op (Spec (CommRingCat.of F)))
          (p ≫ A.2.2.1.fromSpecStalk (genericPoint A.2.2.1)) =
          pt A.1.left.obj ((A.2.1.left.app ⟨op (Spec (CommRingCat.of F))⟩).toFunctor.obj
            ((t.app ⟨op (Spec (CommRingCat.of F))⟩).toFunctor.obj
              (show ULift.{u+1} (Discrete (Spec (CommRingCat.of F) ⟶ T)) from ⟨⟨b⟩⟩))) := by
  intro A g i he
  let S := Spec (CommRingCat.of F)
  let x := (t.app ⟨op S⟩).toFunctor.obj (show ULift.{u+1} (Discrete (S ⟶ T)) from ⟨⟨b⟩⟩)
  let j := (ClosedSubstack.inclusionOver X W.W).left
  obtain ⟨p, hp⟩ := coarseGenericFactorization_of_substack X W _ (ratio_atlas_generic W hw _ hgen)
    S x inferInstance (fun z => (StackPoints.ofObj_app_schemeMap (t.vcomp j) b z).trans
      (congrArg (fun w => StackPoints.ofScheme (t.vcomp j) (b w)) (Subsingleton.elim _ _)))
  refine ⟨p, ?_, hp⟩
  have : Mono A.2.2.2.1 :=
    MorphismProperty.presheaf_mono_of_le AlgebraicGeometry.IsOpenImmersion.le_monomorphisms
      A.2.2.2.2.2.2.2.2.2.1
  apply yoneda.map_injective
  apply (cancel_mono A.2.2.2.1).mp
  rw [Category.assoc, Functor.map_comp, Category.assoc, he]
  apply yonedaEquiv.injective
  exact (homOfStrongTrans_app (t.vcomp A.2.1.left) (op S) b).trans hp.symm


theorem ratio_field_compare {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    {W : IntegralClosedSubstack X} {V : IntegralClosedSubstack Y}
    {factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y)}
    (aW : normalizationDatum X W) (aV : normalizationDatum Y V)
    {ψ : substackFunctionField Y V →+* substackFunctionField X W}
    (hψ : SubstackFunctionFieldPullback Y X V W factor ψ)
    (q : StackOver.Hom aW.source aV.source)
    (hq : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aW.nu.left.vcomp factor.left) (q.left.vcomp aV.nu.left)))
    {T U : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) aW.sourceWhole.W.toStack)
    (p : StackInGroupoids.Hom (schemeStack U) aV.sourceWhole.W.toStack)
    (g : T ⟶ U) (z : T) :
    let iW := (ClosedSubstack.inclusionOver aW.source aW.sourceWhole.W).left
    let iV := (ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W).left
    let BW := selectedCoarseDenseAffineOpen aW.source aW.sourceWhole
    let BV := selectedCoarseDenseAffineOpen aV.source aV.sourceWhole
    letI : AlgebraicGeometry.IsIntegral BW.2.2.1 := (selectedCoarseDenseAffineOpen_properties _ _).2.2
    letI : AlgebraicGeometry.IsIntegral BV.2.2.1 := (selectedCoarseDenseAffineOpen_properties _ _).2.2
    IsGenericPoint (StackPoints.ofScheme (t.vcomp iW) z) Set.univ →
    IsGenericPoint (StackPoints.ofScheme (p.vcomp iV) (g z)) Set.univ →
    Nonempty (Pseudofunctor.StrongTrans.Modification ((t.vcomp iW).vcomp q.left)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map g)).vcomp (p.vcomp iV))) →
    ∀ {S S' : Scheme.{u}} (i : S ⟶ BV.2.2.1) (i' : S' ⟶ BW.2.2.1)
      [IsOpenImmersion i] [IsOpenImmersion i'] [Nonempty i.opensRange] [Nonempty i'.opensRange]
      (v : U ⟶ S) (w : T ⟶ S') (s : globalFunctions (yoneda.obj S)) (s' : globalFunctions (yoneda.obj S')),
      yoneda.map (v ≫ i) ≫ BV.2.2.2.1 = homOfStrongTrans (p.vcomp BV.2.1.left) →
      yoneda.map (w ≫ i') ≫ BW.2.2.2.1 = homOfStrongTrans (t.vcomp BW.2.1.left) →
      globalFunctionsMap (yoneda.map w) s' =
        globalFunctionsMap (yoneda.map g) (globalFunctionsMap (yoneda.map v) s) →
      aW.fieldIso.symm (BW.2.2.1.germToFunctionField i'.opensRange
        ((IsOpenImmersion.ΓIsoTop i').hom (representedGlobalSectionsEvaluation S' s'))) =
      ψ (aV.fieldIso.symm (BV.2.2.1.germToFunctionField i.opensRange
        ((IsOpenImmersion.ΓIsoTop i).hom (representedGlobalSectionsEvaluation S s)))) := by
  intro iW iV BW BV ht hp he S S' i i' hi hi' hn hn' v w s s' hv hw hr
  have : AlgebraicGeometry.IsIntegral BW.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties aW.source aW.sourceWhole).2.2
  have : AlgebraicGeometry.IsIntegral BV.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties aV.source aV.sourceWhole).2.2
  let F := T.residueField z
  let b : Spec F ⟶ T := T.fromSpecResidueField z
  have hz : b (IsLocalRing.closedPoint F) = z := T.fromSpecResidueField_apply z _
  obtain ⟨pW, hW, hW'⟩ := ratio_generic_lift aW.sourceWhole aW.source_is_whole t
    (F := F) b (by rw [hz]; exact ht) w i' hw
  obtain ⟨pV, hV, hV'⟩ := ratio_generic_lift aV.sourceWhole aV.source_is_whole p
    (F := F) (b ≫ g) (by
      change IsGenericPoint (StackPoints.ofScheme (p.vcomp iV) (g (b (IsLocalRing.closedPoint F)))) Set.univ
      rw [hz]
      exact hp) v i hv
  let r := LocallyDiscrete.mk (op (Spec F))
  let b₀ : ULift.{u+1} (Discrete (Spec F ⟶ T)) := ⟨⟨b⟩⟩
  let zW := (t.app r).toFunctor.obj b₀
  let zV := (p.app r).toFunctor.obj (show ULift.{u+1} (Discrete (Spec F ⟶ U)) from ⟨⟨b ≫ g⟩⟩)
  refine ratio_field_of_compatible_objects aW aV hψ (F := F) pW pV zW zV ?_ hW' hV' _ _ ?_
  · obtain ⟨m⟩ := hq
    obtain ⟨e⟩ := he
    exact ⟨(m.app r).toNatTrans.app ((iW.app r).toFunctor.obj zW) ≫
      (aV.nu.left.app r).toFunctor.map ((e.app r).toNatTrans.app b₀)⟩
  · let sw := representedGlobalSectionsEvaluation S' s'
    let sv := representedGlobalSectionsEvaluation S s
    let x := BW.2.2.1.germToFunctionField i'.opensRange ((IsOpenImmersion.ΓIsoTop i').hom sw)
    let y := BV.2.2.1.germToFunctionField i.opensRange ((IsOpenImmersion.ΓIsoTop i).hom sv)
    have hw₀ := congrArg (fun a : BW.2.2.1.functionField =>
      pW.appTop ((Scheme.ΓSpecIso BW.2.2.1.functionField).inv a))
      (aW.fieldIso.apply_symm_apply x)
    have hv₀ := congrArg (fun a : BV.2.2.1.functionField =>
      pV.appTop ((Scheme.ΓSpecIso BV.2.2.1.functionField).inv a))
      (aV.fieldIso.apply_symm_apply y)
    refine (hw₀.trans (ratio_field_on_open i' pW (b ≫ w) hW sw)).trans
      (Eq.trans ?_ (hv₀.trans (ratio_field_on_open i pV ((b ≫ g) ≫ v) hV sv)).symm)
    have hc := congrArg (representedGlobalSectionsEvaluation T) hr
    rw [ratio_regular_eval, ratio_regular_eval, ratio_regular_eval] at hc
    simp only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    exact congrArg b.appTop hc

end HodgeAtoms.Stack
