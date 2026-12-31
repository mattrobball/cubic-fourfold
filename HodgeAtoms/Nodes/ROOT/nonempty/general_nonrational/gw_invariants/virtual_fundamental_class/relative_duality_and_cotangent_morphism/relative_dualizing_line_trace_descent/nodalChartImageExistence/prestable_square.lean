module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.nodal_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.mate_agreement.factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.schemeNodalSquareCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pasting_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.compose_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.change_base_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.chart_public.isIsoRightAdjointSquareHcomp
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_open_cover.open_cover_derived_homology_iso

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "J[" T "]" =>
  nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- Base change of a prestable family along a scheme morphism in any universe `u` admits a
2-Cartesian stack square whose derived comparison is invertible at any object isomorphic to the
lifted shifted dualizing line. -/
theorem nodalCartesianDerivedComparison_isIso_of_prestable_scheme
    {C T V : Scheme.{u}} [CompactSpace T] [QuasiSeparatedSpace T]
    [CompactSpace V] [QuasiSeparatedSpace V]
    (p : C ⟶ T) [PrestableFamily p] (v : V ⟶ T)
    (A : DerivedCategory.{u + 1} (Mod[schemeStack C]))
    (e : A ≅ (J[C]).obj As[C, p]) :
    ∃ t : Square[(schemeStack (pullback p v)).toSchPseudofunctor;
        schemeStackMap (pullback.fst p v), schemeStackMap (pullback.snd p v);
        schemeStackMap p, schemeStackMap v],
      IsIso (nodalCartesianDerivedComparison t (DM[C]) (DM[T]) (DM[pullback p v]) (DM[V]) A) := by
  have pb := IsPullback.of_hasPullback p v
  obtain ⟨Q, ha, hf, hs⟩ := schemePullbackIsTwoCartesian pb
  let t := TwoCartesianSquareAt.mk Q ha hf hs
  have hc : cartesianSquareCell t = schemeNodalSquareCell pb := by
    apply Iso.ext
    ext i x
    exact Discrete.hom_eq
  have : CompactSpace C := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace C := AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated p
  have : PrestableFamily (pullback.snd p v) := PrestableFamily.of_isPullback pb
  have : CompactSpace (pullback p v : Scheme.{u}) :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace (pullback.snd p v)
  have : QuasiSeparatedSpace (pullback p v : Scheme.{u}) :=
    AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated (pullback.snd p v)
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C ωs[p] :=
    schemeNodalDualizingLine_isInvertible (𝟙 _) _ _ _
  have hω : Scheme.Modules.isFiniteLocallyFree C ωs[p] := ⟨inferInstance, inferInstance⟩
  have hCmp : IsIso (schemeFlatBaseChangeCmpCE p v (pullback.snd p v) (pullback.fst p v) pb
      As[C, p]) :=
    schemeFlatBaseChangeCmpCE_isIso_of_prestableFamily p v (pullback.snd p v)
      (pullback.fst p v) pb ωs[p] hω (-1)
  have hEq : nodalCartesianDerivedComparison t (DM[C]) (DM[T]) (DM[pullback p v]) (DM[V])
      ((J[C]).obj As[C, p]) =
      schemeFlatBaseChangeCmpCE p v (pullback.snd p v) (pullback.fst p v) pb As[C, p] := by
    obtain ⟨-, -, -, -, -, -, -, hCompEq⟩ :=
      dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
    rw [nodalCartesianDerivedComparison_def, dmDerivedBaseChangeComparisonOfCell_eq,
      schemeFlatBaseChangeCmpCE_eq_mate, hc,
      ← hCompEq (DM[T]) (DM[V]) (DM[pullback p v]) (schemeStackMap v)
        (schemeStackMap (pullback.snd p v)),
      ← hCompEq (DM[T]) (DM[C]) (DM[pullback p v]) (schemeStackMap p)
        (schemeStackMap (pullback.fst p v))]
  have hJ : IsIso (nodalCartesianDerivedComparison t (DM[C]) (DM[T]) (DM[pullback p v]) (DM[V])
      ((J[C]).obj As[C, p])) := by
    rw [hEq]
    exact hCmp
  refine ⟨t, ?_⟩
  rw [nodalCartesianDerivedComparison_eq_mate] at hJ ⊢
  exact (NatTrans.isIso_app_iff_of_iso _ e).mpr hJ

/-- If a pasted comparison and the second comparison are invertible, then pulling the first
comparison back along the second base map makes it invertible (in any universe `u`). -/
theorem isIso_map_of_pastedComparison_univ
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    (s : Square[Y.toSchPseudofunctor; k, q; f, g])
    (t : Square[Z.toSchPseudofunctor; i, r; q, j])
    (outer : Square[Z.toSchPseudofunctor; i.vcomp k, r; f, j.vcomp g])
    (he : (cartesianSquareCell outer).hom =
      Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (cartesianSquareCell s).hom (cartesianSquareCell t).hom)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (A : DerivedCategory.{u + 1} (Mod[X]))
    (ho : IsIso (nodalCartesianDerivedComparison outer hX hS hZ hW A))
    (hi : IsIso (nodalCartesianDerivedComparison t hY hT hZ hW
      ((dmStackDerivedPullback k hX hY).obj A))) :
    IsIso ((dmStackDerivedPullback j hT hW).map
      (nodalCartesianDerivedComparison s hX hS hY hT A)) := by
  have hcomp := isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
    (cartesianSquareCell s).hom (cartesianSquareCell t).hom
  have e := nodalCartesianDerivedComparison_pasting f hX hS s t outer
    (Iso.ext he) hY hT hZ hW A
  have cancel {a b c d z : DerivedCategory.{u + 1} (Mod[W])}
      {r : a ⟶ b} {t : b ⟶ z} {u : a ⟶ c} {v : c ⟶ d} {w : d ⟶ z}
      (h : r ≫ t = u ≫ v ≫ w) [IsIso r] [IsIso t] [IsIso u] [IsIso w] : IsIso v := by
    have : IsIso (u ≫ v ≫ w) := h ▸ inferInstanceAs (IsIso (r ≫ t))
    have : IsIso (v ≫ w) := IsIso.of_isIso_comp_left u _
    exact IsIso.of_isIso_comp_right v w
  refine @cancel _ _ _ _ _ _ _ _ _ _ e ho ?_ ?_ hi
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _ (NatIso.hom_app_isIso _ _)
  · exact NatIso.hom_app_isIso _ _

/-- When two successive comparisons are invertible, so is a comparison over any base arrow
2-isomorphic to the composite (in any universe `u`). -/
theorem exists_isIso_comparison_of_composite_univ
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W} {w : StackInGroupoids.Hom W S}
    (s : Square[Y.toSchPseudofunctor; k, q; f, g])
    (t : Square[Z.toSchPseudofunctor; i, r; q, j])
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := W.toSchPseudofunctor) (G := S.toSchPseudofunctor)) (j.vcomp g) w)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (A : DerivedCategory.{u + 1} (Mod[X]))
    (hs : IsIso (nodalCartesianDerivedComparison s hX hS hY hT A))
    (ht : IsIso (nodalCartesianDerivedComparison t hY hT hZ hW
      ((L(E[k, hX, hY])).obj A))) :
    ∃ o : Square[Z.toSchPseudofunctor; i.vcomp k, r; f, w],
      IsIso (nodalCartesianDerivedComparison o hX hS hZ hW A) := by
  obtain ⟨p, hp⟩ := exists_cartesianSquareCell_hcomp s t
  obtain ⟨o, ho⟩ := exists_cartesianSquareCell_changeBase p e
  refine ⟨o, ?_⟩
  have H := nodalCartesianDerivedComparison_paste s t o (Iso.refl _) e
  have key := H (by
    rw [ho]
    apply Iso.ext
    simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom,
      Bicategory.id_whiskerRight, Category.id_comp, hp]
    rfl) hX hS hY hT hZ hW A
  rw [← key]
  refine IsIso.comp_isIso' (NatIso.inv_app_isIso _ _) (IsIso.comp_isIso' ?_
    (IsIso.comp_isIso' ht ?_))
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _ hs
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _ (NatIso.hom_app_isIso _ _)

/-- A morphism in the small-étale derived category of a scheme in any universe `u` is an
isomorphism if it becomes an isomorphism after derived pullback along a jointly surjective
family of étale scheme morphisms. -/
theorem isIso_of_etaleSchemeCover (B : Scheme.{u})
    {K L : DerivedCategory.{u + 1} (Mod[schemeStack B])} (μ : K ⟶ L)
    (hcov : ∀ x : B, ∃ (V : Scheme.{u}) (v : V ⟶ B),
      Etale v ∧ (∃ y : V, v y = x) ∧
      IsIso ((L(E[schemeStackMap v, DM[B], DM[V]])).map μ)) :
    IsIso μ := by
  classical
  let V : B → Scheme.{u} := fun x => (hcov x).choose
  let r : ∀ x : B, V x ⟶ B := fun x => (hcov x).choose_spec.choose
  have hrEt : ∀ x : B, Etale (r x) := fun x => (hcov x).choose_spec.choose_spec.1
  have hry : ∀ x : B, ∃ y : V x, r x y = x := fun x => (hcov x).choose_spec.choose_spec.2.1
  have hIso : ∀ x : B, IsIso ((L(E[schemeStackMap (r x), DM[B], DM[V x]])).map μ) :=
    fun x => (hcov x).choose_spec.choose_spec.2.2
  let v : ∀ x : B, StackInGroupoids.Hom (schemeStack (V x)) (schemeStack B) :=
    fun x => schemeStackMap (r x)
  have hv : ∀ x : B, IsRepresentableWith (HoldsViaSome @Etale) (v x) := fun x => by
    have := hrEt x
    exact schemeStackMap_representableEtale (r x)
  have hjoint : ∀ (S : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack S) (schemeStack B))
      (s : S), ∃ (x : B) (R : SpaceRep (v x) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint S s := by
    intro S t s
    let φ : S ⟶ B := yoneda.preimage (homOfStrongTrans t)
    have hφ : yoneda.map φ = homOfStrongTrans t := yoneda.map_preimage _
    have htIso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack S).toSchPseudofunctor) (G := (schemeStack B).toSchPseudofunctor))
        (schemeStackMap φ) t := by
      rw [schemeStackMap_def, hφ]
      exact mapNatTransHomOfStrongTransIso t
    let x : B := φ s
    obtain ⟨y₀, hy₀⟩ := hry x
    obtain ⟨R, _⟩ := (hv x).2.2 S t
    obtain ⟨q, -, hq₂⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y₀ s hy₀
    let Z : Scheme.{u} := pullback (r x) φ
    let k : Z ⟶ V x := pullback.fst (r x) φ
    let l : Z ⟶ S := pullback.snd (r x) φ
    let θ₁ : ((v x).app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk k)) ≅
        ((schemeStackMap φ).app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk l)) :=
      eqToIso (show ULift.up (Discrete.mk (k ≫ r x)) = ULift.up (Discrete.mk (l ≫ φ)) from
        congrArg (fun m => ULift.up (Discrete.mk m)) (pullback.condition (f := r x) (g := φ)))
    let θ₂ : ((schemeStackMap φ).app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk l)) ≅
        (t.app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk l)) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp htIso ⟨op Z⟩)).app
        (ULift.up (Discrete.mk l))
    obtain ⟨m, -, hmBase⟩ := R.exists_map_of_iso k l (θ₁ ≪≫ θ₂)
    refine ⟨x, R, Points.map m (schemePoint Z q), ?_⟩
    rw [← pointsMap_comp, hmBase, schemePoint_map]
    exact congrArg (schemePoint S) hq₂
  let Pmap (x : B) := modulePullback.{u + 1} (Oet[schemeStack B]) (Oet[schemeStack (V x)])
    E[v x, DM[B], DM[V x]]
  have hexact (x : B) :=
    HodgeAtoms.Stack.etaleModulePullback_exact_and_kInjective (v x) (DM[B]) (DM[V x]) (hv x)
  have instLim (x : B) : PreservesFiniteLimits (Pmap x) := (hexact x).1
  have instColim (x : B) : PreservesFiniteColimits (Pmap x) := (hexact x).2.1
  have instAdd (x : B) : (Pmap x).Additive := by
    have : PreservesFiniteLimits (Pmap x) := instLim x
    exact Functor.additive_of_preserves_binary_products (Pmap x)
  have hReflect : JointlyReflectIsomorphisms Pmap :=
    @jointEtaleCharts_jointlyReflectIsomorphisms (schemeStack B) B (DM[B]) V v hv hjoint
      (fun x => DM[V x]) instLim instColim
  rw [DerivedCategory.isIso_iff]
  intro n
  rw [hReflect.isIso_iff]
  intro x
  have : PreservesFiniteLimits (Pmap x) := instLim x
  have : PreservesFiniteColimits (Pmap x) := instColim x
  have : (Pmap x).Additive := instAdd x
  have : IsIso ((L(E[v x, DM[B], DM[V x]])).map μ) := hIso x
  exact (CategoryTheory.Sheaf.ringedToposTotalLeftPullback_isIso_iff_homology
    (Oet[schemeStack B]) (Oet[schemeStack (V x)]) E[v x, DM[B], DM[V x]] μ n).mp inferInstance

end HodgeAtoms
