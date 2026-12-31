module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.chart_ring_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.ring_map_ext_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.chart_maps_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.dm_total_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.etale_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.chart_ring_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.scheme_chart_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.thickening_ring_sections
import HodgeAtoms.Nodes.Concepts.EtaleNilpotentThickeningObjectLift

/-!
# Ring maps to a thickening are determined on a cover

Let `x₀` be an object of a Deligne-Mumford stack `X` over a scheme `T` and let `i : T ⟶ T'` be a closed
immersion with nilpotent ideal. A map from the inverse image on `T` of the structure sheaf of `X` to
that of `T'`, over the structure sheaf of `T`, is determined by its values on the regular functions of
one affine étale chart of `X` around each point of `T'`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "Chart" T:max A:max => ((schemeEtaleComparisonFunctor T).obj A).object

set_option quotPrecheck false in
local notation "ChartF" T:max => schemeEtaleComparisonFunctor T ⋙
  inducedFunctor (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor => Q.object)

set_option quotPrecheck false in
/-- The morphism from the scheme stack of the base of an object classified by that object. -/
local notation "Class" X:max v:max =>
  (show StackInGroupoids.Hom (schemeStack (Pseudofunctor.CoGrothendieck.base v)) X from
    (StackInGroupoids.yonedaEquiv (Pseudofunctor.CoGrothendieck.base v) X).inverse.obj
      (Pseudofunctor.CoGrothendieck.fiber v))

set_option quotPrecheck false in
/-- The classifying morphism of `v` is an étale chart. -/
local notation "IsChart" X:max v:max => IsRepresentableWith (HoldsViaSome @Etale)
  ((StackInGroupoids.yonedaEquiv (Pseudofunctor.CoGrothendieck.base v) X).inverse.obj
    (Pseudofunctor.CoGrothendieck.fiber v))

set_option quotPrecheck false in
local notation "StackChart" X:max v:max hv:max =>
  (AlgebraicSpaceEtaleObject.mk (X := StackInGroupoids.toSchPseudofunctor X)
    (AlgSpace.ofScheme.obj (Pseudofunctor.CoGrothendieck.base v))
    ((StackInGroupoids.yonedaEquiv (Pseudofunctor.CoGrothendieck.base v) X).inverse.obj
      (Pseudofunctor.CoGrothendieck.fiber v)) hv)

set_option quotPrecheck false in
local notation "EtMk" f:max hf:max =>
  (show Scheme.Etale _ from MorphismProperty.Over.mk ⊤ f hf)

set_option quotPrecheck false in
local notation "Struct" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

set_option quotPrecheck false in
local notation "Geom" i:max =>
  inducedEtaleGeometricMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "PairPoint" i:max B:max =>
  sectionPairsToEtaleInverseImage (SchemeDM _) (SchemeDM _) (schemeStackMap i) (Chart _ B)

set_option quotPrecheck false in
/-- The section of the structure sheaf over a chart given by a regular function. -/
local notation "Fn" X:max S:max U:max =>
  fun f : Γ(S, ⊤) => (toSheafify (etaleTopology (StackInGroupoids.toSchPseudofunctor X))
    (structurePresheaf (StackInGroupoids.toSchPseudofunctor X))).app (op U)
      ((representedGlobalSectionsEvaluation S).symm f)

set_option quotPrecheck false in
/-- The morphism of étale schemes given by the restriction along `m`. -/
local notation "EtHom" m:max a:max ha:max ha₁:max =>
  (show EtMk (Pseudofunctor.CoGrothendieck.Hom.base (m ≫ a)) ha₁ ⟶
      EtMk (Pseudofunctor.CoGrothendieck.Hom.base a) ha from
    MorphismProperty.Over.homMk (Pseudofunctor.CoGrothendieck.Hom.base m) rfl trivial)

/-- Let `x₀` be an object of a Deligne-Mumford stack `X` over a scheme `T` and let `i : T ⟶ T'` be a
closed immersion with nilpotent ideal. Let `s` and `s'` be maps of sheaves of rings from the inverse
image on `T` of the structure sheaf of `X` to the inverse image of the structure sheaf of `T'`, both
compatible with the maps to the structure sheaf of `T`. If every point of `T'` is in the image of an
étale `e : W' ⟶ T'` with a morphism from the restriction of `x₀` to an affine étale chart of `X` at
which `s` and `s'` have the same values on regular functions, then `s = s'`. -/
theorem ringLift_ext_of_charts {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (x₀ : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) {T' : Scheme.{u}} (i : x₀.base ⟶ T')
    [IsClosedImmersion i] [Stacks.AlgebraicGeometry.UniversalHomeomorphism i]
    (hi : IsNilpotent (Scheme.Hom.ker i))
    (pr : ∀ ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (_ : r ⟶ v)
        (ha : Etale a.base) (hv : IsChart X v),
        (sectionPairPresheaf (Class X x₀) (StackChart X v hv) hX (SchemeDM (x₀.base))).obj
          (op (Chart (x₀.base) (EtMk (a.base) ha))))
    (hpr : ∀ ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (c : r ⟶ v)
        (ha : Etale a.base) (hv : IsChart X v),
        (pr a c ha hv).1 = AlgSpace.ofScheme.map c.base)
    (hres : ∀ ⦃r₁ r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ (m : r₁ ⟶ r) (a : r ⟶ x₀)
        (c : r ⟶ v) (ha : Etale a.base) (ha₁ : Etale (m ≫ a).base) (hv : IsChart X v),
        (sectionPairPresheaf (Class X x₀) (StackChart X v hv) hX (SchemeDM (x₀.base))).map
            ((ChartF (x₀.base)).map (EtHom m a ha ha₁)).op (pr a c ha hv) = pr (m ≫ a) (m ≫ c) ha₁ hv)
    (hpush : ∀ ⦃r v₁ v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀)
        (c : r ⟶ v₁) (n : v₁ ⟶ v) (ha : Etale a.base) (hv₁ : IsChart X v₁) (hv : IsChart X v),
        ∃ N : StackChart X v₁ hv₁ ⟶ StackChart X v hv, N.φ = AlgSpace.ofScheme.map n.base ∧
          ((sectionPairFunctor (Class X x₀) hX (SchemeDM (x₀.base))).map N).hom.app
            (op (Chart (x₀.base) (EtMk (a.base) ha))) (pr a c ha hv₁) = pr a (c ≫ n) ha hv)
    (hsurj : ∀ ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀)
        (ha : Etale a.base) (hv : IsChart X v)
        (p : (sectionPairPresheaf (Class X x₀) (StackChart X v hv) hX (SchemeDM (x₀.base))).obj
          (op (Chart (x₀.base) (EtMk (a.base) ha)))), ∃ c : r ⟶ v, pr a c ha hv = p)
    {s s' : (Sheaf.ringedInverseImage (inducedEtaleGeometricMorphism (Class X x₀) hX
        (SchemeDM (x₀.base)))).obj (Struct X) ⟶
      (Sheaf.ringedInverseImage (Geom i)).obj (Struct (schemeStack T'))}
    (hs : s ≫ (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
        (SchemeDM (x₀.base))).structureMap =
      (inducedEtaleRingedToposMorphism (Class X x₀) hX (SchemeDM (x₀.base))).structureMap)
    (hs' : s' ≫ (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
        (SchemeDM (x₀.base))).structureMap =
      (inducedEtaleRingedToposMorphism (Class X x₀) hX (SchemeDM (x₀.base))).structureMap)
    (hcov : ∀ y : T', ∃ (r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (W' : Scheme.{u})
      (a : r ⟶ x₀) (c : r ⟶ v) (j : r.base ⟶ W') (e : W' ⟶ T') (ha : Etale a.base)
      (hv : IsAffine v.base ∧ IsChart X v), Etale e ∧ IsPullback j a.base e i ∧ y ∈ Set.range e ∧
      ∀ f : Γ(v.base, ⊤),
        cotangentPulledBackRingSections
          (inducedEtaleGeometricMorphism (Class X x₀) hX (SchemeDM (x₀.base))) s
          ((sectionPairsToEtaleInverseImage hX (SchemeDM (x₀.base)) (Class X x₀)
            (StackChart X v hv.2)).hom.app (op (Chart (x₀.base) (EtMk (a.base) ha))) (pr a c ha hv.2))
          ((Fn X (v.base) (StackChart X v hv.2)) f) =
        cotangentPulledBackRingSections
          (inducedEtaleGeometricMorphism (Class X x₀) hX (SchemeDM (x₀.base))) s'
          ((sectionPairsToEtaleInverseImage hX (SchemeDM (x₀.base)) (Class X x₀)
            (StackChart X v hv.2)).hom.app (op (Chart (x₀.base) (EtMk (a.base) ha))) (pr a c ha hv.2))
          ((Fn X (v.base) (StackChart X v hv.2)) f)) : s = s' := by
  obtain ⟨Φ, hΦ, hnat, hval⟩ := exists_chartRingLift_of_pairs hX x₀ i pr hpr hres hpush s hs
  obtain ⟨Φ', hΦ', hnat', hval'⟩ := exists_chartRingLift_of_pairs hX x₀ i pr hpr hres hpush s' hs'
  obtain ⟨E, hEb, hEv, -, -⟩ := exists_chartFunctions.{u}
  let P := Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor
  have hci : @IsClosedImmersion (P.obj x₀) T' i := ‹@IsClosedImmersion x₀.base T' i›
  have hag : ∀ ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ ⦃W' : Scheme.{u}⦄
      (a : r ⟶ x₀) (c : r ⟶ v) (j : r.base ⟶ W') (e : W' ⟶ T') (hE : Etale e)
      (hv : IsAffine v.base ∧ IsChart X v) (h : IsPullback j a.base e i),
      Φ a c j e hE hv h = Φ' a c j e hE hv h := fun r v W' a c j e hE hv h =>
    chart_maps_eq_of_cover (p := P) (x₀ := x₀)
      (totalCategory_isStackInGroupoids.{u} X).isFiberedInGroupoids i hi
      (fun v => IsAffine v.base ∧ IsChart X v)
      (fun r v₁ v₂ c₁ c₂ h₁ h₂ y => exists_affine_etaleChart_overlap_etale c₁ c₂ h₁.2 h₂.2 y)
      Φ Φ' hΦ hΦ' hnat hnat' (fun y => by
        obtain ⟨r, v, W', a, c, j, e, ha, hv, he, h, hy, hf⟩ := hcov y
        refine ⟨r, v, W', a, c, j, e, he, hv, h, hy, ?_⟩
        have := hv.1
        obtain ⟨q, hq⟩ := exists_sectionPair_of_scheme i (EtMk (a.base) ha) (EtMk e he) j h.w
        refine ext_of_isAffine ?_
        ext f
        have h₁ := (hval a c j e he hv h ha q hq f).trans
          ((hf f).trans (hval' a c j e he hv h ha q hq f).symm)
        have h₂ := (bijective_pulledBackRingSections_of_universalHomeomorphism i
          (A := EtMk (a.base) ha) (B := EtMk e he) h q hq (Struct (schemeStack T'))).1 h₁
        exact (hEb (schemeStack T') W' _ (Chart T' (EtMk e he)).isEtale).1
          ((hEv _ _ _ _ _).trans (h₂.trans (hEv _ _ _ _ _).symm)))
      a c j e hE hv h
  refine ringMap_ext_of_sectionPairs hX x₀ pr hsurj fun r v a c ha hv f => ?_
  obtain ⟨W, j, hj⟩ := HodgeAtoms.exists_etale_nilpotent_thickening_object_lift i hi (EtMk (a.base) ha)
  obtain ⟨q, hq⟩ := exists_sectionPair_of_scheme i (EtMk (a.base) ha) (EtMk (W.hom) W.prop) j hj.w
  refine (hval a c j W.hom W.prop hv hj ha q hq f).symm.trans
    (Eq.trans ?_ (hval' a c j W.hom W.prop hv hj ha q hq f))
  rw [hag a c j W.hom W.prop hv hj]

end HodgeAtoms.Stack
