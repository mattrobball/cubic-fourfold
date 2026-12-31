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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.glue_chart_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.dm_total_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.etale_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.chart_ring_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.chart_section_pairs

/-!
# Extension of an object of a stack given by a ring map

Let `x₀` be an object of a Deligne-Mumford stack `X` over a scheme `T`, and let `i : T ⟶ T'` be a
closed immersion with nilpotent ideal. A map from the inverse image on `T` of the structure sheaf of
`X` to the inverse image of the structure sheaf of `T'`, compatible with the maps to the structure
sheaf of `T`, gives an extension of `x₀` to an object over `T'`.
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
/-- The morphism of étale schemes given by the restriction along `m`. -/
local notation "EtHom" m:max a:max ha:max ha₁:max =>
  (show EtMk (Pseudofunctor.CoGrothendieck.Hom.base (m ≫ a)) ha₁ ⟶
      EtMk (Pseudofunctor.CoGrothendieck.Hom.base a) ha from
    MorphismProperty.Over.homMk (Pseudofunctor.CoGrothendieck.Hom.base m) rfl trivial)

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

/-- Let `x₀` be an object of a Deligne-Mumford stack `X` over `T` and let `i : T ⟶ T'` be a closed
immersion with nilpotent ideal. A map `s` from the inverse image on `T` of the structure sheaf of `X`
to the inverse image of the structure sheaf of `T'`, compatible with the maps to the structure sheaf
of `T`, gives an object `x` over `T'` and a morphism from `x₀` to `x` over `i`. Étale locally on `T'`
the object `x` maps to affine étale charts of `X`, and there the pullback of regular functions is
given by `s`, on the section pairs `pr` of `exists_chartSectionPairs`. -/
theorem exists_extension_of_ringLift_of_pairs {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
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
    (s : (Sheaf.ringedInverseImage (inducedEtaleGeometricMorphism (Class X x₀) hX
        (SchemeDM (x₀.base)))).obj (Struct X) ⟶
      (Sheaf.ringedInverseImage (Geom i)).obj (Struct (schemeStack T')))
    (hs : s ≫ (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
        (SchemeDM (x₀.base))).structureMap =
      (inducedEtaleRingedToposMorphism (Class X x₀) hX (SchemeDM (x₀.base))).structureMap) :
    ∃ (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (ξ : x₀ ⟶ x), x.base = T' ∧
      (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).IsHomLift i ξ ∧
      ∀ y : T', ∃ (r z v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (a : r ⟶ x₀)
        (α : r ⟶ z) (ψ : z ⟶ v) (ζ : z ⟶ x) (e : z.base ⟶ T') (hE : Etale e)
        (hv : IsAffine v.base ∧ IsChart X v) (ha : Etale a.base),
        IsAffine z.base ∧ IsPullback α.base a.base e i ∧ y ∈ Set.range e ∧
        (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).IsHomLift e ζ ∧
        a ≫ ξ = α ≫ ζ ∧
          ∀ (q : (sectionPairPresheaf (schemeStackMap i) (Chart T' (EtMk e hE)) (SchemeDM T')
              (SchemeDM (x₀.base))).obj (op (Chart (x₀.base) (EtMk (a.base) ha)))),
            q.1 = AlgSpace.ofScheme.map α.base → ∀ f : Γ(v.base, ⊤),
            cotangentPulledBackRingSections (Geom i) (𝟙 _)
                ((PairPoint i (EtMk e hE)).hom.app (op (Chart (x₀.base) (EtMk (a.base) ha))) q)
                ((Fn (schemeStack T') (z.base) (Chart T' (EtMk e hE))) (ψ.base.appTop f)) =
              cotangentPulledBackRingSections
                (inducedEtaleGeometricMorphism (Class X x₀) hX (SchemeDM (x₀.base))) s
                ((sectionPairsToEtaleInverseImage hX (SchemeDM (x₀.base)) (Class X x₀)
                  (StackChart X v hv.2)).hom.app (op (Chart (x₀.base) (EtMk (a.base) ha)))
                  (pr a (α ≫ ψ) ha hv.2))
                ((Fn X (v.base) (StackChart X v hv.2)) f) := by
  obtain ⟨Φ, hΦ, hnat, hval⟩ := exists_chartRingLift_of_pairs hX x₀ i pr hpr hres hpush s hs
  let P := Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor
  have hci : @IsClosedImmersion (P.obj x₀) T' i := ‹@IsClosedImmersion x₀.base T' i›
  have huh : @Stacks.AlgebraicGeometry.UniversalHomeomorphism (P.obj x₀) T' i :=
    ‹@Stacks.AlgebraicGeometry.UniversalHomeomorphism x₀.base T' i›
  obtain ⟨x, ξ, hx, hξ, hloc⟩ := exists_extension_of_chart_maps (p := P) (x₀ := x₀)
    (totalCategory_isStackInGroupoids.{u} X) i hi
    (fun r₀ r x n m₁ m₂ hn h h' => by
      have hn' : Surjective n.base := hn
      have h₁ : P.IsHomLift (P.map m₁) m₂ := by
        rw [h]
        infer_instance
      exact totalCategory_hom_eq_of_surjective hX n.base m₁.base n m₁ m₂
        (inferInstanceAs (P.IsHomLift (P.map n) n))
        (inferInstanceAs (P.IsHomLift (P.map m₁) m₁)) h₁ h')
    (fun v => IsAffine v.base ∧ IsChart X v)
    (fun y => exists_affine_etaleChart hX x₀ y)
    (fun r v₁ v₂ c₁ c₂ h₁ h₂ y => exists_affine_etaleChart_overlap c₁ c₂ h₁.2 h₂.2 y)
    (fun r v W' a c j e _ hE hv h => Φ a c j e hE hv h)
    (fun r v W' a c j e _ hE hv h => hΦ a c j e hE hv h)
    (fun r v W' a c j e _ hE hv h r₁ v₁ W₁' a₁ c₁ j₁ e₁ _ hE₁ hv₁ h₁ m n μ hm hc hj he =>
      hnat a c j e hE hv h a₁ c₁ j₁ e₁ hE₁ hv₁ h₁ m n μ hm hc hj he)
  refine ⟨x, ξ, hx, hξ, fun y => ?_⟩
  obtain ⟨r, z, v, a, α, ψ, ζ, e, hA, hE, hv, h, hy, hζ, hsq, hψ⟩ := hloc y
  have ha : Etale a.base := MorphismProperty.of_isPullback (P := @Etale) h hE
  refine ⟨r, z, v, a, α, ψ, ζ, e, hE, hv, ha, hA, h, hy, hζ, hsq, fun q hq f => ?_⟩
  have h1 : ψ.base = Φ a (α ≫ ψ) α.base e hE hv h := hψ
  rw [h1]
  exact hval a (α ≫ ψ) α.base e hE hv h ha q hq f

/-- Let `x₀` be an object of a Deligne-Mumford stack `X` over `T` and let `i : T ⟶ T'` be a closed
immersion with nilpotent ideal. A map `s` from the inverse image on `T` of the structure sheaf of `X`
to the inverse image of the structure sheaf of `T'`, compatible with the maps to the structure sheaf
of `T`, gives an object `x` over `T'` and a morphism from `x₀` to `x` over `i`. Étale locally on `T'`
the object `x` maps to affine étale charts of `X`, and there the pullback of regular functions is
given by `s`. -/
@[blueprint "ring_lift_extension_exists"]
theorem exists_extension_of_ringLift {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (x₀ : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) {T' : Scheme.{u}} (i : x₀.base ⟶ T')
    [IsClosedImmersion i] [Stacks.AlgebraicGeometry.UniversalHomeomorphism i]
    (hi : IsNilpotent (Scheme.Hom.ker i))
    (s : (Sheaf.ringedInverseImage (inducedEtaleGeometricMorphism (Class X x₀) hX
        (SchemeDM (x₀.base)))).obj (Struct X) ⟶
      (Sheaf.ringedInverseImage (Geom i)).obj (Struct (schemeStack T')))
    (hs : s ≫ (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
        (SchemeDM (x₀.base))).structureMap =
      (inducedEtaleRingedToposMorphism (Class X x₀) hX (SchemeDM (x₀.base))).structureMap) :
    ∃ (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (ξ : x₀ ⟶ x), x.base = T' ∧
      (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).IsHomLift i ξ ∧
      ∀ y : T', ∃ (r z v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (a : r ⟶ x₀)
        (α : r ⟶ z) (ψ : z ⟶ v) (ζ : z ⟶ x) (e : z.base ⟶ T') (hE : Etale e)
        (hv : IsChart X v) (ha : Etale a.base),
        IsAffine z.base ∧ IsAffine v.base ∧ IsPullback α.base a.base e i ∧ y ∈ Set.range e ∧
        (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).IsHomLift e ζ ∧
        a ≫ ξ = α ≫ ζ ∧
        ∃ p : (sectionPairPresheaf (Class X x₀) (StackChart X v hv) hX (SchemeDM (x₀.base))).obj
            (op (Chart (x₀.base) (EtMk (a.base) ha))),
          p.1 = AlgSpace.ofScheme.map (α ≫ ψ).base ∧
          ∀ (q : (sectionPairPresheaf (schemeStackMap i) (Chart T' (EtMk e hE)) (SchemeDM T')
              (SchemeDM (x₀.base))).obj (op (Chart (x₀.base) (EtMk (a.base) ha)))),
            q.1 = AlgSpace.ofScheme.map α.base → ∀ f : Γ(v.base, ⊤),
            cotangentPulledBackRingSections (Geom i) (𝟙 _)
                ((PairPoint i (EtMk e hE)).hom.app (op (Chart (x₀.base) (EtMk (a.base) ha))) q)
                ((Fn (schemeStack T') (z.base) (Chart T' (EtMk e hE))) (ψ.base.appTop f)) =
              cotangentPulledBackRingSections
                (inducedEtaleGeometricMorphism (Class X x₀) hX (SchemeDM (x₀.base))) s
                ((sectionPairsToEtaleInverseImage hX (SchemeDM (x₀.base)) (Class X x₀)
                  (StackChart X v hv)).hom.app (op (Chart (x₀.base) (EtMk (a.base) ha))) p)
                ((Fn X (v.base) (StackChart X v hv)) f) := by
  obtain ⟨pr, hpr, hres, hpush⟩ := exists_chartSectionPairs hX x₀
  obtain ⟨x, ξ, hx, hξ, hloc⟩ := exists_extension_of_ringLift_of_pairs hX x₀ i hi pr hpr hres hpush s hs
  refine ⟨x, ξ, hx, hξ, fun y => ?_⟩
  obtain ⟨r, z, v, a, α, ψ, ζ, e, hE, hv, ha, hA, h, hy, hζ, hsq, hval⟩ := hloc y
  exact ⟨r, z, v, a, α, ψ, ζ, e, hE, hv.2, ha, hA, hv.1, h, hy, hζ, hsq, pr a (α ≫ ψ) ha hv.2,
    hpr a (α ≫ ψ) ha hv.2, hval⟩

end HodgeAtoms.Stack
