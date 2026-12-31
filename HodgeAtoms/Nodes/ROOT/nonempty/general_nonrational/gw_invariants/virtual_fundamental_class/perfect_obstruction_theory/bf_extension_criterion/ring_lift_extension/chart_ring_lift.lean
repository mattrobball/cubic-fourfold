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
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.chart_section_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.chart_ring_lift_values

/-!
# Maps of charts given by a ring map

Let `x₀` be an object of a Deligne-Mumford stack `X` over a scheme `T`, let `i : T ⟶ T'` be a
universal homeomorphism, and let `s` be a map from the inverse image on `T` of the structure sheaf of
`X` to the inverse image of the structure sheaf of `T'`, compatible with the maps to the structure
sheaf of `T`. For an étale morphism `W' ⟶ T'` with restriction `W` to `T` and a morphism from `x₀|W`
to an affine étale chart `v`, the map `s` gives a morphism from `W'` to `v` which extends the one from
`W` to `v`. These morphisms are natural.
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

/-- The maps of affine charts given by a map `s` from the inverse image of the structure sheaf of the
stack to the inverse image of the structure sheaf of `T'`, for a given compatible choice `pr` of the
section pairs of morphisms to charts: they extend the given maps and are natural, and on regular
functions they are given by the values of `s` at the pairs `pr`. -/
theorem exists_chartRingLift_of_pairs {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (x₀ : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) {T' : Scheme.{u}} (i : x₀.base ⟶ T')
    [Stacks.AlgebraicGeometry.UniversalHomeomorphism i]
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
    ∃ Φ : ∀ ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ ⦃W' : Scheme.{u}⦄
        (a : r ⟶ x₀) (_ : r ⟶ v) (j : r.base ⟶ W') (e : W' ⟶ T'), Etale e →
        (IsAffine v.base ∧ IsChart X v) → IsPullback j a.base e i → (W' ⟶ v.base),
      (∀ ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ ⦃W' : Scheme.{u}⦄
        (a : r ⟶ x₀) (c : r ⟶ v) (j : r.base ⟶ W') (e : W' ⟶ T') (hE : Etale e)
        (hv : IsAffine v.base ∧ IsChart X v) (h : IsPullback j a.base e i),
        j ≫ Φ a c j e hE hv h = c.base) ∧
      (∀ ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ ⦃W' : Scheme.{u}⦄
        (a : r ⟶ x₀) (c : r ⟶ v) (j : r.base ⟶ W') (e : W' ⟶ T') (hE : Etale e)
        (hv : IsAffine v.base ∧ IsChart X v) (h : IsPullback j a.base e i)
        ⦃r₁ v₁ : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ ⦃W₁' : Scheme.{u}⦄
        (a₁ : r₁ ⟶ x₀) (c₁ : r₁ ⟶ v₁) (j₁ : r₁.base ⟶ W₁') (e₁ : W₁' ⟶ T') (hE₁ : Etale e₁)
        (hv₁ : IsAffine v₁.base ∧ IsChart X v₁) (h₁ : IsPullback j₁ a₁.base e₁ i) (m : r₁ ⟶ r)
        (n : v₁ ⟶ v) (μ : W₁' ⟶ W'), m ≫ a = a₁ → m ≫ c = c₁ ≫ n → j₁ ≫ μ = m.base ≫ j →
        μ ≫ e = e₁ → μ ≫ Φ a c j e hE hv h = Φ a₁ c₁ j₁ e₁ hE₁ hv₁ h₁ ≫ n.base) ∧
      ∀ ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ ⦃W' : Scheme.{u}⦄
        (a : r ⟶ x₀) (c : r ⟶ v) (j : r.base ⟶ W') (e : W' ⟶ T') (hE : Etale e)
        (hv : IsAffine v.base ∧ IsChart X v) (h : IsPullback j a.base e i) (ha : Etale a.base),
          ∀ (q : (sectionPairPresheaf (schemeStackMap i) (Chart T' (EtMk e hE)) (SchemeDM T')
              (SchemeDM (x₀.base))).obj (op (Chart (x₀.base) (EtMk (a.base) ha)))),
            q.1 = AlgSpace.ofScheme.map j → ∀ f : Γ(v.base, ⊤),
            cotangentPulledBackRingSections (Geom i) (𝟙 _)
                ((PairPoint i (EtMk e hE)).hom.app (op (Chart (x₀.base) (EtMk (a.base) ha))) q)
                ((Fn (schemeStack T') W' (Chart T' (EtMk e hE))) ((Φ a c j e hE hv h).appTop f)) =
              cotangentPulledBackRingSections
                (inducedEtaleGeometricMorphism (Class X x₀) hX (SchemeDM (x₀.base))) s
                ((sectionPairsToEtaleInverseImage hX (SchemeDM (x₀.base)) (Class X x₀)
                  (StackChart X v hv.2)).hom.app (op (Chart (x₀.base) (EtMk (a.base) ha))) (pr a c ha hv.2))
                ((Fn X (v.base) (StackChart X v hv.2)) f) := by
  have hEt : ∀ ⦃r : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ ⦃W' : Scheme.{u}⦄
      (a : r ⟶ x₀) (j : r.base ⟶ W') (e : W' ⟶ T'), Etale e → IsPullback j a.base e i →
      Etale a.base := fun r W' a j e hE h => MorphismProperty.of_isPullback (P := @Etale) h hE
  have H := fun ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ ⦃W' : Scheme.{u}⦄
      (a : r ⟶ x₀) (c : r ⟶ v) (j : r.base ⟶ W') (e : W' ⟶ T') (hE : Etale e)
      (hv : IsAffine v.base ∧ IsChart X v) (h : IsPullback j a.base e i) =>
    haveI := hv.1
    exists_chartMap_of_ringMap hX (Class X x₀) i s (A := EtMk (a.base) (hEt a j e hE h))
      (B := EtMk e hE) (j := j) h
      ((StackInGroupoids.yonedaEquiv v.base X).inverse.obj v.fiber) hv.2
      (pr a c (hEt a j e hE h) hv.2)
  choose Φ hΦ using H
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro r v W' a c j e hE hv h
    have := hv.1
    exact chartMap_restrict hX (Class X x₀) i s hs (A := EtMk (a.base) (hEt a j e hE h))
      (B := EtMk e hE) (j := j) h.w _ hv.2 (pr a c (hEt a j e hE h) hv.2)
      (hpr a c (hEt a j e hE h) hv.2) (hΦ a c j e hE hv h)
  · intro r v W' a c j e hE hv h r₁ v₁ W₁' a₁ c₁ j₁ e₁ hE₁ hv₁ h₁ m n μ ha₁ hc hj he₁
    subst ha₁ he₁
    have ha := hEt a j e hE h
    have ha₁ := hEt (m ≫ a) j₁ (μ ≫ e) hE₁ h₁
    have := hv.1
    have := hv₁.1
    let m' : EtMk ((m ≫ a).base) ha₁ ⟶ EtMk (a.base) ha :=
      MorphismProperty.Over.homMk m.base rfl trivial
    let k : EtMk (μ ≫ e) hE₁ ⟶ EtMk e hE := MorphismProperty.Over.homMk μ rfl trivial
    obtain ⟨N, hN, hNpr⟩ := hpush (m ≫ a) c₁ n ha₁ hv₁.2 hv.2
    exact chartMap_natural hX (Class X x₀) i s (A₁ := EtMk ((m ≫ a).base) ha₁)
      (A := EtMk (a.base) ha) (B₁ := EtMk (μ ≫ e) hE₁) (B := EtMk e hE) (j₁ := j₁) (j := j)
      h₁ h.w m' k hj.symm _ hv₁.2 _ hv.2 N n.base hN (pr (m ≫ a) c₁ ha₁ hv₁.2) (pr a c ha hv.2)
      ((hres m a c ha ha₁ hv.2).trans
        ((congrArg (fun c' => pr (m ≫ a) c' ha₁ hv.2) hc).trans hNpr.symm))
      (hΦ (m ≫ a) c₁ j₁ (μ ≫ e) hE₁ hv₁ h₁) (hΦ a c j e hE hv h)
  · intro r v W' a c j e hE hv h ha
    exact hΦ a c j e hE hv h

/-- The maps of affine charts given by a map `s` from the inverse image of the structure sheaf of the
stack to the inverse image of the structure sheaf of `T'`: they extend the given maps and are natural,
and on regular functions they are given by `s`. -/
@[blueprint "chart_ring_lift_exists"]
theorem exists_chartRingLift {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (x₀ : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) {T' : Scheme.{u}} (i : x₀.base ⟶ T')
    [Stacks.AlgebraicGeometry.UniversalHomeomorphism i]
    (s : (Sheaf.ringedInverseImage (inducedEtaleGeometricMorphism (Class X x₀) hX
        (SchemeDM (x₀.base)))).obj (Struct X) ⟶
      (Sheaf.ringedInverseImage (Geom i)).obj (Struct (schemeStack T')))
    (hs : s ≫ (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
        (SchemeDM (x₀.base))).structureMap =
      (inducedEtaleRingedToposMorphism (Class X x₀) hX (SchemeDM (x₀.base))).structureMap) :
    ∃ Φ : ∀ ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ ⦃W' : Scheme.{u}⦄
        (a : r ⟶ x₀) (_ : r ⟶ v) (j : r.base ⟶ W') (e : W' ⟶ T'), Etale e →
        (IsAffine v.base ∧ IsChart X v) → IsPullback j a.base e i → (W' ⟶ v.base),
      (∀ ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ ⦃W' : Scheme.{u}⦄
        (a : r ⟶ x₀) (c : r ⟶ v) (j : r.base ⟶ W') (e : W' ⟶ T') (hE : Etale e)
        (hv : IsAffine v.base ∧ IsChart X v) (h : IsPullback j a.base e i),
        j ≫ Φ a c j e hE hv h = c.base) ∧
      (∀ ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ ⦃W' : Scheme.{u}⦄
        (a : r ⟶ x₀) (c : r ⟶ v) (j : r.base ⟶ W') (e : W' ⟶ T') (hE : Etale e)
        (hv : IsAffine v.base ∧ IsChart X v) (h : IsPullback j a.base e i)
        ⦃r₁ v₁ : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ ⦃W₁' : Scheme.{u}⦄
        (a₁ : r₁ ⟶ x₀) (c₁ : r₁ ⟶ v₁) (j₁ : r₁.base ⟶ W₁') (e₁ : W₁' ⟶ T') (hE₁ : Etale e₁)
        (hv₁ : IsAffine v₁.base ∧ IsChart X v₁) (h₁ : IsPullback j₁ a₁.base e₁ i) (m : r₁ ⟶ r)
        (n : v₁ ⟶ v) (μ : W₁' ⟶ W'), m ≫ a = a₁ → m ≫ c = c₁ ≫ n → j₁ ≫ μ = m.base ≫ j →
        μ ≫ e = e₁ → μ ≫ Φ a c j e hE hv h = Φ a₁ c₁ j₁ e₁ hE₁ hv₁ h₁ ≫ n.base) ∧
      ∀ ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ ⦃W' : Scheme.{u}⦄
        (a : r ⟶ x₀) (c : r ⟶ v) (j : r.base ⟶ W') (e : W' ⟶ T') (hE : Etale e)
        (hv : IsAffine v.base ∧ IsChart X v) (h : IsPullback j a.base e i) (ha : Etale a.base),
        ∃ p : (sectionPairPresheaf (Class X x₀) (StackChart X v hv.2) hX (SchemeDM (x₀.base))).obj
            (op (Chart (x₀.base) (EtMk (a.base) ha))),
          p.1 = AlgSpace.ofScheme.map c.base ∧
          ∀ (q : (sectionPairPresheaf (schemeStackMap i) (Chart T' (EtMk e hE)) (SchemeDM T')
              (SchemeDM (x₀.base))).obj (op (Chart (x₀.base) (EtMk (a.base) ha)))),
            q.1 = AlgSpace.ofScheme.map j → ∀ f : Γ(v.base, ⊤),
            cotangentPulledBackRingSections (Geom i) (𝟙 _)
                ((PairPoint i (EtMk e hE)).hom.app (op (Chart (x₀.base) (EtMk (a.base) ha))) q)
                ((Fn (schemeStack T') W' (Chart T' (EtMk e hE))) ((Φ a c j e hE hv h).appTop f)) =
              cotangentPulledBackRingSections
                (inducedEtaleGeometricMorphism (Class X x₀) hX (SchemeDM (x₀.base))) s
                ((sectionPairsToEtaleInverseImage hX (SchemeDM (x₀.base)) (Class X x₀)
                  (StackChart X v hv.2)).hom.app (op (Chart (x₀.base) (EtMk (a.base) ha))) p)
                ((Fn X (v.base) (StackChart X v hv.2)) f) := by
  obtain ⟨pr, hpr, hres, hpush⟩ := exists_chartSectionPairs hX x₀
  obtain ⟨Φ, h₁, h₂, h₃⟩ := exists_chartRingLift_of_pairs hX x₀ i pr hpr hres hpush s hs
  exact ⟨Φ, h₁, h₂, fun r v W' a c j e hE hv h ha =>
    ⟨pr a c ha hv.2, hpr a c ha hv.2, h₃ a c j e hE hv h ha⟩⟩

end HodgeAtoms.Stack
