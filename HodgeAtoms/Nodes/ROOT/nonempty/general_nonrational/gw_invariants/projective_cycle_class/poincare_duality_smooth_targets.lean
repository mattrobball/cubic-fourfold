module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child3
import HodgeAtoms.Nodes.«def».concept.poincare_dual.cap_bijective
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.complex_points_partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.complex_points_partition_public.projectiveComplexPoints.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting_public.component_splitting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Data.Finsupp.Interval
import Mathlib.FieldTheory.IsRealClosed.Real

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Set

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Nodes

/-- Rational Poincaré duality for smooth projective targets, over every integer
degree and summed over all connected components. Let `X` be a smooth closed
subscheme of `ℙⁿ_ℂ`, with connected components enumerated by `C`. The
topology on `ℙⁿ(ℂ)` is the fixed quotient Euclidean topology, coinduced
from the subtype topology by `Projectivization.mk'`, exactly as in
`component_splitting` — not an arbitrary topology binder. The complex
points of `X` and of its components are the sets
`projectiveComplexPoints n i` and
`projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, _⟩ ≫ i)` in `ℙⁿ(ℂ)`, with
the component-inclusion property `Xa a ⊆ XC` derived from
`component_splitting`. Each component's complex dimension `m a` is the number
supplied by `component_smooth_relative_dimension`, the Krull dimension of
the component scheme, for which the component structure morphism is smooth
of that relative dimension. Rational homology `rationalHomology` is Mathlib
singular homology extended by the zero `ℚ`-module in negative integer degrees,
and rational cohomology `rationalCohomology` is Tau Ceti singular cohomology
extended by the zero `ℚ`-module in negative integer degrees.

For every integer `k : ℤ`, the degree shift `2 * (m a : ℤ) - 2 * k` is taken in
`ℤ` (so for `k > m a` the degree is negative and the `a`-summand is the zero
`ℚ`-module), and the direct sum of cap-product maps
`D_{X,k} : ⨁_a H^{2m_a-2k}(X_a(ℂ); ℚ) →ₗ[ℚ] H_{2k}(X(ℂ); ℚ)`,
`(φ_a) ↦ ∑_a i_{a*}(φ_a ∩ [X_a]_ℚ)` is a `ℚ`-linear isomorphism. The manifold
and orientation data are existentially quantified, conjoining the
normalization condition that each component orientation `o a` has rational
fundamental class equal to the complex-oriented analytic fundamental class
from `analytic_manifold_orientation_fundamental_class (m a) (Ya a)`
transported along the canonical complex-point identification `e a` from the
complex points of `Ya a` to `Xa a`. The homeomorphism `e a` is pinned down, not
arbitrary: it sends a complex point `z : Spec ℂ ⟶ Ya a` to the class `[v]` of
`ℙⁿ(ℂ)` whose homogeneous vanishing ideal is the homogeneous prime of the image
point `i(z(pt))` of `ℙⁿ_ℂ` (for every homogeneous `f`, `f` lies in that prime iff
`f(v) = 0`). A closed point of `ℙⁿ_ℂ` determines its line, so this condition
determines `e a` uniquely; in particular no orientation-reversing self-map of
`X_a(ℂ)` can be absorbed into `e a`, and `[X_a]_ℚ` is the complex-oriented class.

In particular, when every component has the same complex dimension `mm`,
for every integer `k : ℤ` the pure-dimension cap map `pureCap mm hm k`
(`rationalPureCap` in degrees `0 ≤ k ≤ mm` and the zero map when `k < 0` or
`mm < k`, where the source or target degree is negative) is a `ℚ`-linear
isomorphism `H^{2mm-2k}(X(ℂ); ℚ) →ₗ[ℚ] H_{2k}(X(ℂ); ℚ)` whose inverse is
`PD_X : H_{2k}(X(ℂ); ℚ) ≃ₗ[ℚ] H^{2mm-2k}(X(ℂ); ℚ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets"]
theorem poincare_duality_smooth_targets
    (n : ℕ) (X : Scheme.{0})
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))
    [IsClosedImmersion i]
    [Smooth (i ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))))] :
    letI : TopologicalSpace (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
      TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
    let rationalCohomology (T : TopCat.{0}) (q : ℤ) : ModuleCat.{0} ℚ :=
      match q with
      | .ofNat d =>
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d).obj
          (Opposite.op T)
      | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ)
    let rationalHomology (T : TopCat.{0}) (q : ℤ) : ModuleCat.{0} ℚ :=
      match q with
      | .ofNat d => AlgebraicTopology.Singular.Homology ℚ T d
      | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ)
    ∀ (r : ℕ) (C : Fin r → Set X) (hC : ∀ a, IsClopen (C a))
      (hinj : Function.Injective C)
      (hcomp : ∀ a, ∃ x : X, C a = connectedComponent x)
      (hsurj : ∀ x : X, ∃ a, C a = connectedComponent x),
      let XC := projectiveComplexPoints n i
      let Xa := fun a => projectiveComplexPoints n
        (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i)
      let hsub : ∀ a, Xa a ⊆ XC := fun a =>
        ((HodgeAtoms.ComponentSplitting.component_splitting n X i r C hC hinj hcomp hsurj).2.2.2.2.2.2.2.2.1 a).choose
      let m : Fin r → ℕ := fun a =>
        Classical.choose (HodgeAtoms.Nodes.component_smooth_relative_dimension n X i r C hC hinj hcomp hsurj a)
      let hmSpec (a : Fin r) :=
        Classical.choose_spec (HodgeAtoms.Nodes.component_smooth_relative_dimension n X i r C hC hinj hcomp hsurj a)
      let Ya (a : Fin r) : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) := Over.mk
        (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i ≫
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))))
      (∀ a, Xa a ⊆ XC) ∧
      ∃ (hT2 : ∀ a, T2Space ↥(Xa a))
        (hChart : ∀ a, ChartedSpace (Fin (2 * m a) → ℝ) ↥(Xa a))
        (hCompact : ∀ a, CompactSpace ↥(Xa a))
        (o : ∀ a, @TauCeti.HomologicalOrientation ↥(Xa a) (Fin (2 * m a) → ℝ)
          inferInstance (hT2 a) inferInstance inferInstance inferInstance (hChart a) (2 * m a))
        (e : ∀ a, Homeomorph (AlgebraicGeometry.ComplexPoint (Ya a)) ↥(Xa a)),
        let componentCap (k : ℤ) (a : Fin r) :
            ↥(rationalCohomology (TopCat.of ↥(Xa a)) (2 * (m a : ℤ) - 2 * k)) →ₗ[ℚ]
              ↥(rationalHomology (TopCat.of ↥XC) (2 * k)) :=
          match k with
          | .ofNat t =>
            if h : t ≤ m a then
              ((CategoryTheory.eqToIso (congrArg (rationalHomology (TopCat.of ↥XC))
                  (show (2 * (Int.ofNat t) : ℤ) = Int.ofNat (2 * t) by
                    simp only [Int.ofNat_eq_natCast]; omega))).inv.hom).comp
                (((AlgebraicTopology.Singular.homologyMap ℚ (2 * t)
                  (TopCat.ofHom (⟨fun p => ⟨p.val, hsub a p.property⟩,
                    Continuous.subtype_mk continuous_subtype_val _⟩ :
                    C(↥(Xa a), ↥XC)))).comp
                  (@HodgeAtoms.Nodes.rationalCapWithFundamentalClass (2 * m a) ↥(Xa a)
                    inferInstance (hT2 a) (hChart a) (hCompact a) (o a)
                    (2 * m a - 2 * t) (2 * t)
                    (Nat.sub_add_cancel (Nat.mul_le_mul_left 2 h)))).comp
                  (CategoryTheory.eqToIso (congrArg (rationalCohomology (TopCat.of ↥(Xa a)))
                    (show (2 * (m a : ℤ) - 2 * (Int.ofNat t) : ℤ) =
                      Int.ofNat (2 * m a - 2 * t) by
                      simp only [Int.ofNat_eq_natCast]; omega))).hom.hom)
            else 0
          | .negSucc _ => 0
        let pureCap (mm : ℕ) (hm : ∀ a, m a = mm) (k : ℤ) :
            ↥(rationalCohomology (TopCat.of ↥XC) (2 * (mm : ℤ) - 2 * k)) →ₗ[ℚ]
              ↥(rationalHomology (TopCat.of ↥XC) (2 * k)) :=
          match k with
          | .ofNat t =>
            if ht : t ≤ mm then
              ((CategoryTheory.eqToIso (congrArg (rationalHomology (TopCat.of ↥XC))
                  (show (2 * (Int.ofNat t) : ℤ) = Int.ofNat (2 * t) by
                    simp only [Int.ofNat_eq_natCast]; omega))).inv.hom).comp
                ((HodgeAtoms.Nodes.rationalPureCap n r m XC Xa hsub
                  hT2 hChart hCompact o mm hm t ht).comp
                  (CategoryTheory.eqToIso (congrArg (rationalCohomology (TopCat.of ↥XC))
                    (show (2 * (mm : ℤ) - 2 * (Int.ofNat t) : ℤ) =
                      Int.ofNat (2 * mm - 2 * t) by
                      simp only [Int.ofNat_eq_natCast]; omega))).hom.hom)
            else 0
          | .negSucc _ => 0
        (∀ (a : Fin r) (z : AlgebraicGeometry.ComplexPoint (Ya a))
            (p : AlgebraicGeometry.Spec (CommRingCat.of ℂ))
            (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
            Projectivization.mk ℂ v hv = ((e a z : ↥(Xa a)) : Projectivization ℂ (Fin (n + 1) → ℂ)) →
            ∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ),
              f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d →
              (f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
                  from (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i) (z.left p)).asHomogeneousIdeal ↔
                MvPolynomial.eval v f = 0)) ∧
        (∀ a,
          (AlgebraicTopology.Singular.homologyMap ℚ (2 * m a)
            (TopCat.ofHom (⟨⇑(e a), (e a).continuous⟩ :
              C(AlgebraicGeometry.ComplexPoint (Ya a), ↥(Xa a)))))
            ((HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
              (TopCat.of (AlgebraicGeometry.ComplexPoint (Ya a))) (2 * m a)
              (Classical.choose
                (@HodgeAtoms.analytic_manifold_orientation_fundamental_class (m a) (Ya a)
                  (hmSpec a).2.2.1 (hmSpec a).2.1 (hmSpec a).2.2.2).2.2.2.exists)) =
          @HodgeAtoms.coefficientFundamentalClass ℚ _ (2 * m a) ↥(Xa a)
            inferInstance (hT2 a) (hChart a) (hCompact a) (o a)) ∧
        (∀ k : ℤ,
          Function.Bijective
            (DirectSum.toModule ℚ (Fin r)
              ↥(rationalHomology (TopCat.of ↥XC) (2 * k))
              (componentCap k)) ∧
          ∃ D_equiv :
              DirectSum (Fin r) (fun a =>
                ↥(rationalCohomology (TopCat.of ↥(Xa a)) (2 * (m a : ℤ) - 2 * k))) ≃ₗ[ℚ]
                ↥(rationalHomology (TopCat.of ↥XC) (2 * k)),
            D_equiv.toLinearMap =
              DirectSum.toModule ℚ (Fin r)
                ↥(rationalHomology (TopCat.of ↥XC) (2 * k))
                (componentCap k)) ∧
        (∀ mm : ℕ, ∀ hm : (∀ a, m a = mm),
          (∀ k : ℤ,
            Function.Bijective (pureCap mm hm k) ∧
            ∃ PD : ↥(rationalHomology (TopCat.of ↥XC) (2 * k)) ≃ₗ[ℚ]
                ↥(rationalCohomology (TopCat.of ↥XC) (2 * (mm : ℤ) - 2 * k)),
              PD.symm.toLinearMap = pureCap mm hm k) ∧
          (∀ (t : ℕ) (ht : t ≤ mm),
            Function.Bijective
              (HodgeAtoms.Nodes.rationalPureCap n r m XC Xa hsub
                hT2 hChart hCompact o mm hm t ht) ∧
            ∃ PD : ↥(AlgebraicTopology.Singular.Homology ℚ (TopCat.of ↥XC) (2 * t))
                ≃ₗ[ℚ] ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
                  (ModuleCat.of ℚ ℚ) (2 * mm - 2 * t)).obj (Opposite.op (TopCat.of ↥XC))),
              PD.symm.toLinearMap =
                HodgeAtoms.Nodes.rationalPureCap n r m XC Xa hsub
                  hT2 hChart hCompact o mm hm t ht)) := by
  classical
  intro rationalCohomology rationalHomology r C hC hinj hcomp hsurj XC Xa hsub m hmSpec Ya
  let split := HodgeAtoms.ComponentSplitting.component_splitting n X i r C hC hinj hcomp hsurj
  let T := TopCat.of ↥XC
  let S (a : Fin r) := TopCat.of ↥(Xa a)
  let inc (a : Fin r) : S a ⟶ T :=
    TopCat.ofHom ⟨Set.inclusion (hsub a), Continuous.subtype_mk continuous_subtypeVal _⟩
  have homSplit (q : ℕ) : Function.Bijective
      (DirectSum.toModule ℚ (Fin r) (AlgebraicTopology.Singular.Homology ℚ T q)
        (fun a => AlgebraicTopology.Singular.homologyMap ℚ q (inc a))) := by
    let F : ModuleCat.{0} ℚ ⥤ TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
      AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) q
    let e := F.mapIso (ULift.moduleEquiv (R := ℚ) (M := ℚ)).symm.toModuleIso
    let E (U : TopCat) := (e.app U).toLinearEquiv
    let L := DirectSum.toModule ℚ (Fin r) ((F.obj (ModuleCat.of ℚ (ULift ℚ))).obj T)
      (fun a => ((F.obj (ModuleCat.of ℚ (ULift ℚ))).map (inc a)).hom)
    let H := DirectSum.toModule ℚ (Fin r) ((F.obj (ModuleCat.of ℚ ℚ)).obj T)
      (fun a => ((F.obj (ModuleCat.of ℚ ℚ)).map (inc a)).hom)
    let B := DirectSum.congrLinearEquiv (fun a => E (S a))
    have hL : Function.Bijective L := split.2.2.2.2.2.2.2.2.2.1 (Int.ofNat q) hsub
    have comm : (E T).toLinearMap.comp H = L.comp B.toLinearMap := by
      apply DirectSum.linearMap_ext
      intro a
      ext x
      simp only [LinearMap.comp_apply, H, L, DirectSum.toModule_lof,
        DirectSum.congrLinearEquiv_toLinearMap, B, DirectSum.lmap_lof]
      exact congrArg (fun g => g.hom x) (e.hom.naturality (inc a))
    have hb : Function.Bijective (L.comp B.toLinearMap) := hL.comp B.bijective
    rw [← comm] at hb
    exact (Function.Bijective.of_comp_iff' (E T).bijective H).mp hb
  let H (q : ℕ) (U : TopCat.{0}) :=
    AlgebraicTopology.Singular.Homology ℚ U q
  let F (p : ℕ) :=
    TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p
  let B (p : ℕ) (U : TopCat.{0}) := (F p).obj (Opposite.op U)
  let res (p : ℕ) : B p T →ₗ[ℚ] (∀ a, B p (S a)) :=
    LinearMap.pi fun a => ((F p).map (inc a).op).hom
  have resSplit (p : ℕ) : Function.Bijective (res p) :=
    split.2.2.2.2.2.2.2.2.2.2 (Int.ofNat p) hsub
  refine ⟨hsub, ?_⟩
  have componentData : ∀ a, ∃ (hT2 : T2Space ↥(Xa a))
      (hChart : ChartedSpace (Fin (2 * m a) → ℝ) ↥(Xa a))
      (hCompact : CompactSpace ↥(Xa a))
      (o : @TauCeti.HomologicalOrientation ↥(Xa a) (Fin (2 * m a) → ℝ)
        inferInstance hT2 inferInstance inferInstance inferInstance hChart (2 * m a))
      (e : Homeomorph (AlgebraicGeometry.ComplexPoint (Ya a)) ↥(Xa a)),
      (∀ (z : AlgebraicGeometry.ComplexPoint (Ya a))
          (p : AlgebraicGeometry.Spec (CommRingCat.of ℂ))
          (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
          Projectivization.mk ℂ v hv = (e z).val →
          ∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ),
            f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d →
            (f ∈ (show ProjectiveSpectrum
                  (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
                from (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i) (z.left p)).asHomogeneousIdeal ↔
              MvPolynomial.eval v f = 0)) ∧
      (AlgebraicTopology.Singular.homologyMap ℚ (2 * m a)
        (TopCat.ofHom (⟨⇑e, e.continuous⟩ :
          C(AlgebraicGeometry.ComplexPoint (Ya a), ↥(Xa a)))))
        ((HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
          (TopCat.of (AlgebraicGeometry.ComplexPoint (Ya a))) (2 * m a)
          (Classical.choose
            (@HodgeAtoms.analytic_manifold_orientation_fundamental_class (m a) (Ya a)
              (hmSpec a).2.2.1 (hmSpec a).2.1 (hmSpec a).2.2.2).2.2.2.exists)) =
        @HodgeAtoms.coefficientFundamentalClass ℚ _ (2 * m a) ↥(Xa a)
          inferInstance hT2 hChart hCompact o := by
    intro a
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
    let ja : Scheme.Opens.toScheme (⟨C a, (hC a).isOpen⟩ : X.Opens) ⟶ Proj 𝒜 :=
      Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i
    have : IsClosedImmersion ja := (split.2.2.2.2.1 a).1
    let stdIso : Proj 𝒜 ≅ ProjectiveSpace.{0, 0} (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) :=
      HodgeAtoms.standardProjectiveComparison n
    let P : Over (Spec (CommRingCat.of ℂ)) := Over.mk (Proj.projToSpec (Fin (n + 1)) ℂ)
    let Q : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))
    have hstd_fst :
        stdIso.hom ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) =
        Proj.projToSpec (Fin (n + 1)) ℂ :=
      IsPullback.isoPullback_hom_fst _
    have hstd_snd :
        stdIso.hom ≫
          Limits.pullback.snd
            (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
            (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading n))) =
        @Proj.projMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _
          (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) :=
      IsPullback.isoPullback_hom_snd _
    let isoP : P ≅ Q := Over.isoMk stdIso hstd_fst
    let jOver : Ya a ⟶ P := Over.homMk ja (by
      simp only [Ya, P, ja, Proj.projToSpec, Category.assoc]; rfl)
    let jQ : Ya a ⟶ Q := jOver ≫ isoP.hom
    have : IsClosedImmersion jQ.left := by
      change IsClosedImmersion (ja ≫ stdIso.hom)
      infer_instance
    have hcontProj : Continuous
        (ComplexProjectiveSpace.projectivizationToComplexPoint (n := n)) :=
      ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := n)
    have hinjProj : Function.Injective
        (ComplexProjectiveSpace.projectivizationToComplexPoint (n := n)) :=
      HodgeAtoms.projectivization_injective n
    have hsurjProj : Function.Surjective
        (ComplexProjectiveSpace.projectivizationToComplexPoint (n := n)) :=
      ComplexProjectiveSpace.surjective_projectivizationToComplexPoint (n := n)
    let hProjHomeo : Projectivization ℂ (Fin (n + 1) → ℂ) ≃ₜ ComplexPoint Q :=
      hcontProj.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinjProj, hsurjProj⟩)
    let g : ComplexPoint (Ya a) → Projectivization ℂ (Fin (n + 1) → ℂ) :=
      fun z => hProjHomeo.symm (Point.map jQ z)
    have hg_emb : Topology.IsEmbedding g :=
      hProjHomeo.symm.isEmbedding.comp
        (ComplexPoint.isClosedEmbedding_map_of_closedImmersion jQ).isEmbedding
    -- Explicit point in `Proj ℂ[x₀,…,xₙ]` corresponding to a nonzero vector `v`.
    have hpoint (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
        ∃ qC : Spec (CommRingCat.of ℂ) ⟶ Proj 𝒜,
          qC ≫ stdIso.hom = ComplexProjectiveSpace.vectorToProjectiveSpace v hv ∧
          ∀ (p : Spec (CommRingCat.of ℂ)) (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ),
            f ∈ 𝒜 d →
            (f ∈ (show ProjectiveSpectrum 𝒜 from qC p).asHomogeneousIdeal ↔
              MvPolynomial.eval v f = 0) := by
      obtain ⟨k, hvk⟩ := ComplexProjectiveSpace.exists_coordinate_ne_zero v hv
      let R := ULift.{0, 0} ℤ
      let : Algebra R ℂ := ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra
      let xk : MvPolynomial (Fin (n + 1)) ℂ := Proj.gradedMap R ℂ (MvPolynomial.X k)
      have hxk_eq : xk = MvPolynomial.X k := Proj.gradedMap_X R ℂ k
      have hxk : xk ∈ 𝒜 1 := by
        rw [hxk_eq]
        simpa [𝒜, MvPolynomial.mem_homogeneousSubmodule] using
          MvPolynomial.isHomogeneous_X ℂ k
      let ev : MvPolynomial (Fin (n + 1)) ℂ →+* ℂ := MvPolynomial.eval v
      have hevk : ev xk = v k := by rw [hxk_eq]; simp [ev]
      let evAway : HomogeneousLocalization.Away 𝒜 xk →+* ℂ :=
        (IsLocalization.Away.lift (S := Localization.Away xk) xk
          (show IsUnit (ev xk) by rw [hevk]; exact isUnit_iff_ne_zero.mpr hvk)).comp
          (algebraMap (HomogeneousLocalization.Away 𝒜 xk) (Localization.Away xk))
      let qC : Spec (CommRingCat.of ℂ) ⟶ Proj 𝒜 :=
        Spec.map (CommRingCat.ofHom evAway) ≫ Proj.awayι 𝒜 xk hxk Nat.one_pos
      refine ⟨qC, ?_, ?_⟩
      · apply Limits.pullback.hom_ext
        · change (qC ≫ stdIso.hom) ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) =
            ComplexProjectiveSpace.vectorToProjectiveSpace v hv ≫
              ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ))
          rw [Category.assoc, hstd_fst, ComplexProjectiveSpace.vectorToProjectiveSpace_toBase]
          dsimp only [qC]
          rw [Category.assoc, Proj.awayι_projToSpec, ← Spec.map_comp]
          have hid : CommRingCat.ofHom (algebraMap ℂ (HomogeneousLocalization.Away 𝒜 xk)) ≫
              CommRingCat.ofHom evAway = 𝟙 (CommRingCat.of ℂ) := by
            apply CommRingCat.hom_ext
            apply RingHom.ext
            intro c
            change evAway (algebraMap ℂ (HomogeneousLocalization.Away 𝒜 xk) c) = c
            simp only [evAway, RingHom.coe_comp, Function.comp_apply,
              HomogeneousLocalization.algebraMap_apply]
            change (IsLocalization.Away.lift (S := Localization.Away xk) xk _)
              (algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (Localization.Away xk)
                (MvPolynomial.C c)) = c
            rw [IsLocalization.Away.lift_eq]
            simp [ev]
          rw [hid, Spec.map_id]
        · calc
            (qC ≫ stdIso.hom) ≫
                Limits.pullback.snd
                  (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
                  (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading n))) =
              qC ≫ (stdIso.hom ≫
                Limits.pullback.snd
                  (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
                  (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading n)))) :=
              Category.assoc _ _ _
            _ = qC ≫ @Proj.projMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _
                  (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) := by
              rw [hstd_snd]
            _ = ComplexProjectiveSpace.vectorToProjectiveSpace v hv ≫
                  Limits.pullback.snd
                    (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
                    (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading n))) := by
              refine Eq.trans ?_ (Limits.pullback.lift_snd (𝟙 (Spec (CommRingCat.of ℂ)))
                (ComplexProjectiveSpace.chartIntegralProj v hv) _).symm
              rw [ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt v hv k hvk]
              dsimp only [qC, ComplexProjectiveSpace.chartIntegralProjAt]
              have haway :
                  Proj.awayι 𝒜 xk hxk Nat.one_pos ≫ Proj.projMap (Fin (n + 1)) R ℂ =
                    Spec.map (CommRingCat.ofHom
                      (HomogeneousLocalization.Away.map (Proj.gradedMap R ℂ) (MvPolynomial.X k))) ≫
                      Proj.awayι (ComplexProjectiveSpace.UniversalGrading n) (MvPolynomial.X k)
                        (MvPolynomial.isHomogeneous_X _ _) zero_lt_one :=
                Proj.awayι_comp_map (Proj.gradedMap R ℂ)
                  (Proj.irrelevant_le_map_gradedMap (Fin (n + 1)) R ℂ) zero_lt_one
                  (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X R k)
              rw [Category.assoc, haway, ← Category.assoc, ← Spec.map_comp]
              congr 2
              apply CommRingCat.hom_ext
              apply ComplexProjectiveSpace.awayRingHom_ext k
              · intro c
                exact DFunLike.congr_fun
                  (ComplexProjectiveSpace.degreeZero_ringHom_unique
                    ((evAway.comp (HomogeneousLocalization.Away.map (Proj.gradedMap R ℂ)
                        (MvPolynomial.X k))).comp
                      (HomogeneousLocalization.fromZeroRingHom
                        (ComplexProjectiveSpace.UniversalGrading n)
                        (Submonoid.powers (MvPolynomial.X k))))
                    ((ComplexProjectiveSpace.awayCoordinateEvaluation v k hvk).comp
                      (HomogeneousLocalization.fromZeroRingHom
                        (ComplexProjectiveSpace.UniversalGrading n)
                        (Submonoid.powers (MvPolynomial.X k))))) c
              · intro j
                change evAway (HomogeneousLocalization.Away.map (Proj.gradedMap R ℂ)
                    (MvPolynomial.X k) (ComplexProjectiveSpace.chartCoordinate k j)) =
                  ComplexProjectiveSpace.awayCoordinateEvaluation v k hvk
                    (ComplexProjectiveSpace.chartCoordinate k j)
                unfold ComplexProjectiveSpace.chartCoordinate
                rw [ComplexProjectiveSpace.awayCoordinateEvaluation_mk (d := 1)
                    (r := MvPolynomial.X j)
                    (hr := by simpa using MvPolynomial.isHomogeneous_X (ULift ℤ) j)]
                erw [HomogeneousLocalization.Away.map_mk]
                simp only [evAway, RingHom.coe_comp, Function.comp_apply,
                  HomogeneousLocalization.algebraMap_apply]
                rw [HomogeneousLocalization.Away.val_mk,
                  Localization.awayLift_mk ev xk (Proj.gradedMap R ℂ (MvPolynomial.X j)) (v k)⁻¹
                    (by rw [hevk]; exact mul_inv_cancel₀ hvk) 1,
                  Proj.gradedMap_X]
                simp [ev]
      · intro p d f hf
        have hp : p = PrimeSpectrum.mk (⊥ : Ideal ℂ) Ideal.isPrime_bot :=
          PrimeSpectrum.ext (@Ideal.eq_bot_of_prime ℂ _ p.asIdeal p.isPrime)
        let qSpec : Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 xk)) :=
          PrimeSpectrum.mk (RingHom.ker evAway) (RingHom.ker_isPrime evAway)
        have hq : (Spec.map (CommRingCat.ofHom evAway)) p = qSpec := by
          rw [hp]
          apply PrimeSpectrum.ext
          change Ideal.comap evAway ⊥ = RingHom.ker evAway
          rfl
        change f ∈ (Proj.awayι 𝒜 xk hxk Nat.one_pos
            ((Spec.map (CommRingCat.ofHom evAway)) p)).asHomogeneousIdeal ↔ _
        rw [hq]
        let x : (Proj.basicOpen 𝒜 xk).toScheme :=
          (Proj.basicOpenIsoSpec 𝒜 xk hxk Nat.one_pos).inv qSpec
        have hqx : Proj.awayι 𝒜 xk hxk Nat.one_pos qSpec = x.1 := rfl
        have hxspec : (ProjectiveSpectrum.Proj.toSpec 𝒜 xk).base x = qSpec := by
          change (Proj.basicOpenIsoSpec 𝒜 xk hxk Nat.one_pos).hom
            ((Proj.basicOpenIsoSpec 𝒜 xk hxk Nat.one_pos).inv qSpec) = qSpec
          rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
          rfl
        let fraction : HomogeneousLocalization.NumDenSameDeg 𝒜 (.powers xk) :=
          ⟨d, ⟨f, hf⟩, ⟨xk ^ d, by simpa using SetLike.pow_mem_graded d hxk⟩, ⟨d, rfl⟩⟩
        rw [hqx, ← ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜 x fraction, hxspec]
        change _ ∈ RingHom.ker evAway ↔ _
        simp only [RingHom.mem_ker, evAway, RingHom.coe_comp, Function.comp_apply,
          HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_mk, fraction]
        rw [Localization.awayLift_mk ev xk f (v k)⁻¹
          (by rw [hevk]; exact mul_inv_cancel₀ hvk) d]
        constructor
        · intro hzero
          exact (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero _ (inv_ne_zero hvk))
        · intro hzero
          rw [show ev f = 0 from hzero]
          simp
    have hcoord_g : ∀ (z : ComplexPoint (Ya a)) (p : Spec (CommRingCat.of ℂ))
        (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv = g z →
        ∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ), f ∈ 𝒜 d →
          (f ∈ (show ProjectiveSpectrum 𝒜 from ja (z.left p)).asHomogeneousIdeal ↔
            MvPolynomial.eval v f = 0) := by
      intro z p v hv hgv d f hf
      obtain ⟨qC, hqC_iso, hqC_ideal⟩ := hpoint v hv
      have hmap : Point.map jQ z = ComplexProjectiveSpace.vectorToComplexPoint v hv := by
        have h1 := congrArg hProjHomeo hgv
        change ComplexProjectiveSpace.projectivizationToComplexPoint (Projectivization.mk ℂ v hv) =
          hProjHomeo (hProjHomeo.symm (Point.map jQ z)) at h1
        rw [ComplexProjectiveSpace.projectivizationToComplexPoint_mk,
          hProjHomeo.apply_symm_apply] at h1
        exact h1.symm
      have hleft : (z.left ≫ ja) ≫ stdIso.hom = qC ≫ stdIso.hom := by
        rw [hqC_iso]
        have h2 := congrArg CommaMorphism.left hmap
        change z.left ≫ (ja ≫ stdIso.hom) = ComplexProjectiveSpace.vectorToProjectiveSpace v hv at h2
        simpa [Category.assoc] using h2
      have hja_eq : z.left ≫ ja = qC :=
        (cancel_mono stdIso.hom).mp hleft
      have hpt_eq : ja (z.left p) = qC p := by
        rw [← Scheme.Hom.comp_apply, hja_eq]
      rw [hpt_eq]
      exact hqC_ideal p d f hf
    have hrange_g : Set.range g = Xa a := by
      ext w
      constructor
      · rintro ⟨z, rfl⟩
        induction hgw : g z using Projectivization.ind with
        | h v hv =>
          exact mem_projectiveComplexPoints_of_point n ja v hv
            (z.left (IsLocalRing.closedPoint ℂ))
            (hcoord_g z (IsLocalRing.closedPoint ℂ) v hv hgw.symm)
      · intro hw
        induction w using Projectivization.ind with
        | h v hv =>
          obtain ⟨y, hy⟩ := exists_point_of_mem_projectiveComplexPoints n ja v hv hw
          obtain ⟨qC, hqC_iso, hqC_ideal⟩ := hpoint v hv
          let pt : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
          have hja_y : ja y = qC pt := by
            apply ProjectiveSpectrum.ext
            apply HomogeneousIdeal.ext'
            intro d f hf
            exact (hy d f hf).trans (hqC_ideal pt d f hf).symm
          have hmem_range :
              (ComplexProjectiveSpace.vectorToComplexPoint v hv).underlying ∈ Set.range jQ.left := by
            refine ⟨y, ?_⟩
            change stdIso.hom (ja y) = ComplexProjectiveSpace.vectorToProjectiveSpace v hv pt
            rw [hja_y]
            change (qC ≫ stdIso.hom) pt = ComplexProjectiveSpace.vectorToProjectiveSpace v hv pt
            rw [hqC_iso]
          have hmem_map : ComplexProjectiveSpace.vectorToComplexPoint v hv ∈
              Set.range (Point.map jQ) := by
            rw [ComplexPoint.range_map_of_closedImmersion jQ]
            exact hmem_range
          obtain ⟨z, hz⟩ := hmem_map
          refine ⟨z, ?_⟩
          dsimp only [g]
          rw [hz]
          change hProjHomeo.symm (hProjHomeo (Projectivization.mk ℂ v hv)) = _
          exact hProjHomeo.symm_apply_apply (Projectivization.mk ℂ v hv)
    let e : ComplexPoint (Ya a) ≃ₜ ↥(Xa a) :=
      hg_emb.toHomeomorph.trans (Homeomorph.setCongr hrange_g)
    have he_val (z : ComplexPoint (Ya a)) : (e z).val = g z := rfl
    have : SmoothOfRelativeDimension (m a) (Ya a).hom := (hmSpec a).2.1
    have hgeo := @HodgeAtoms.analytic_manifold_orientation_fundamental_class (m a) (Ya a)
      (hmSpec a).2.2.1 (hmSpec a).2.1 (hmSpec a).2.2.2
    have hCompactY : CompactSpace (ComplexPoint (Ya a)) := hgeo.1.1
    have hT2Y : T2Space (ComplexPoint (Ya a)) := hgeo.1.2.2.1
    have hManY := hgeo.1.2.2.2.2
    obtain ⟨hRealCharts, oY, hoY⟩ :=
      @HodgeAtoms.complexChartTauOrientation (m a) (ComplexPoint (Ya a))
        inferInstance hT2Y hCompactY inferInstance hManY
    have hT2_a : T2Space ↥(Xa a) := e.symm.isEmbedding.t2Space
    have hCompact_a : CompactSpace ↥(Xa a) := e.compactSpace
    let : ChartedSpace (Fin (2 * m a) → ℝ) (ComplexPoint (Ya a)) := hRealCharts
    let : ChartedSpace (ComplexPoint (Ya a)) ↥(Xa a) :=
      e.symm.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
    let hChart_a : ChartedSpace (Fin (2 * m a) → ℝ) ↥(Xa a) :=
      ChartedSpace.comp (Fin (2 * m a) → ℝ) (ComplexPoint (Ya a)) ↥(Xa a)
    let o_a : @TauCeti.HomologicalOrientation ↥(Xa a) (Fin (2 * m a) → ℝ)
        inferInstance hT2_a inferInstance inferInstance inferInstance hChart_a (2 * m a) :=
      @TauCeti.HomologicalOrientation.comap
        ↥(Xa a) (ComplexPoint (Ya a)) (Fin (2 * m a) → ℝ)
        inferInstance hT2_a inferInstance hT2Y inferInstance inferInstance inferInstance
        hChart_a hRealCharts (2 * m a) (⇑e.symm) oY e.symm.isOpenEmbedding
    have hfund_eq :
        (TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint (Ya a))) (2 * m a)).hom
          (@TauCeti.HomologicalOrientation.fundamentalClass
            (ComplexPoint (Ya a)) (Fin (2 * m a) → ℝ) inferInstance hT2Y
            inferInstance inferInstance inferInstance hRealCharts (2 * m a)
            oY (Module.finrank_fin_fun ℝ) hCompactY) =
        Classical.choose hgeo.2.2.2.exists :=
      hgeo.2.2.2.unique hoY (Classical.choose_spec hgeo.2.2.2.exists)
    have hcomap_fund :
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m a)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom (⟨⇑e, e.continuous⟩ : C(ComplexPoint (Ya a), ↥(Xa a))))).hom
          (@TauCeti.HomologicalOrientation.fundamentalClass
            (ComplexPoint (Ya a)) (Fin (2 * m a) → ℝ) inferInstance hT2Y
            inferInstance inferInstance inferInstance hRealCharts (2 * m a)
            oY (Module.finrank_fin_fun ℝ) hCompactY) =
        @TauCeti.HomologicalOrientation.fundamentalClass
          ↥(Xa a) (Fin (2 * m a) → ℝ) inferInstance hT2_a
          inferInstance inferInstance inferInstance hChart_a (2 * m a)
          o_a (Module.finrank_fin_fun ℝ) hCompact_a := by
      have h1 := @TauCeti.HomologicalOrientation.mapFundamentalClass_comap_comp
        (ComplexPoint (Ya a)) (Fin (2 * m a) → ℝ) inferInstance hT2Y
        inferInstance inferInstance inferInstance hRealCharts (2 * m a)
        oY (Module.finrank_fin_fun ℝ) hCompactY
        ↥(Xa a) inferInstance ↥(Xa a) inferInstance hT2_a hChart_a hCompact_a
        e.symm (⟨⇑e, e.continuous⟩ : C(ComplexPoint (Ya a), ↥(Xa a)))
      have hid : (⟨⇑e, e.continuous⟩ : C(ComplexPoint (Ya a), ↥(Xa a))).comp
          e.symm.toContinuousMap = ContinuousMap.id _ :=
        ContinuousMap.ext fun x => e.apply_symm_apply x
      rw [hid] at h1
      rw [TauCeti.HomologicalOrientation.mapFundamentalClass_def] at h1
      rw [TauCeti.HomologicalOrientation.mapFundamentalClass_def] at h1
      have hmapid : TopCat.ofHom (ContinuousMap.id ↥(Xa a)) = 𝟙 (TopCat.of ↥(Xa a)) := rfl
      rw [hmapid, CategoryTheory.Functor.map_id] at h1
      exact h1.symm
    refine ⟨hT2_a, hChart_a, hCompact_a, o_a, e, ?_, ?_⟩
    · intro z p v hv hez d f hf
      exact hcoord_g z p v hv (hez.trans (he_val z)) d f hf
    · rw [← hfund_eq]
      let fTop : TopCat.of (ComplexPoint (Ya a)) ⟶ TopCat.of ↥(Xa a) :=
        TopCat.ofHom (⟨⇑e, e.continuous⟩ : C(ComplexPoint (Ya a), ↥(Xa a)))
      have hnat_coeff := (HodgeAtoms.generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).2.2.2.2.2.2.2.2.2.2.2.2.1
        (TopCat.of (ComplexPoint (Ya a))) (TopCat.of ↥(Xa a)) fTop (2 * m a)
        ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint (Ya a))) (2 * m a)).hom
          (@TauCeti.HomologicalOrientation.fundamentalClass
            (ComplexPoint (Ya a)) (Fin (2 * m a) → ℝ) inferInstance hT2Y
            inferInstance inferInstance inferInstance hRealCharts (2 * m a)
            oY (Module.finrank_fin_fun ℝ) hCompactY))
      rw [← hnat_coeff]
      simp only [coefficientFundamentalClass_value]
      congr 1
      have hnat_ulift := congrArg (fun g => g.hom
          (@TauCeti.HomologicalOrientation.fundamentalClass
            (ComplexPoint (Ya a)) (Fin (2 * m a) → ℝ) inferInstance hT2Y
            inferInstance inferInstance inferInstance hRealCharts (2 * m a)
            oY (Module.finrank_fin_fun ℝ) hCompactY))
        (TauCeti.homologyMap_comp_uliftIntHomologyIso_hom fTop (2 * m a))
      exact hnat_ulift.symm.trans (congrArg _ hcomap_fund)
  choose hT2 hChart hCompact o e hcoord horient using componentData
  refine ⟨hT2, hChart, hCompact, o, e, ?_⟩
  intro componentCap pureCap
  have capBijectiveAux : ∀ (N : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (Fin N → ℝ) M] [CompactSpace M]
      (oM : TauCeti.HomologicalOrientation M (Fin N → ℝ) N)
      (p q : ℕ) (hpq : p + q = N),
      Function.Bijective (@rationalCapWithFundamentalClass N M _ _ _ _ oM p q hpq) := by
    intro N M _ _ _ _ oM p q hpq
    subst hpq
    let T_M := TopCat.of M
    have hcap := HodgeAtoms.standardCap_coefficientFundamentalClass_bijective ℚ p q M oM
    exact hcap.comp
      (HodgeAtoms.cochainModelComparison ℚ T_M p).symm.toLinearEquiv.bijective
  have capBijective (a : Fin r) (p q : ℕ) (hpq : p + q = 2 * m a) :
      Function.Bijective (@rationalCapWithFundamentalClass (2 * m a) ↥(Xa a)
        inferInstance (hT2 a) (hChart a) (hCompact a) (o a) p q hpq) :=
    @capBijectiveAux (2 * m a) ↥(Xa a) inferInstance (hT2 a) (hChart a) (hCompact a) (o a) p q hpq
  have hSubOfZero {M : ModuleCat.{0} ℚ} (hZ : Limits.IsZero M) : Subsingleton ↥M :=
    ⟨fun x y => by
      have h0 : (𝟙 M : M ⟶ M) = 0 := hZ.eq_of_src _ _
      have hx : x = 0 := by simpa using congrArg (fun f => f.hom x) h0
      have hy : y = 0 := by simpa using congrArg (fun f => f.hom y) h0
      exact hx.trans hy.symm⟩
  have hH_sub (a : Fin r) (q : ℕ) (hq : 2 * m a < q) : Subsingleton ↥(H q (S a)) := by
    have : AlgebraicGeometry.IsIntegral (Ya a).left := (hmSpec a).2.2.1
    have : AlgebraicGeometry.IsReduced (Ya a).left := inferInstance
    have : IsProjective (Ya a).hom := (hmSpec a).2.2.2
    have hZ := HodgeAtoms.projectiveHomologyBound (Ya a) (m a) (hmSpec a).1 q hq
    let Fq := AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) q
    let iso1 : ((Fq.obj (ModuleCat.of ℚ (ULift ℚ))).obj (TopCat.of (ComplexPoint (Ya a)))) ≅
        ((Fq.obj (ModuleCat.of ℚ (ULift ℚ))).obj (S a)) :=
      (Fq.obj (ModuleCat.of ℚ (ULift ℚ))).mapIso (TopCat.isoOfHomeo (e a))
    let iso2 : ((Fq.obj (ModuleCat.of ℚ (ULift ℚ))).obj (S a)) ≅
        ((Fq.obj (ModuleCat.of ℚ ℚ)).obj (S a)) :=
      (Fq.mapIso (ULift.moduleEquiv (R := ℚ) (M := ℚ)).toModuleIso).app (S a)
    exact hSubOfZero (hZ.of_iso (iso1.trans iso2).symm)
  have hB_sub (a : Fin r) (q : ℕ) (hq : 2 * m a < q) : Subsingleton ↥(B q (S a)) := by
    have hH := hH_sub a q hq
    let eDual := (S a).singularCohomologyDualEquiv (k := ℚ) q
    have hDual : Subsingleton (Module.Dual ℚ ↥(H q (S a))) :=
      ⟨fun f g => LinearMap.ext fun x => by rw [hH.elim x 0, map_zero, map_zero]⟩
    exact eDual.injective.subsingleton
  have hCohNeg_sub (U : TopCat.{0}) (z : ℤ) (hz : z < 0) :
      Subsingleton ↥(rationalCohomology U z) := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = Int.negSucc k := Int.eq_negSucc_of_lt_zero hz
    change Subsingleton ↥(⊥ : Submodule ℚ ℚ)
    infer_instance
  have hHomNeg_sub (U : TopCat.{0}) (z : ℤ) (hz : z < 0) :
      Subsingleton ↥(rationalHomology U z) := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = Int.negSucc k := Int.eq_negSucc_of_lt_zero hz
    change Subsingleton ↥(⊥ : Submodule ℚ ℚ)
    infer_instance
  refine ⟨hcoord, horient, ?_, ?_⟩
  · intro k
    have hbij : Function.Bijective
        (DirectSum.toModule ℚ (Fin r) _ (componentCap k)) := by
      cases k with
      | ofNat t =>
        have hh : (2 * (Int.ofNat t) : ℤ) = Int.ofNat (2 * t) := by
          simp only [Int.ofNat_eq_natCast]; omega
        let eH := (eqToIso (congrArg (rationalHomology T) hh)).symm.toLinearEquiv
        let φ (a : Fin r) :
            ↥(rationalCohomology (S a) (2 * (m a : ℤ) - 2 * Int.ofNat t)) ≃ₗ[ℚ] ↥(H (2 * t) (S a)) :=
          if h : t ≤ m a then
            have hc : (2 * (m a : ℤ) - 2 * (Int.ofNat t) : ℤ) = Int.ofNat (2 * m a - 2 * t) := by
              simp only [Int.ofNat_eq_natCast]; omega
            (eqToIso (congrArg (rationalCohomology (S a)) hc)).toLinearEquiv.trans
              (LinearEquiv.ofBijective _ (capBijective a (2 * m a - 2 * t) (2 * t)
                (Nat.sub_add_cancel (Nat.mul_le_mul_left 2 h))))
          else
            have h1 := hCohNeg_sub (S a) _ (by simp only [Int.ofNat_eq_natCast]; omega)
            have h2 := hH_sub a (2 * t) (by omega)
            LinearEquiv.ofBijective (0 : _ →ₗ[ℚ] _)
              ⟨fun _ _ _ => h1.elim _ _, fun y => ⟨0, h2.elim _ _⟩⟩
        have hcomp_eq :
            DirectSum.toModule ℚ (Fin r) _ (componentCap (Int.ofNat t)) =
              eH.toLinearMap.comp
                ((DirectSum.toModule ℚ (Fin r) (H (2 * t) T)
                  (fun a => AlgebraicTopology.Singular.homologyMap ℚ (2 * t) (inc a))).comp
                  (DirectSum.congrLinearEquiv φ).toLinearMap) := by
          apply DirectSum.linearMap_ext
          intro a
          apply LinearMap.ext
          intro x
          rw [LinearMap.comp_apply, DirectSum.toModule_lof]
          change componentCap (Int.ofNat t) a x =
            eH ((DirectSum.toModule ℚ (Fin r) (H (2 * t) T)
              (fun b => AlgebraicTopology.Singular.homologyMap ℚ (2 * t) (inc b)))
              ((DirectSum.congrLinearEquiv φ)
                (DirectSum.lof ℚ (Fin r)
                  (fun i => ↥(rationalCohomology (S i) (2 * (m i : ℤ) - 2 * Int.ofNat t))) a x)))
          rw [show (DirectSum.congrLinearEquiv φ)
                (DirectSum.lof ℚ (Fin r)
                  (fun i => ↥(rationalCohomology (S i) (2 * (m i : ℤ) - 2 * Int.ofNat t))) a x) =
                DirectSum.lof ℚ (Fin r) (fun i => ↥(H (2 * t) (S i))) a (φ a x) from
              DFinsupp.mapRange_single (hf := fun _ => map_zero _),
            DirectSum.toModule_lof]
          by_cases h : t ≤ m a
          · dsimp only [componentCap, φ, eH]
            rw [dite_eq_left h, dite_eq_left h]
            rfl
          · have h2 := hH_sub a (2 * t) (by omega)
            dsimp only [componentCap]
            rw [dite_eq_right h]
            simp only [LinearMap.zero_apply]
            change 0 = eH (AlgebraicTopology.Singular.homologyMap ℚ (2 * t) (inc a) (φ a x))
            rw [h2.elim (φ a x) 0, map_zero, map_zero]
        rw [hcomp_eq]
        exact eH.bijective.comp ((homSplit (2 * t)).comp (DirectSum.congrLinearEquiv φ).bijective)
      | negSucc t =>
        have hHomSub : Subsingleton ↥(rationalHomology T (2 * Int.negSucc t)) :=
          hHomNeg_sub T _ (Int.mul_neg_of_pos_of_neg (by decide : (0 : ℤ) < 2) (Int.negSucc_lt_zero t))
        have hCohSub (a : Fin r) :
            Subsingleton ↥(rationalCohomology (S a) (2 * (m a : ℤ) - 2 * Int.negSucc t)) := by
          have hc : (2 * (m a : ℤ) - 2 * Int.negSucc t : ℤ) =
              Int.ofNat (2 * m a + 2 * (t + 1)) := by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          have : Subsingleton ↥(B (2 * m a + 2 * (t + 1)) (S a)) :=
            hB_sub a _ (by omega)
          exact (eqToIso (congrArg (rationalCohomology (S a)) hc)).toLinearEquiv.injective.subsingleton
        have hDomSub : Subsingleton (DirectSum (Fin r) fun a =>
            ↥(rationalCohomology (S a) (2 * (m a : ℤ) - 2 * Int.negSucc t))) :=
          (DirectSum.linearEquivFunOnFintype ℚ (Fin r) _).injective.subsingleton
        exact ⟨fun _ _ _ => hDomSub.elim _ _, fun y => ⟨0, hHomSub.elim _ _⟩⟩
    exact ⟨hbij, LinearEquiv.ofBijective _ hbij, rfl⟩
  · intro mm hm
    have hnat (t : ℕ) (ht : t ≤ mm) : Function.Bijective
        (rationalPureCap n r m XC Xa hsub hT2 hChart hCompact o mm hm t ht) := by
      let p := 2 * mm - 2 * t
      let q := 2 * t
      have hpq (a : Fin r) : p + q = 2 * m a := by
        dsimp [p, q]
        rw [hm a]
        exact Nat.sub_add_cancel (Nat.mul_le_mul_left 2 ht)
      let caps (a : Fin r) : B p (S a) ≃ₗ[ℚ] H q (S a) :=
        LinearEquiv.ofBijective _ (capBijective a p q (hpq a))
      let push (a : Fin r) := AlgebraicTopology.Singular.homologyMap ℚ q (inc a)
      let sum := DirectSum.toModule ℚ (Fin r) (H q T) push
      let E := DirectSum.linearEquivFunOnFintype ℚ (Fin r) (fun a => H q (S a))
      let L : (∀ a, H q (S a)) →ₗ[ℚ] H q T :=
        ∑ a, (push a).comp (LinearMap.proj a)
      have hL : L.comp E.toLinearMap = sum := by
        apply DirectSum.linearMap_ext
        intro a
        apply LinearMap.ext
        intro x
        simp only [L, E, sum, LinearMap.comp_apply, LinearEquiv.coe_coe,
          DirectSum.linearEquivFunOnFintype_lof, LinearMap.sum_apply,
          LinearMap.proj_apply]
        rw [Finset.sum_eq_single a]
        · rw [Pi.single_eq_same]
          exact (DirectSum.toModule_lof ℚ (φ := push) a x).symm
        · intro b _ hba
          rw [Pi.single_eq_of_ne hba, map_zero]
        · simp
      have hbL : Function.Bijective L :=
        (Function.Bijective.of_comp_iff L E.bijective).mp
          (show Function.Bijective (L.comp E.toLinearMap) from hL.symm ▸ homSplit q)
      have heq : (⇑(rationalPureCap n r m XC Xa hsub hT2 hChart hCompact o mm hm t ht)) =
          (L ∘ (LinearEquiv.piCongrRight caps) ∘ (res p)) := by
        funext x
        simp only [rationalPureCap, L, Function.comp_apply, LinearMap.sum_apply,
          LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.piCongrRight_apply, res,
          LinearMap.pi_apply]
        rfl
      rw [heq]
      exact hbL.comp ((LinearEquiv.piCongrRight caps).bijective.comp (resSplit p))
    refine ⟨?_, fun t ht => ⟨hnat t ht, (LinearEquiv.ofBijective _ (hnat t ht)).symm,
      congrArg LinearEquiv.toLinearMap (LinearEquiv.symm_symm _)⟩⟩
    intro k
    have hbij : Function.Bijective (pureCap mm hm k) := by
      cases k with
      | ofNat t =>
        by_cases ht : t ≤ mm
        · dsimp only [pureCap]
          rw [dite_eq_left ht]
          have hh : (2 * (Int.ofNat t) : ℤ) = Int.ofNat (2 * t) := by
            simp only [Int.ofNat_eq_natCast]
            omega
          have hc : (2 * (mm : ℤ) - 2 * (Int.ofNat t) : ℤ) =
              Int.ofNat (2 * mm - 2 * t) := by
            simp only [Int.ofNat_eq_natCast]
            omega
          exact ((eqToIso (congrArg (rationalHomology T) hh)).symm.toLinearEquiv.bijective).comp
            ((hnat t ht).comp (eqToIso (congrArg (rationalCohomology T) hc)).toLinearEquiv.bijective)
        · have hDomSub : Subsingleton ↥(rationalCohomology T (2 * (mm : ℤ) - 2 * Int.ofNat t)) :=
            hCohNeg_sub T _ (by simp only [Int.ofNat_eq_natCast]; omega)
          have hh : (2 * (Int.ofNat t) : ℤ) = Int.ofNat (2 * t) := by
            simp only [Int.ofNat_eq_natCast]; omega
          have (a : Fin r) : Subsingleton ↥(H (2 * t) (S a)) :=
            hH_sub a (2 * t) (by rw [hm a]; omega)
          have : Subsingleton (DirectSum (Fin r) fun a => ↥(H (2 * t) (S a))) :=
            (DirectSum.linearEquivFunOnFintype ℚ (Fin r) _).injective.subsingleton
          have : Subsingleton ↥(H (2 * t) T) :=
            (LinearEquiv.ofBijective _ (homSplit (2 * t))).symm.injective.subsingleton
          have hCodSub : Subsingleton ↥(rationalHomology T (2 * Int.ofNat t)) :=
            (eqToIso (congrArg (rationalHomology T) hh)).toLinearEquiv.injective.subsingleton
          exact ⟨fun _ _ _ => hDomSub.elim _ _, fun y => ⟨0, hCodSub.elim _ _⟩⟩
      | negSucc t =>
        have hCodSub : Subsingleton ↥(rationalHomology T (2 * Int.negSucc t)) :=
          hHomNeg_sub T _ (Int.mul_neg_of_pos_of_neg (by decide : (0 : ℤ) < 2) (Int.negSucc_lt_zero t))
        have hc : (2 * (mm : ℤ) - 2 * Int.negSucc t : ℤ) =
            Int.ofNat (2 * mm + 2 * (t + 1)) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        have (a : Fin r) : Subsingleton ↥(B (2 * mm + 2 * (t + 1)) (S a)) :=
          hB_sub a _ (by rw [hm a]; omega)
        have : Subsingleton ↥(B (2 * mm + 2 * (t + 1)) T) :=
          (resSplit (2 * mm + 2 * (t + 1))).1.subsingleton
        have hDomSub : Subsingleton ↥(rationalCohomology T (2 * (mm : ℤ) - 2 * Int.negSucc t)) :=
          (eqToIso (congrArg (rationalCohomology T) hc)).toLinearEquiv.injective.subsingleton
        exact ⟨fun _ _ _ => hDomSub.elim _ _, fun y => ⟨0, hCodSub.elim _ _⟩⟩
    exact ⟨hbij, (LinearEquiv.ofBijective _ hbij).symm,
      congrArg LinearEquiv.toLinearMap (LinearEquiv.symm_symm _)⟩

end HodgeAtoms.Nodes
