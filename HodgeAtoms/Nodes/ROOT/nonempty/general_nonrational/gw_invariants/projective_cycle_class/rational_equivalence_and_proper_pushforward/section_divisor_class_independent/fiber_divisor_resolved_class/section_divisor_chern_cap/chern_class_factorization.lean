module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.line_bundle_section_divisor
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class

import HodgeAtoms.Nodes.def.line_bundle_section_divisor.api
import HodgeAtoms.Nodes.def.line_bundle_section_divisor.canonical_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.regular_is_normal.regular_local_ring_normal_domain.regular_local_ring_is_ufd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import Mathlib.Data.Finsupp.Interval

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular MonoidalCategory
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass SchemeWeilDivisor WeilDivisor)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Chern-class step of `section_divisor_chern_cap`: for a nonzero section `s` of an invertible
sheaf `L` on a smooth connected projective complex variety `X` of dimension `k+1`, and any
injective enumeration `E` of exactly the support of its divisor, there are invertible sheaves
`M j` with nonzero sections `t j` whose divisor is the prime divisor `E j` with order `1`, such
that the rational first Chern class of `L^an` is the sum of those of the `(M j)^an` weighted by
the orders `ord_{E j}(s)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.chern_class_factorization"]
theorem section_divisor_chern_cap_chern_class_factorization
    (k : ℕ) (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension (k + 1) X.hom]
    [IsProjective X.hom] [ConnectedSpace X.left]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    let D := OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) L.obj s hs
    ∀ (m : ℕ) (E : Fin m → TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left),
      (∀ E₀ : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left,
        TauCeti.AlgebraicGeometry.WeilDivisor.coeff D E₀ ≠ 0 ↔ ∃ j, E j = E₀) →
      Function.Injective E →
      ∃ (M : Fin m → TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
        (t : ∀ j, Γ((M j).obj, ⊤)) (ht : ∀ j, t j ≠ 0),
        (∀ j, TauCeti.AlgebraicGeometry.WeilDivisor.coeff
          (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) (M j).obj (t j) (ht j))
            (E j) = 1) ∧
        (∀ j, ∀ E' : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left, E' ≠ E j →
          TauCeti.AlgebraicGeometry.WeilDivisor.coeff
            (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) (M j).obj (t j)
              (ht j)) E' = 0) ∧
        (let T := TopCat.of (ComplexPoint X)
         let orientation := analytic_manifold_orientation_fundamental_class (k + 1) X
         letI : T2Space (ComplexPoint X) := orientation.1.2.2.1
         letI : SecondCountableTopology (ComplexPoint X) := orientation.1.2.2.2.1
         letI : IsManifold 𝓘(ℂ, Fin (k + 1) → ℂ) ω (ComplexPoint X) :=
           orientation.1.2.2.2.2
         let c₁Q := fun N : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left =>
           letI : (generalAnalyticLineBundle X N).IsContMDiff 𝓘(ℂ, Fin (k + 1) → ℂ) ω :=
             (algebraicLineBundleCore_isHolomorphic X N).1 (k + 1)
           (integralCoefficientMap T 2).hom
             ((cochainModelComparison ℤ T 2).hom
               (integralFirstChernClass (k + 1) (ComplexPoint X)
                 (generalAnalyticLineBundle X N).Fiber))
         c₁Q L = ∑ j : Fin m,
           ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D (E j) : ℤ) : ℚ) • c₁Q (M j)) := by
  classical
  intro D m E hE hInjective
  let : AlgebraicGeometry.IsNoetherian X.left := isNoetherian_of_isProjective X
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := k + 1) (f := X.hom)
  let : ∀ x : X.left, UniqueFactorizationMonoid (X.left.presheaf.stalk x) := fun x =>
    let : IsRegularLocalRing (X.left.presheaf.stalk x) :=
      TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth X.hom x
    (regularLocalRing_isUFD (X.left.presheaf.stalk x)).2
  let C (j : Fin m) :=
    TauCeti.AlgebraicGeometry.SchemeWeilDivisor.equivCartierDivisorOfUniqueFactorizationMonoid
      (WeilDivisor.ofPoint (E j))
  have hC (j : Fin m) : (C j).toWeilDivisor = WeilDivisor.ofPoint (E j) :=
    TauCeti.AlgebraicGeometry.SchemeWeilDivisor.toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid _
  have heff (j : Fin m) : (C j).IsEffective :=
    (TauCeti.AlgebraicGeometry.SchemeWeilDivisor.isEffective_equivCartierDivisorOfUniqueFactorizationMonoid_iff
      _).mpr (WeilDivisor.ofPoint_nonneg _)
  let M (j : Fin m) : InvertibleSheaf X.left := ⟨(C j).sheaf, (C j).isInvertible_sheaf⟩
  let t (j : Fin m) : Γ((M j).obj, ⊤) := (heff j).canonicalSection
  have ht (j : Fin m) : t j ≠ 0 := by
    intro h
    change (heff j).canonicalSection = 0 at h
    have h1 := (heff j).rationalFunctionsEquiv_sheafι_app_map_canonicalSection (⊤ : X.left.Opens)
    rw [h, map_zero, map_zero, map_zero] at h1
    exact zero_ne_one h1
  have hCanonical (j : Fin m) :
      OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) (M j).obj (t j) (ht j) =
        (C j).toWeilDivisor :=
    OfflineLineSectionDivisor.lineBundleSectionDivisor_canonicalSection
      (k := k) (X := X) (C j) (heff j) (ht j)
  refine ⟨M, t, ht, ?_, ?_, ?_⟩
  · intro j
    rw [hCanonical, hC, WeilDivisor.coeff_ofPoint_self]
  · intro j y hy
    rw [hCanonical, hC, WeilDivisor.coeff_ofPoint_of_ne hy]
  have hsum : D = ∑ j : Fin m, WeilDivisor.coeff D (E j) • WeilDivisor.ofPoint (E j) := by
    apply WeilDivisor.ext
    intro y
    let coeff : SchemeWeilDivisor X.left →+ ℤ :=
      { toFun := fun F => WeilDivisor.coeff F y
        map_zero' := WeilDivisor.coeff_zero y
        map_add' := fun A B => WeilDivisor.coeff_add A B y }
    change coeff D = coeff (∑ j : Fin m, WeilDivisor.coeff D (E j) • WeilDivisor.ofPoint (E j))
    rw [map_sum]
    change WeilDivisor.coeff D y =
      ∑ j : Fin m, WeilDivisor.coeff (WeilDivisor.coeff D (E j) • WeilDivisor.ofPoint (E j)) y
    simp only [WeilDivisor.coeff_zsmul]
    by_cases hy : ∃ j, E j = y
    · obtain ⟨i, rfl⟩ := hy
      rw [Finset.sum_eq_single i, WeilDivisor.coeff_ofPoint_self, mul_one]
      · intro j _ hji
        rw [WeilDivisor.coeff_ofPoint_of_ne (fun h => hji (hInjective h.symm)), mul_zero]
      · simp
    · rw [show WeilDivisor.coeff D y = 0 from not_ne_iff.mp (fun h => hy ((hE y).mp h))]
      exact (Finset.sum_eq_zero fun j _ => by
        rw [WeilDivisor.coeff_ofPoint_of_ne (fun h => hy ⟨j, h.symm⟩), mul_zero]).symm
  let W := weilToLineBundleClassHom X.left
  have hL : W D = Additive.ofMul (LineBundleClass.mk L) :=
    OfflineLineSectionDivisor.lineBundleSectionDivisor_picard_class L s hs
  have hM (j : Fin m) : W (WeilDivisor.ofPoint (E j)) = Additive.ofMul (LineBundleClass.mk (M j)) := by
    rw [← hC j, ← hCanonical j]
    exact OfflineLineSectionDivisor.lineBundleSectionDivisor_picard_class (M j) (t j) (ht j)
  let T := TopCat.of (ComplexPoint X)
  let orientation := analytic_manifold_orientation_fundamental_class (k + 1) X
  let : T2Space (ComplexPoint X) := orientation.1.2.2.1
  let : SecondCountableTopology (ComplexPoint X) := orientation.1.2.2.2.1
  let : IsManifold 𝓘(ℂ, Fin (k + 1) → ℂ) ω (ComplexPoint X) := orientation.1.2.2.2.2
  let q (N : InvertibleSheaf X.left) :=
    (integralCoefficientMap T 2).hom
      ((cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass X (k + 1) N))
  let qClass := LineBundleClass.lift q fun A B ⟨e⟩ => by
    have heq := algebraicLineBundleFirstChernClass_eq_of_iso X (k + 1)
      (ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.left) e)
    dsimp only [q]
    rw [heq]
  let qAdd : Additive (LineBundleClass X.left) →+ _ :=
    AddMonoidHom.mk' (fun a => qClass a.toMul) (by
      intro a b
      obtain ⟨A, hA⟩ := LineBundleClass.mk_surjective a.toMul
      obtain ⟨B, hB⟩ := LineBundleClass.mk_surjective b.toMul
      change qClass (a.toMul * b.toMul) = qClass a.toMul + qClass b.toMul
      rw [← hA, ← hB, ← LineBundleClass.mk_tensorProduct]
      simp only [qClass, LineBundleClass.lift_mk, q, algebraicLineBundleFirstChernClass_tensor, map_add])
  have hq (N : InvertibleSheaf X.left) : qAdd (Additive.ofMul (LineBundleClass.mk N)) = q N :=
    LineBundleClass.lift_mk N
  let c₁Q (N : InvertibleSheaf X.left) :=
    let : (generalAnalyticLineBundle X N).IsContMDiff 𝓘(ℂ, Fin (k + 1) → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic X N).1 (k + 1)
    (integralCoefficientMap T 2).hom
      ((cochainModelComparison ℤ T 2).hom
        (integralFirstChernClass (k + 1) (ComplexPoint X) (generalAnalyticLineBundle X N).Fiber))
  have hq_repr (N : InvertibleSheaf X.left) : q N = c₁Q N := by
    dsimp only [q, c₁Q]
    rw [algebraicLineBundleFirstChernClass_eq_integralFirstChernClass]
  change c₁Q L = ∑ j, ((WeilDivisor.coeff D (E j) : ℤ) : ℚ) • c₁Q (M j)
  simp only [← hq_repr]
  calc
    q L = qAdd (W D) := by rw [hL, hq]
    _ = ∑ j : Fin m, WeilDivisor.coeff D (E j) • q (M j) := by
      conv_lhs => rw [hsum]
      simp only [map_sum, map_zsmul, hM, hq]
    _ = _ := by simp only [Int.cast_smul_eq_zsmul]

end HodgeAtoms

end
