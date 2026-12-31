module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.compatible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.section_divisor_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.point_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow
open scoped Classical

namespace HodgeAtoms

/-- On a variety of dimension `k + 1`, a point of codimension one has dimension `k`. -/
private theorem codimensionOnePoint_mem_pointsOfDimension (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))] (k : ℕ)
    (hdim : topologicalKrullDim X.left = ((k + 1 : ℕ) : WithBot ℕ∞))
    (E : CodimensionOnePoint X.left) : (E : X.left) ∈ pointsOfDimension X.left (k : ℤ) := by
  have hco : Order.coheight (E : X.left) = 1 := E.2
  have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ (E : X.left)
  rw [hco, hdim] at hsum
  have h1 : (1 : ℕ∞) + Order.height (E : X.left) = ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast hsum
  have hht : Order.height (E : X.left) = (k : ℕ∞) := by
    cases hhy : Order.height (E : X.left) with
    | top => rw [hhy, add_top] at h1; exact (ENat.top_ne_natCast _ h1).elim
    | coe r =>
      rw [hhy] at h1
      have hr : 1 + r = k + 1 := by exact_mod_cast h1
      have : r = k := by omega
      simp [this]
  exact mem_pointsOfDimension.mpr ⟨k, hht, rfl⟩

/-- A finite list of the prime divisors in the support of a Weil divisor. -/
private theorem exists_support_enumeration {X : Scheme.{0}} (D : WeilDivisor (CodimensionOnePoint X)) :
    ∃ (m : ℕ) (E : Fin m → CodimensionOnePoint X), Function.Injective E ∧
      ∀ E₀, WeilDivisor.coeff D E₀ ≠ 0 ↔ ∃ j, E j = E₀ := by
  let e : Fin D.support.card ≃ D.support := (Finset.equivFin D.support).symm
  refine ⟨D.support.card, fun j => (e j).1, fun a b h => e.injective (Subtype.ext h),
    fun E₀ => ⟨fun h => ⟨e.symm ⟨E₀, Finsupp.mem_support_iff.mpr h⟩, by simp⟩, ?_⟩⟩
  rintro ⟨j, rfl⟩
  exact Finsupp.mem_support_iff.mp (e j).2

variable (k : ℕ) (X : Over (Spec (CommRingCat.of ℂ)))
  [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left] [IsProjective X.hom]
  [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
  [SmoothOfRelativeDimension (k + 1) X.hom] [ConnectedSpace X.left]

/-- The topological first Chern class capped with the fundamental class is the sum of the classes
of the prime divisors of a section. -/
private theorem sum_divisor_classes (L : InvertibleSheaf X.left) (s : Γ(L.obj, ⊤)) (hs : s ≠ 0)
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (m : ℕ) (E : Fin m → CodimensionOnePoint X.left) (hinj : Function.Injective E)
    (hE : ∀ E₀ : CodimensionOnePoint X.left,
      WeilDivisor.coeff (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1)
        L.obj s hs) E₀ ≠ 0 ↔ ∃ j, E j = E₀)
    (hdim : ∀ j, (E j : X.left) ∈ pointsOfDimension X.left (k : ℤ)) :
    ∑ j, WeilDivisor.coeff (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1)
          L.obj s hs) (E j) •
        integralCycleClass X k
          (cycleClass ⟨Function.locallyFinsuppWithin.single (E j : X.left) (1 : ℤ),
            HodgeAtoms.Chow.single_mem_cyclesOfDimension (hdim j)⟩) =
      rationalCapTwo _ k (algebraicLineBundleFirstChernClass X (k + 1) L)
        (rationalFundamentalClass (k + 1) X) := by
  choose V Z i r hVi hZi hicl hrange hVdim hrp hbir hZp hZs hZc _ hpt hres using
    fun j => exists_resolution_over_point X k (E j) (hdim j)
  have hcand := (section_divisor_chern_cap k X L s hs).2 m E hE hinj V i hVi hicl hrange hVdim
    Z r hrp hbir hZi hZs hZp hZc
  refine Eq.trans ?_ (Eq.trans hcand ?_)
  · refine Eq.trans ?_ (resolvedCycleCandidate_eq_sum_single X k m V i hVi hicl hVdim Z r hrp hbir
      hZi hZs hZp _).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hZi j
    have := hZp j
    have := hZs j
    have : IsLocallyNoetherian (Z j).left := LocallyOfFiniteType.isLocallyNoetherian (Z j).hom
    have : LocallyOfFiniteType ((Z j).left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType (Z j).hom)
    rw [resolvedCycleCandidate_single X k (V j) (i j) (hVi j) (hicl j) (hVdim j) (Z j) (r j)
      (hrp j) (hbir j), integralCycleClass_point (r j ≫ i j) k (hdim j) (hpt j) (hres j)]
    exact (Int.cast_smul_eq_zsmul ℚ _ _).symm
  · rw [rationalCapTwo_apply, rationalFundamentalClass_eq_analytic_orientation,
      algebraicLineBundleFirstChernClass_eq_integralFirstChernClass]

/-- **The smooth case with a section**: for a line bundle with a nonzero section, the cycle class
turns the divisor operator on the fundamental cycle into the cap product with the first Chern
class. -/
theorem chernCapCompatible_genericPoint_of_section
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (L : InvertibleSheaf X.left) (s : Γ(L.obj, ⊤)) (hs : s ≠ 0)
    (hξ : genericPoint X.left ∈ pointsOfDimension X.left ((k + 1 : ℕ) : ℤ)) :
    ChernCapCompatible X (k + 1) L k
      (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X.left) (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩) := by
  have := L.property
  have hOrder : Order.krullDim X.left = ((k + 1 : ℕ) : WithBot ℕ∞) :=
    SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := X.hom) (d := k + 1)
  have hDim : topologicalKrullDim X.left = ((k + 1 : ℕ) : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact hOrder
  obtain ⟨m, E, hinj, hE⟩ := exists_support_enumeration
    (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) L.obj s hs)
  have hdim := fun j => codimensionOnePoint_mem_pointsOfDimension X k hDim (E j)
  have hdiv := cyclesChernCap_eq_sum_sectionDivisor k X L s hs hξ m E hinj
    (fun E₀ h => (hE E₀).mp h) hdim
  have hcap : chernCapNat X L k
      (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X.left) (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩) = _ :=
    (chernCapNat_apply X L k _).trans
      ((HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass ℂ L.obj (n := (k : ℤ)) _).trans hdiv)
  rw [chernCapCompatible_iff, hcap, map_sum, integralCycleClass_genericPoint X (k + 1) hξ,
    ← sum_divisor_classes k X L s hs m E hinj hE hdim]
  exact Finset.sum_congr rfl fun j _ => map_zsmul _ _ _

end HodgeAtoms
