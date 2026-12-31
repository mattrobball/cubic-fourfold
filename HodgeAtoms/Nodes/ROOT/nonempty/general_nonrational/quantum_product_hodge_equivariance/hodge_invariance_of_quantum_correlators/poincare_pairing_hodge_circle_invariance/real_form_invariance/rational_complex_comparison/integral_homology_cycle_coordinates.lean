module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison.kronecker_evaluation_coefficient_compatibility_public.IsIntegralSingularCycle
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import TauCeti.Algebra.Homology.ModuleCat.Basic

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular Convexity

open scoped Simplicial

namespace HodgeAtoms

/-- A single integral singular cycle represents the coefficient images of an integral homology
class in every commutative coefficient ring, by casting the same integer coefficients. -/
@[blueprint "integral_homology_cycle_coordinates"]
theorem integral_homology_cycle_coordinates (T : TopCat.{0}) (n : ℕ) (ξ : Homology ℤ T n) :
    ∃ z : C(StdSimplex ℝ (Fin (n + 1)), T) →₀ ℤ, IsIntegralSingularCycle T n z ∧
      ∀ (K : Type) [CommRing K],
        let S := SingularChainComplex K T
        ∃ x : S.cycles n,
          S.homologyπ n x = (generalChainCoefficientChange.1 (Int.castRingHom K)).2.2.2.1 T n ξ ∧
          S.iCycles n x = z.sum (fun σ m =>
            ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
              ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom (m : K)) := by
  classical
  let X := TopCat.toSSet.obj T
  let Z := X.chainComplex (ModuleCat.of ℤ ℤ)
  obtain ⟨y, hy⟩ := Z.moduleCat_homologyπ_surjective n ξ
  let simplex (k : ℕ) := TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk k))
  let coordinates (k : ℕ) : (Z.X k) ≃ₗ[ℤ] (C(StdSimplex ℝ (Fin (k + 1)), T) →₀ ℤ) :=
    (X.chainsLinearEquivFinsupp ℤ k).trans (Finsupp.domLCongr (simplex k))
  have hsingle (k : ℕ) (σ : X _⦋k⦌) (m : ℤ) :
      coordinates k (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ m) =
        Finsupp.single (simplex k σ) m := by
    change (Finsupp.domLCongr (R := ℤ) (simplex k))
      (X.chainsLinearEquivFinsupp ℤ k (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ m)) = _
    rw [SSet.chainsLinearEquivFinsupp_ιChainComplex, Finsupp.domLCongr_single]
  let generator (k : ℕ) (σ : C(StdSimplex ℝ (Fin (k + 1)), T)) :
      ℤ →ₗ[ℤ] (Z.X k) :=
    (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) ((simplex k).symm σ)).hom
  let z := coordinates n (Z.iCycles n y)
  have hz : Z.iCycles n y = z.sum (fun σ m => generator n σ m) := by
    apply (coordinates n).injective
    change z = _
    rw [Finsupp.sum, map_sum (coordinates n)]
    simp only [generator, hsingle, Equiv.apply_symm_apply]
    exact (Finsupp.sum_single z).symm
  have hcycle : IsIntegralSingularCycle T n z := by
    cases n with
    | zero =>
      rw [IsIntegralSingularCycle.eq_1]
      exact True.intro
    | succ k =>
      let boundary := (coordinates k).toLinearMap.comp (Z.d (k + 1) k).hom
      have hzero : boundary (Z.iCycles (k + 1) y) = 0 := by
        simpa only [boundary, LinearMap.comp_apply, LinearEquiv.coe_coe, map_zero] using
          congrArg (coordinates k) (Z.iCycles_d_apply (k + 1) k y)
      rw [hz, Finsupp.sum, map_sum boundary] at hzero
      rw [IsIntegralSingularCycle.eq_2]
      refine (Finset.sum_congr rfl (fun σ _ => ?_)).trans hzero
      let τ := (simplex (k + 1)).symm σ
      have hd := X.ιChainComplex_d (R := ModuleCat.of ℤ ℤ) τ
      have hd_apply := congrArg (fun f => f.hom (z σ)) hd
      change _ = coordinates k
        (((X.ιChainComplex (R := ModuleCat.of ℤ ℤ) τ) ≫ Z.d (k + 1) k).hom (z σ))
      rw [hd_apply]
      simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, map_sum]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change z σ • ((-1 : ℤ) ^ i.val • Finsupp.single (simplex k (X.δ i τ)) (1 : ℤ)) =
        coordinates k ((-1 : ℤ) ^ i.val •
          X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (X.δ i τ) (z σ))
      rw [map_zsmul (coordinates k), hsingle, smul_comm, Finsupp.smul_single_one]
  refine ⟨z, hcycle, ?_⟩
  intro K _
  let S := SingularChainComplex K T
  let ρ := Int.castRingHom K
  let F := ModuleCat.restrictScalars ρ
  let maps := generalChainCoefficientChange.1 ρ
  obtain ⟨_, _, _, hsimplex, _, _, _, _, _, _, hhomology, _⟩ :=
    generalChainCoefficientChange.2.1 ρ
  let f : Z ⟶ (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj S := maps.2.1 T
  let x : S.cycles n :=
    ((S.sc n).mapCyclesIso F).hom (HomologicalComplex.cyclesMap f n y)
  refine ⟨x, ?_, ?_⟩
  · have hπ := (HomologicalComplex.homologyπ_naturality_assoc f n
        ((Functor.mapHomologicalComplexCompHomologyFunctorIso F _ n).hom.app S)).trans
      (congrArg (HomologicalComplex.cyclesMap f n ≫ ·)
        (F.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app _ n S))
    change S.homologyπ n x = maps.2.2.2.1 T n ξ
    have hm := hhomology T n
    change maps.2.2.2.1 T n = _ at hm
    rw [hm, ← hy]
    exact congrArg (fun g => g.hom y) hπ.symm
  · have hi := (congrArg (HomologicalComplex.cyclesMap f n ≫ ·)
        (F.mapCyclesIso_hom_comp_map_iCycles _ n S)).trans
      (HomologicalComplex.cyclesMap_i f n)
    have hx : S.iCycles n x = (f.f n).hom (Z.iCycles n y) :=
      congrArg (fun g => g.hom y) (Category.assoc _ _ _ |>.trans hi)
    rw [hx, hz, Finsupp.sum, Finsupp.sum, map_sum (f.f n).hom]
    exact Finset.sum_congr rfl (fun σ _ => hsimplex T n ((simplex n).symm σ) (z σ))

end HodgeAtoms
