module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison.kronecker_comparison.rational_chain_model.degreewise_finsupp
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison.kronecker_comparison.rational_chain_model.simplex_faces

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped Simplicial

noncomputable section

namespace HodgeAtoms.Nodes

set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison.kronecker_comparison.rational_chain_model.boundary_transport"]
theorem degreewiseFinsupp_boundary (T : Type) [TopologicalSpace T] (n : ℕ) :
    (∀ (σ : C(Convexity.StdSimplex ℝ (Fin (n + 2)), T)) (q : ℚ),
      degreewiseFinsupp (TopCat.of T) n
          ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℚ)).obj
            (ModuleCat.of ℚ (ULift ℚ))).obj (TopCat.of T)).d (n + 1) n
            ((degreewiseFinsupp (TopCat.of T) (n + 1)).symm (Finsupp.single σ q))) =
        ∑ i : Fin (n + 2), Finsupp.single
          (σ.comp ⟨Convexity.StdSimplex.map i.succAbove, Convexity.StdSimplex.continuous_map ℝ i.succAbove⟩) ((-1 : ℚ) ^ (i : ℕ) * q)) ∧
    (∀ f : C(Convexity.StdSimplex ℝ (Fin (n + 2)), T) →₀ ℚ,
      degreewiseFinsupp (TopCat.of T) n
          ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℚ)).obj
            (ModuleCat.of ℚ (ULift ℚ))).obj (TopCat.of T)).d (n + 1) n
            ((degreewiseFinsupp (TopCat.of T) (n + 1)).symm f)) =
        f.sum (fun σ q => ∑ i : Fin (n + 2), Finsupp.single
          (σ.comp ⟨Convexity.StdSimplex.map i.succAbove, Convexity.StdSimplex.continuous_map ℝ i.succAbove⟩) ((-1 : ℚ) ^ (i : ℕ) * q))) := by
  let X := TopCat.toSSet.obj (TopCat.of T)
  -- `degreewiseFinsupp` sends the generator of the summand of `x` valued `ULift.up q`
  -- to `Finsupp.single (e x) q`.
  have degreewiseFinsupp_ιChainComplex (m : ℕ) (x : X.obj (Opposite.op ⦋m⦌)) (q : ℚ) :
      degreewiseFinsupp (TopCat.of T) m
          ((X.ιChainComplex (R := ModuleCat.of ℚ (ULift ℚ)) (n := m) x).hom (ULift.up q)) =
        Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of T) (Opposite.op ⦋m⦌) x) q := by
    simp only [degreewiseFinsupp]
    erw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      SSet.chainsLinearEquivFinsupp_ιChainComplex]
    simp
  have degreewiseFinsupp_symm_single (m : ℕ) (σ : C(Convexity.StdSimplex ℝ (Fin (m + 1)), T)) (q : ℚ) :
      (degreewiseFinsupp (TopCat.of T) m).symm (Finsupp.single σ q) =
        (X.ιChainComplex (R := ModuleCat.of ℚ (ULift ℚ)) (n := m)
          ((TopCat.toSSetObjEquiv (TopCat.of T) (Opposite.op ⦋m⦌)).symm σ)).hom
          (ULift.up q) := by
    rw [LinearEquiv.symm_apply_eq, degreewiseFinsupp_ιChainComplex, Equiv.apply_symm_apply]
  have hsingle : ∀ (σ : C(Convexity.StdSimplex ℝ (Fin (n + 2)), T)) (q : ℚ),
      degreewiseFinsupp (TopCat.of T) n
          ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℚ)).obj
            (ModuleCat.of ℚ (ULift ℚ))).obj (TopCat.of T)).d (n + 1) n
            ((degreewiseFinsupp (TopCat.of T) (n + 1)).symm (Finsupp.single σ q))) =
        ∑ i : Fin (n + 2), Finsupp.single
          (σ.comp ⟨Convexity.StdSimplex.map i.succAbove, Convexity.StdSimplex.continuous_map ℝ i.succAbove⟩) ((-1 : ℚ) ^ (i : ℕ) * q) := by
    intro σ q
    rw [degreewiseFinsupp_symm_single]
    have hd := congrArg (fun f => (ModuleCat.Hom.hom f) (ULift.up q))
      (X.ιChainComplex_d (R := ModuleCat.of ℚ (ULift ℚ)) (n := n)
        ((TopCat.toSSetObjEquiv (TopCat.of T) (Opposite.op ⦋n + 1⦌)).symm σ))
    change (((X.chainComplex (ModuleCat.of ℚ (ULift ℚ))).d (n + 1) n).hom
        ((X.ιChainComplex (R := ModuleCat.of ℚ (ULift ℚ)) (n := n + 1)
          ((TopCat.toSSetObjEquiv (TopCat.of T) (Opposite.op ⦋n + 1⦌)).symm σ)).hom
          (ULift.up q))) = _ at hd
    change degreewiseFinsupp (TopCat.of T) n
        (((X.chainComplex (ModuleCat.of ℚ (ULift ℚ))).d (n + 1) n).hom
          ((X.ιChainComplex (R := ModuleCat.of ℚ (ULift ℚ)) (n := n + 1)
            ((TopCat.toSSetObjEquiv (TopCat.of T) (Opposite.op ⦋n + 1⦌)).symm σ)).hom
            (ULift.up q))) = _
    rw [hd]
    erw [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    erw [ModuleCat.hom_zsmul, LinearMap.smul_apply, map_zsmul, degreewiseFinsupp_ιChainComplex]
    obtain ⟨d, hσ, -, -, rfl⟩ := HodgeAtoms.simplexFaceModel T n i
    rw [hσ σ, Finsupp.smul_single, zsmul_eq_mul]
    push_cast
    rfl
  refine ⟨hsingle, fun f => ?_⟩
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
      rw [map_add, map_add, map_add, hf, hg, Finsupp.sum_add_index']
      · intro σ; simp
      · intro σ a b; simp [mul_add, Finset.sum_add_distrib]
  | single σ q =>
      rw [hsingle, Finsupp.sum_single_index]
      simp

end HodgeAtoms.Nodes
