module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeAtoms.Nodes.change.«8622b0007de7b5b1f8b68e75»
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import Mathlib.Algebra.MonoidAlgebra.Grading

import HodgeAtoms.Nodes.change.«8622b0007de7b5b1f8b68e75».api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The two finite-slice column formulas for the specialized derivative of the
actual center mirror map. In the variable `w = 𝔮^(-1/(r-1))`, the polynomial
error has strictly positive exponents after the indicated leading monomial
has been factored out. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian"]
theorem centerMapJacobian
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let fsb := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P) →
        ∀ (j : Fin (r - 1)) (α : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)),
          let derivative := centerMapTaylorDerivative X I r hr codimension g h bX bZ
            hUnitX hUnitZ N b one degree hb1 hbdeg P hP j α
          (Function.support derivative).Finite ∧
          (∀ i : Σ q, ιX q, fsb.1 α = fsb.1 (Sum.inl i) →
            (∀ k : ℤ, k < 0 → derivative k = 0) ∧
            derivative 0 = DirectSum.lof ℂ ℕ
              (fun q => Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q) i.1
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ)
                (TopCat.ofHom (Point.continuousMap (Over.homMk I.subschemeι rfl :
                  Z[X.over,I] ⟶ X.over))) i.1).hom (bX i.1 i.2))) ∧
          (∀ (q : ℕ) (l : Fin (r - 1)) (m : ιZ q),
            fsb.1 α = fsb.1 (Sum.inr ⟨q, l, m⟩) →
            (∀ k : ℤ, k < -((l.val : ℤ) + 1) → derivative k = 0) ∧
            derivative (-((l.val : ℤ) + 1)) =
              ((-1 : ℂ) ^ l.val * lambdaPhase r j.val ^ (l.val + 1)) •
                DirectSum.lof ℂ ℕ
                  (fun n => Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) n) q (bZ q m)) := by
  intro F A H J bulk fsb
    b one degree hb1 hbdeg P hP j α derivative
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := centerMapTaylorDerivative_eq_zero_of_lt_neg_bound X I r hr
      codimension g h bX bZ hUnitX hUnitZ N b one degree hb1 hbdeg P hP j α
    let V := (masterCenterNormalData X I r hr codimension).1
    refine (Set.finite_Icc (-(B : ℤ)) (TopologicalSpace.dim V.over.left : ℤ)).subset ?_
    intro k hk
    change derivative k ≠ 0 at hk
    refine ⟨le_of_not_gt fun hlt => hk (hB k hlt), le_of_not_gt fun hgt => hk ?_⟩
    dsimp only [derivative]
    rw [centerMapTaylorDerivative_def]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro m _
    suffices hzero : (P.center j).primary (0, k) (Finsupp.single (i, m) 1) = 0 by
      simp only [hzero, smul_zero]
    apply DirectSum.ext
    intro n
    change (P.center j).primary (0, k) (Finsupp.single (i, m) 1) n = 0
    by_contra hn
    have he := (P.center j).primary_degree _ _ n hn
    have hsingle :
        (Finsupp.single (i, m) (1 : ℕ)).sum
            (fun a (e : ℕ) => (e : ℤ) * bulk degree a) =
          (1 : ℤ) * bulk degree (i, m) :=
      Finsupp.sum_single_index (a := (i, m)) (b := (1 : ℕ))
        (h := fun a (e : ℕ) => (e : ℤ) * bulk degree a) (by simp)
    erw [hsingle] at he
    have hdeg : (n : ℤ) + (0 - 2 * k) + (2 - (degree i : ℤ) - 2 * (m : ℤ)) = 2 := by
      simpa only [map_zero, Int.natCast_one, one_mul, bulk] using he
    have htop : 2 * TopologicalSpace.dim V.over.left < n := by omega
    apply hn
    apply DirectSum.of_injective (β := QRR.cohomologyPart V) n
    rw [map_zero]
    exact QRR.cohomology_eq_zero V n htop _ (DirectSum.lof_mem_summand (R := ℂ) (M := QRR.cohomologyPart V) n _)
  · intro i hi
    exact centerMapJacobian_child1 X I r hr codimension g h bX bZ hUnitX hUnitZ N
      b one degree hb1 hbdeg P hP j i α hi
  · intro q l m hα
    have hdir (k : ℤ) : derivative k =
        centerMapTaylorDerivative X I r hr codimension g h bX bZ hUnitX hUnitZ N
          b one degree hb1 hbdeg P hP j (Sum.inr ⟨q, l, m⟩) k := by
      dsimp only [derivative]
      dsimp only [fsb] at hα
      rw [centerMapTaylorDerivative_def, centerMapTaylorDerivative_def, hα]
    have hex := centerMapJacobian_child2 X I r hr codimension g h bX bZ hUnitX hUnitZ N
      b one degree hb1 hbdeg P hP j q l m
    constructor
    · intro k hk
      rw [hdir, hex k (by omega), ite_eq_right (ne_of_lt hk)]
    · rw [hdir, hex (-((l.val : ℤ) + 1)) (by omega), ite_eq_left rfl]
      rfl

end HodgeAtoms
