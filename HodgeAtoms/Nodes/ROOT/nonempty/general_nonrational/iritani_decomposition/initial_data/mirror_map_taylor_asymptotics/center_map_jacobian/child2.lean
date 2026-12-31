module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.change.«8622b0007de7b5b1f8b68e75»
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import Mathlib.Algebra.MonoidAlgebra.Grading
import HodgeAtoms.Nodes.change.«8622b0007de7b5b1f8b68e75».api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_linear_term_inversion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_cz_gaussian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_center_gaussian_leading

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The center-class line of Iritani's `asymptotics_mirrormaps`: for the actual
normalized center mirror map `η_j = σ_j - (r-1)λ_j·1` (whose `ϑ`-derivative agrees
with that of `σ_j`, the shift being `ϑ`-independent, and whose translated primary
factor is `σ_j - h_j`), each derivative in a finite-slice center direction
`c_α = c_{l,m}` at `Q_W = ϑ = 0`, namely `centerMapTaylorDerivative … j α k` at
each exponent `k` of `w = 𝔮^(-1/(r-1))`, agrees modulo the scaled error space
`(-1)^l λ_j^(l+1) E`, `E = w·H*(Z; ℂ)[w]`, with `(-1)^l λ_j^(l+1) φ_Z,m`.
Coefficientwise in `w`: `λ_j = lambdaPhase r j · w⁻¹`, so the scaled error space
has `w`-exponents `≥ -l`, and the difference
`(∂_{ϑ^α} η_j)|_{Q_W=ϑ=0} - (-1)^l λ_j^(l+1) φ_Z,m` has no coefficient at any
exponent `< -l`; at the leading exponent `k = -(l+1)` the derivative coefficient
is `(-1)^l (lambdaPhase r j)^(l+1) • φ_Z,m` (with `φ_Z,m = bZ q m` at degree `q`),
and it vanishes at every exponent `< -(l+1)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2"]
theorem centerMapJacobian_child2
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
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P) →
        ∀ (j : Fin (r - 1)) (q : ℕ) (l : Fin (r - 1)) (m : ιZ q) (k : ℤ), k < -(l.val : ℤ) →
          centerMapTaylorDerivative X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b one degree hb1 hbdeg P hP
              j (Sum.inr ⟨q, l, m⟩) k =
            if k = -((l.val : ℤ) + 1) then
              ((-1 : ℂ) ^ l.val * lambdaPhase r j.val ^ (l.val + 1)) •
                DirectSum.lof ℂ ℕ
                  (fun n => ((TopCat.of
                    (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)).singularCohomology
                      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) q (bZ q m)
            else 0 := by
  intro F A H J bulk b one degree hb1 hbdeg P hP j q l m k hk
  obtain ⟨f, bx, bt, cz, hD, hI, -, -, hC⟩ :=
    geometricFourierUnitFactorization_images X I r hr codimension g N b one degree P hP
  obtain ⟨series, hExp, hcz⟩ :=
    centerMapJacobian_child2_czGaussian X I r hr codimension g N f bx bt cz hI
  obtain ⟨s, hs, hform0, hform⟩ :=
    centerMapJacobian_child2_centerGaussianLeading X I r hr codimension g h bX bZ hUnitX hUnitZ N
      b one degree hb1 hbdeg f hD j q l m
  have hseq := centerInverseLambdaExpansion_unique _ _ _ _
    (centerInverseLambdaExpansion_finsuppSum _ N _
      (fun i n => (masterBorelRestrictionHom X.over I g (f 0 (Finsupp.single (i, n) 1))).2.1)
      (fun i n => series 0 (Finsupp.single (i, n) 1)) (fun i n => hExp 0 _)) hs
  rw [centerMapTaylorDerivative_def X I r hr codimension g h bX bZ hUnitX hUnitZ N
    b one degree hb1 hbdeg P hP j _ k]
  refine (centerMapJacobian_child2_linearTermInversion X I r hr codimension g h bX bZ
    hUnitX hUnitZ N b one degree hb1 hbdeg P hP cz hC j q l m k hk).trans ?_
  refine (hcz _ j k (-1)).trans ?_
  rw [← hseq] at hform0 hform
  split_ifs with hkl
  · rw [hkl]
    exact hform
  · exact (congrArg (fun y => y.coeff (-1 : ℤ)) (hform0 k (by omega))).trans rfl

end HodgeAtoms
