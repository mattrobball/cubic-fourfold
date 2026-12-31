module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeAtoms.Nodes.change.«8622b0007de7b5b1f8b68e75»
import HodgeAtoms.Nodes.change.«8622b0007de7b5b1f8b68e75».api
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import Mathlib.Algebra.MonoidAlgebra.Grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child1_linear_term_inversion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child1_center_gaussian_leading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_cz_gaussian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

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

/-- The base-class line of the center mirror-map Taylor asymptotics at
`Q_W = ϑ = 0` (Iritani, `asymptotics_mirrormaps`, third line, first case).
The derivative is `centerMapTaylorDerivative … j α k`, indexed by `k`, the
exponent of `w = 𝔮^(-1/(r-1))`: `k < 0` would be a positive power of `𝔮`,
`k = 0` is the `𝔮⁰` coefficient, and `k ≥ 1` are the negative fractional
powers spanning `E = w·H*(Z)[w]` of `graded_completions`, left unrestricted
here.  For every `α` with `c_α = c_i`, the coefficients at `k < 0` vanish
and the coefficient at `k = 0` is `ι*φ_X,i`, the ordinary pullback to `Z`
of the `X`-basis class along `ι : Z → X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child1"]
theorem centerMapJacobian_child1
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
        ∀ (j : Fin (r - 1)) (i : Σ q, ιX q)
          (α : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)),
          fsb.1 α = fsb.1 (Sum.inl i) →
          (∀ k : ℤ, k < 0 →
            centerMapTaylorDerivative X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b one degree hb1 hbdeg P hP j α k = 0) ∧
          centerMapTaylorDerivative X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b one degree hb1 hbdeg P hP j α 0 = DirectSum.lof ℂ ℕ
            (fun q => Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q) i.1
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (Point.continuousMap (Over.homMk I.subschemeι rfl :
                Z[X.over,I] ⟶ X.over))) i.1).hom (bX i.1 i.2)) := by
  intro F A H J bulk fsb b one degree hb1 hbdeg P hP j i α hα
  obtain ⟨f, bx, bt, cz, hD, hI, -, -, hC⟩ :=
    geometricFourierUnitFactorization_images X I r hr codimension g N b one degree P hP
  obtain ⟨series, hExp, hcz⟩ :=
    centerMapJacobian_child2_czGaussian X I r hr codimension g N f bx bt cz hI
  obtain ⟨s, hs, hform0, hform⟩ :=
    centerMapJacobian_child1_centerGaussianLeading X I r hr codimension g h bX bZ hUnitX hUnitZ N
      b one degree hb1 hbdeg f hD j i α hα
  have hseq := centerInverseLambdaExpansion_unique _ _ _ _
    (centerInverseLambdaExpansion_finsuppSum _ N _
      (fun a n => (masterBorelRestrictionHom X.over I g (f 0 (Finsupp.single (a, n) 1))).2.1)
      (fun a n => series 0 (Finsupp.single (a, n) 1)) (fun a n => hExp 0 _)) hs
  constructor
  · intro k hk
    rw [centerMapTaylorDerivative_def X I r hr codimension g h bX bZ hUnitX hUnitZ N
      b one degree hb1 hbdeg P hP j α k]
    refine (centerMapJacobian_child1_linearTermInversion X I r hr codimension g h bX bZ
      hUnitX hUnitZ N b one degree hb1 hbdeg P hP cz hC j i α hα k (le_of_lt hk)).trans ?_
    refine (hcz _ j k (-1)).trans ?_
    have key := hform0 k hk
    rw [← hseq] at key
    exact (congrArg (fun y => y.coeff (-1 : ℤ)) key).trans rfl
  · rw [centerMapTaylorDerivative_def X I r hr codimension g h bX bZ hUnitX hUnitZ N
      b one degree hb1 hbdeg P hP j α 0]
    refine (centerMapJacobian_child1_linearTermInversion X I r hr codimension g h bX bZ
      hUnitX hUnitZ N b one degree hb1 hbdeg P hP cz hC j i α hα 0 le_rfl).trans ?_
    refine (hcz _ j 0 (-1)).trans ?_
    have key := hform
    rw [← hseq] at key
    exact key

end HodgeAtoms
