module

public import HodgeAtoms.Nodes.change.«8622b0007de7b5b1f8b68e75»
import all HodgeAtoms.Nodes.change.«8622b0007de7b5b1f8b68e75»
import all HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- Negative-tail vanishing for `centerMapTaylorDerivative`: the pole bound
in `GeometricFourierUnitFactorization` for the center branch, applied at
master exponent `0` to each singleton bulk monomial occurring in the frame
expansion of the finite-slice class, and finiteness of that expansion, give a
uniform natural bound below which every coefficient at `w`-exponents
`k < -B` vanishes. This is the negative-tail step toward
`centerMapJacobian_child1`; vanishing at every `k < 0` and the value at
`k = 0` need the further identification of the singleton coefficients (via
the ordinary Fourier transform inversion and its center image), which is
not part of this lemma. -/
theorem centerMapTaylorDerivative_eq_zero_of_lt_neg_bound
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree))
        (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P)
        (j : Fin (r - 1)) (α : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)),
        ∃ B : ℕ, ∀ k : ℤ, k < -(B : ℤ) →
          centerMapTaylorDerivative X I r hr codimension g h bX bZ hUnitX hUnitZ N
            b one degree hb1 hbdeg P hP j α k = 0 := by
  intro F A H J bulk b one degree hb1 hbdeg P hP j α
  obtain ⟨bound, _, _, hbound, _, _⟩ := hP.2.2.1 j
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
    g h bX bZ
    (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
  have hD : ∀ k : ℤ, centerMapTaylorDerivative X I r hr codimension g h bX bZ
        hUnitX hUnitZ N b one degree hb1 hbdeg P hP j α k =
      (b.repr (slice.1 α).val).sum fun i p =>
        p.sum fun n a => a • (P.center j).primary (0, k) (Finsupp.single (i, n) 1) :=
    fun k => rfl
  refine ⟨∑ i ∈ (b.repr (slice.1 α).val).support,
      ∑ n ∈ ((b.repr (slice.1 α).val) i).support,
        bound 0 (Finsupp.single (i, n) 1), ?_⟩
  intro k hk
  rw [hD]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro i hi
  simp only [Polynomial.sum_def]
  apply Finset.sum_eq_zero
  intro n hn
  have hle1 : bound 0 (Finsupp.single (i, n) 1) ≤
      ∑ n' ∈ ((b.repr (slice.1 α).val) i).support,
        bound 0 (Finsupp.single (i, n') 1) :=
    Finset.single_le_sum (f := fun n' => bound 0 (Finsupp.single (i, n') 1))
      (fun _ _ => Nat.zero_le _) hn
  have hle2 : (∑ n' ∈ ((b.repr (slice.1 α).val) i).support,
        bound 0 (Finsupp.single (i, n') 1)) ≤
      ∑ i' ∈ (b.repr (slice.1 α).val).support,
        ∑ n' ∈ ((b.repr (slice.1 α).val) i').support,
          bound 0 (Finsupp.single (i', n') 1) :=
    Finset.single_le_sum (f := fun i' => ∑ n' ∈ ((b.repr (slice.1 α).val) i').support,
        bound 0 (Finsupp.single (i', n') 1)) (fun _ _ => Nat.zero_le _) hi
  have hleB : (bound 0 (Finsupp.single (i, n) 1) : ℤ) ≤
      ((∑ i' ∈ (b.repr (slice.1 α).val).support,
        ∑ n' ∈ ((b.repr (slice.1 α).val) i').support,
          bound 0 (Finsupp.single (i', n') 1) : ℕ) : ℤ) := by
    exact_mod_cast hle1.trans hle2
  have hk' : k < -(bound 0 (Finsupp.single (i, n) 1) : ℤ) := by omega
  have hz := (hbound 0 (Finsupp.single (i, n) 1) k hk').1
  simp only [hz, smul_zero]

/-- Unfolding equation for `centerMapTaylorDerivative`: on branch `j`, in the
finite-slice direction `α` and at `w`-exponent `k`, it is the frame expansion of the
finite-slice class `c_α` (each frame coordinate a polynomial in `λ`, written as its
coefficients at `λ^n`) applied to the singleton bulk coefficients
`(P.center j).primary (0, k) (single (i, n) 1)` of the center primary factor. -/
theorem centerMapTaylorDerivative_def
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ)
      (hb1 : b one = 1) (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0)
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree))
      (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P)
      (j : Fin (r - 1)) (α : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) (k : ℤ),
      centerMapTaylorDerivative X I r hr codimension g h bX bZ hUnitX hUnitZ N
          b one degree hb1 hbdeg P hP j α k =
        (b.repr (slice.1 α).val).sum fun i p =>
          p.sum fun n a => a • (P.center j).primary (0, k) (Finsupp.single (i, n) 1) := by
  intro F A H J bulk slice b one degree hb1 hbdeg P hP j α k
  rfl

end HodgeAtoms
