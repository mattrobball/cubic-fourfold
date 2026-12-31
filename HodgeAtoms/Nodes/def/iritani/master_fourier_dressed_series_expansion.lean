module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_expansion.general
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Expansion of a master Fourier dressed series in the single-monomial dressed
series: for every ample class (fixing the antidiagonal of the degree monoid),
every frame, degrees, input `p` with dressed series `f`, and single-monomial
dressed series `s i k`, at every degree and squarefree bulk monomial `f` is the
signed double sum of the general expansion theorem. The pairing and correlators
are hidden: any two dressed series at the same frame share the unique geometric
witness. -/
@[blueprint "master_fourier_dressed_series_expansion"]
theorem masterFourierDressedSeries_expansion
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    let A := Polynomial ℂ
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    letI : DecidableEq D := Classical.decEq D
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    ∀ (ω : AmpleRealDivisorClass (W[X.over,I]).left),
    letI := effectiveCurveAntidiagonal (W[X.over,I]).hom ω
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ)
      (p : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → ((Fin N × ℕ) →₀ A))
      (f : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
      (s : Fin N → ℕ → D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ),
      MasterFourierDressedSeries X I g N b degree p f →
      (∀ i k, MasterFourierDressedSeries X I g N b degree
        (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (i, 0) ((Polynomial.X : A) ^ k) else 0)
        (s i k)) →
      ∀ d m, (∀ j : Fin N ×ₗ ℕ, degree j.1 % 2 = 1 → m j ≤ 1) →
        f d m = ∑ degrees ∈ Finset.antidiagonal d, ∑ powers ∈ Finset.antidiagonal m,
          bulkKoszulSign (fun j => if decide (degree j.1 % 2 = 1) then 1 else 0)
              ((powers.1.toMultiset.sort ++ powers.2.toMultiset.sort).get) •
            ∑ term ∈ (p degrees.1 powers.1).support,
              ∑ k ∈ (p degrees.1 powers.1 term).support,
                ((p degrees.1 powers.1 term).coeff k) •
                  ((localizedZ F) ^ term.2 * s term.1 k degrees.2 powers.2) := by
  dsimp only
  intro ω b degree p f s hf hs d m hm
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : DecidableEq (effectiveNumericalCurveClasses (W[X.over,I]).hom) := Classical.decEq _
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses (W[X.over,I]).hom) :=
    effectiveCurveAntidiagonal (W[X.over,I]).hom ω
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
      (masterEquivariantTarget X I).over := masterTargetModObj g
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ModObj (T).X (masterEquivariantTarget X I).over := g.action
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    complexPoint_continuousSMul (masterEquivariantTarget X I).over
  obtain ⟨ωf, B, cor, hgeo, hexp⟩ :=
    (masterFourierDressedSeries_iff X I g N b degree p f).mp hf
  have hinstf : effectiveCurveAntidiagonal (W[X.over,I]).hom ωf =
      effectiveCurveAntidiagonal (W[X.over,I]).hom ω := Subsingleton.elim _ _
  rw [hinstf] at hexp
  have haction := masterTarget_action_coordinates g
  have hs' : ∀ i k d' m', BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ (s i k d' m')
      (fundamentalSolutionTangentCoefficient B
        (fun a : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1)
        (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1)) cor
        b (fun a => decide (degree a % 2 = 1))
        (fun d'' m'' => if d'' = 0 ∧ m'' = 0 then
          Finsupp.single (i, 0) ((Polynomial.X : Polynomial ℂ) ^ k) else 0) d' m') := by
    intro i k d' m'
    obtain ⟨ωik, Bik, corik, hgeoik, hexpik⟩ :=
      (masterFourierDressedSeries_iff X I g N b degree _ (s i k)).mp (hs i k)
    obtain ⟨hB, hcor⟩ := geometricBorelFundamentalSolutionInputs_unique
      (masterEquivariantTarget X I) haction B Bik cor corik hgeo hgeoik
    rw [← hB, ← hcor] at hexpik
    have hinstik : effectiveCurveAntidiagonal (W[X.over,I]).hom ωik =
        effectiveCurveAntidiagonal (W[X.over,I]).hom ω := Subsingleton.elim _ _
    rw [hinstik] at hexpik
    exact hexpik d' m'
  have hC : ∀ (c : ℂ) (w : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ),
      Polynomial.C c • w = c • w := by
    intro c w
    show (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)
      (Polynomial.C c)) • w = c • w
    rw [Polynomial.aeval_C, smul_eq_mul, Algebra.smul_def]
  have hm' : ∀ j : Fin N ×ₗ ℕ,
      (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1)) j = true → m j ≤ 1 :=
    fun j hj => hm j (of_decide_eq_true hj)
  exact borelDressedSeries_expansion hC
    (fun a : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1)
    (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1))
    b (fun a => decide (degree a % 2 = 1)) B cor p f hexp s hs' d m hm'

end HodgeAtoms
