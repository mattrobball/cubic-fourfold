module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ.api
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.center_pole_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ordinary_cone_data
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_relations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.api

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped DirectSum Classical

namespace HodgeAtoms

/-- A pair which agrees with the factors away from the origin and vanishes there in its primary part
has support in the cone of the pole bound. -/
theorem fourierChartFactors_shift_support {F P J : Type} [TopologicalSpace F] [AddCommGroup P]
    {Eff : AddSubmonoid P} {w : P × ℤ → ℤ} {bw : J → ℤ}
    (E : FourierChartFactors F (P × ℤ) J ((Eff : Set P) ×ˢ (Set.univ : Set ℤ)) w bw)
    (p : P × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing F ℂ)
    (hp : ∀ l m, ¬ (l = 0 ∧ m = 0) → p l m = E.primary l m)
    (bound : P → (J →₀ ℕ) → ℕ) (hb0 : bound 0 0 = 0)
    (hb : ∀ l m k, k < -(bound l m : ℤ) → p (l, k) m = 0 ∧ E.regular (l, k) m = 0)
    (l : P × ℤ) (m : J →₀ ℕ) (hl : ¬ (l.1 ∈ Eff ∧ -(bound l.1 m : ℤ) ≤ l.2)) :
    p l m = 0 ∧ E.regular l m = 0 := by
  by_cases h1 : l.1 ∈ Eff
  · exact hb l.1 m l.2 (not_le.mp fun h3 => hl ⟨h1, h3⟩)
  · rw [hp l m]
    · exact E.support l m (Or.inl fun h3 => h1 h3.1)
    · rintro ⟨rfl, rfl⟩
      exact h1 Eff.zero_mem

/-- The degrees of the coordinates of a shifted primary factor in a homogeneous basis. -/
theorem fourierChartFactors_primary_repr_degree {F L J : Type} [TopologicalSpace F] [AddMonoid L]
    {cone : Set L} {w : L → ℤ} {bw : J → ℤ} (E : FourierChartFactors F L J cone w bw)
    (p : L → (J →₀ ℕ) → OrdinaryCohomologyRing F ℂ)
    (hp : ∀ l m, ¬ (l = 0 ∧ m = 0) → p l m = E.primary l m) (h0 : p 0 0 = 0) {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (OrdinaryCohomologyRing F ℂ)) (deg : Fin n → ℕ)
    (hb : ∀ i, ∃ c, b i = DirectSum.of (OrdinaryPiece F) (deg i) c) (l : L) (m : J →₀ ℕ) (c : Fin n)
    (hc : b.repr (p l m) c ≠ 0) :
    w l + (m.sum fun a e => (e : ℤ) * bw a) = 2 - (deg c : ℤ) := by
  by_cases hne : l = 0 ∧ m = 0
  · refine absurd ?_ hc
    rw [hne.1, hne.2, h0, map_zero]
    rfl
  · rw [hp l m hne] at hc
    have h1 := E.primary_degree l m (deg c) (homogeneousBasis_repr_ne_zero b deg hb _ c hc)
    linarith

/-- The degrees of the coordinates of a regular factor in a homogeneous basis. -/
theorem fourierChartFactors_regular_repr_degree {F L J : Type} [TopologicalSpace F]
    {cone : Set L} {w : L → ℤ} {bw : J → ℤ} (E : FourierChartFactors F L J cone w bw) {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (OrdinaryCohomologyRing F ℂ)) (deg : Fin n → ℕ)
    (hb : ∀ i, ∃ c, b i = DirectSum.of (OrdinaryPiece F) (deg i) c) (l : L) (m : J →₀ ℕ) (i : ℕ)
    (c : Fin n) (hc : b.repr ((E.regular l m).coeff i) c ≠ 0) :
    w l + (m.sum fun a e => (e : ℤ) * bw a) = -(deg c : ℤ) - 2 * (i : ℤ) := by
  have h1 := E.regular_degree l m i (deg c) (homogeneousBasis_repr_ne_zero b deg hb _ c hc)
  linarith

/-- The coordinates of the leading coefficient of the fundamental solution. -/
theorem basisSolution_repr_zero (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of ℂ))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) (Y.over.left ↘ Spec (.of ℂ))]
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (t : Fin N) (a : effectiveNumericalCurveClasses Y.structureMap)
    (P : Fin N →₀ ℕ) (c : Fin N) :
    b.repr (basisSolution Y B cor b deg t (a, P) 0) c =
      if a = 0 ∧ P = 0 ∧ t = c then 1 else 0 := by
  rw [basisSolution_zero]
  by_cases h : a = 0 ∧ P = 0
  · rw [ite_eq_left h, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [h.1, h.2, true_and]
  · rw [ite_eq_right h, map_zero, Finsupp.zero_apply, ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩]

/-- The dual basis of an ordinary ruling pairs complementary degrees and is graded symmetric. -/
theorem ordinaryRulingOnFormalGerm_dual {R : Type} [Ring R] [Algebra ℂ R] [SupercommutativeRing R]
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [T2Space R] {L : ℕ} (u : Fin L)
    (degree : Fin L → ℕ) (dim : ℕ) (dual : (Fin L → ℂ) ≃ₗ[ℂ] (Fin L → ℂ))
    (F : ((ℕ ×ₗ Fin L) →₀ ℕ) → R) (h : OrdinaryRulingOnFormalGerm u degree dim dual F) :
    (∀ a c, dual (Pi.single a 1) c ≠ 0 → degree a + degree c = 2 * dim) ∧
    ∀ a c, dual (Pi.single a 1) c =
      (-1 : ℂ) ^ ((degree a : ZMod 2).val * (degree c : ZMod 2).val) * dual (Pi.single c 1) a := by
  have h1 := (ordinaryRulingOnFormalGerm_iff u degree dim dual F).mp h
  have h2 := (ordinaryRulingAtCoefficients_iff u degree dim dual _).mp
    (h1.2 R h1.1 (ContinuousAlgHom.id ℂ R) fun w x hx => hx)
  exact ⟨h2.2.2.1, h2.2.2.2.1⟩

/-- A point of the formal graph for a dual basis and a potential which meet the defining equations
lies in the ordinary genus-zero cone over the coefficient ring. -/
theorem mem_ordinaryCone_of_formalGermGraph (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A) {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (⨁ j, OrdinaryPiece (ComplexPoint Y.over) j))
    (degree : Fin L → ℕ) (cls : ∀ i, OrdinaryPiece (ComplexPoint Y.over) (degree i))
    (hcls : ∀ i, φ i =
      DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) (degree i) (cls i))
    (G : ∀ n : ℕ, (Fin n → ℕ) → effectiveNumericalCurveClasses Y.structureMap →
      _root_.MultilinearMap (RingHom.id ℂ)
        (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ℂ)
    (F : ((ℕ ×ₗ Fin L) →₀ ℕ) →
      ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA))
    (dual : (Fin L → ℂ) ≃ₗ[ℂ] (Fin L → ℂ))
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hG : ∀ n p d (x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ),
      G n p d (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ x) =
        ((descendantCorrelators Y n p).2 d x : ℚ))
    (hF : ∀ m d, (F m).val.coeff d =
      descendantBulkCoefficient (fun j : ℕ ×ₗ Fin L => decide (degree j.2 % 2 = 1)) m
        (fun xs => if d = 0 ∧ xs.length < 3 then 0 else
          (-1 : ℂ) ^ (xs.map Prod.fst).sum *
            G xs.length (fun i => (xs.get i).1) d (fun i => φ (xs.get i).2)))
    (hin : OrdinaryFundamentalSolutionInputs Y B cor)
    (hdual : ∀ a b, (∑ c, B (φ b) (φ c) * dual (Pi.single a 1) c) = if b = a then 1 else 0)
    (u : Fin L) (hu : degree u = 0)
    (hone : φ u = (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (R' : Type) [Ring R'] [Algebra ℂ R'] [SupercommutativeRing R'] [UniformSpace R']
    [IsUniformAddGroup R'] [IsTopologicalRing R'] [T2Space R'] (Filt : ℕ → Ideal R')
    (hTop : ((∀ w, IsComplete (SupercommutativeRing.grading (A := R') w : Set R')) ∧
      (∀ U ∈ nhds (0 : R'), ∃ n, (Filt n : Set R') ⊆ U)))
    (ext : ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA) →A[ℂ] R')
    (hCont : Continuous ext)
    (hed : ∀ w r, (∀ d, r.val.coeff d ≠ 0 →
        novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) d = w) →
      ext r ∈ SupercommutativeRing.grading (A := R') (w, 0))
    (pt : ℤ → Fin L → R')
    (hpt : pt ∈ formalGermGraph degree u (fun a b => dual (Pi.single a 1) b) fun m => ext (F m)) :
    pt ∈ (actualGenusZeroGiventalCone Y A hA φ degree cls hcls u hu hone).2 R' Filt hTop ext hCont
      hed := by
  obtain ⟨h1, h2⟩ := ordinaryConeData_unique Y A hA φ degree cls hcls G F dual B cor hG hF hin hdual
  rw [actualGenusZeroGiventalCone_snd_apply]
  have h3 := funext fun a => funext fun b => h1 a b
  have h4 := funext fun m => congrArg ext (h2 m)
  rw [← h3]
  exact h4 ▸ hpt

end HodgeAtoms
