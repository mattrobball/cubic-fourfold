module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_divisor_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_string_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_divisor
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantDegreeTwoCharacter

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The equivariant divisor equation in the stable range, read from the ordinary one
on the smooth projective associated bundles. -/
theorem geometricBorelDivisor_stable
    (W : SmoothProjectiveComplexVariety) [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)] (N : ℕ) :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) H) (degree : Fin N → ℕ)
      (_ : ∀ j k, k ≠ degree j → (b j) k = 0)
      (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ (d : effectiveNumericalCurveClasses W.structureMap)
        (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) 2) (xs : List H),
        d ≠ 0 ∨ 2 ≤ xs.length →
        cor d 0 (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint W.over) k : Type)) 2 ξ :: xs) =
          Polynomial.C (equivariantDegreeTwoCharacter W ξ d) • cor d 0 xs := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  intro b degree hb B cor hg d ξ xs hst
  cases N with
  | zero =>
    have hz (y : H) : y = 0 := b.repr.injective (Subsingleton.elim _ _)
    exact LinearMap.ext fun y => by simp [hz y]
  | succ L =>
    have read (s : ℕ) (hs : TopologicalSpace.dim W.scheme + 3 ≤ s) (y : H) :
        (cor d 0 (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint W.over) k : Type)) 2 ξ :: xs) y).coeff s =
          ((Polynomial.C (equivariantDegreeTwoCharacter W ξ d) • cor d 0 xs) y).coeff s := by
      obtain ⟨V, hdim, _A, _hA, BV, corV, emb, res, c, _bV, hV, hemb, _hdown, _hsur, hc,
        _hP, hC, _hconst, _hnil, _hmul, hdeg2, _hbasis⟩ :=
        geometricBorelStage_divisor_models W L b degree hb B cor hg s (by omega) (by omega)
      obtain ⟨eta, hresη, hpairη⟩ := hdeg2 (by omega) ξ
      have hst' : emb d ≠ 0 ∨ 2 ≤ (xs.map res).length := by
        rw [List.length_map]
        exact hst.imp_left fun h e => h (hemb (e.trans (map_zero emb).symm))
      letI := hdim
      have hdiv := ordinaryCor_divisor V BV corV hV (emb d) 0 eta (xs.map res) hst' (res y)
      letI : IsLocallyNoetherian V.over.left := inferInstanceAs (IsLocallyNoetherian V.scheme)
      letI : LocallyOfFiniteType (V.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType V.structureMap)
      letI : SecondCountableTopology (ComplexPoint V.over) :=
        ComplexPoint.secondCountableTopology V.over
      have hdiv' : corV (emb d) 0 (DirectSum.of _ 2 eta :: xs.map res) (res y) =
          (Classical.choose (numericalPairing V.over
            (TopologicalSpace.dim V.over.left)).2) eta (emb d).1 *
            corV (emb d) 0 (xs.map res) (res y) := by
        simpa using hdiv
      have hm : (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint W.over) k : Type)) 2 ξ :: xs).map res =
          DirectSum.of _ 2 eta :: xs.map res := by
        rw [List.map_cons, hresη]
      have h1 := hC d 0 (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint W.over) k : Type)) 2 ξ :: xs) y
      have h2 := hC d 0 xs y
      rw [hm] at h1
      refine mul_left_cancel₀ hc ?_
      rw [← h1, hdiv', h2, hpairη d]
      rw [LinearMap.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul]
      ring
    exact dual_eq_of_stage_coeff _ _ _ fun s hs y => read s hs y

/-- The equivariant divisor equation at an arbitrary list position in the stable
range, read from the ordinary one at an arbitrary position on the smooth
projective associated bundles. -/
theorem geometricBorelDivisor_general
    (W : SmoothProjectiveComplexVariety) [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)] (N : ℕ) :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) H) (degree : Fin N → ℕ)
      (_ : ∀ j k, k ≠ degree j → (b j) k = 0)
      (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ (d : effectiveNumericalCurveClasses W.structureMap)
        (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) 2)
        (l r : List H), d ≠ 0 ∨ 3 ≤ (l ++ r).length →
        ∀ y : H, cor d 0 (l ++ DirectSum.of _ 2 ξ :: r) y =
          Polynomial.C (equivariantDegreeTwoCharacter W ξ d) * cor d 0 (l ++ r) y := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  intro b degree hb B cor hg d ξ l r hn
  have hcov : cor d 0 (l ++ DirectSum.of _ 2 ξ :: r) =
      Polynomial.C (equivariantDegreeTwoCharacter W ξ d) • cor d 0 (l ++ r) := by
    cases N with
    | zero =>
      have hz (y : H) : y = 0 := b.repr.injective (Subsingleton.elim _ _)
      exact LinearMap.ext fun y => by simp [hz y]
    | succ L =>
      refine dual_eq_of_stage_coeff _ _ (TopologicalSpace.dim W.scheme + 3) ?_
      intro s hs y
      obtain ⟨V, hdim, _A, _hA, BV, corV, emb, res, c, _bV, hV, hemb, _hdown, _hsur, hc,
        _hP, hC, _hconst, _hnil, _hmul, hdeg2, _hbasis⟩ :=
        geometricBorelStage_divisor_models W L b degree hb B cor hg s (by omega) (by omega)
      obtain ⟨eta, hresη, hpairη⟩ := hdeg2 (by omega) ξ
      letI := hdim
      letI : IsLocallyNoetherian V.over.left := inferInstanceAs (IsLocallyNoetherian V.scheme)
      letI : LocallyOfFiniteType (V.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType V.structureMap)
      letI : SecondCountableTopology (ComplexPoint V.over) :=
        ComplexPoint.secondCountableTopology V.over
      have hst' : emb d ≠ 0 ∨ 3 ≤ ((l.map res) ++ (r.map res)).length := by
        rw [List.length_append, List.length_map, List.length_map, ← List.length_append]
        exact hn.imp_left fun h e => h (hemb (e.trans (map_zero emb).symm))
      have hdiv' := ordinaryCor_divisor_insert V BV corV hV (emb d) eta (l.map res)
        (r.map res) hst' (res y)
      rw [← List.map_append] at hdiv'
      have hm : (l ++ DirectSum.of _ 2 ξ :: r).map res =
          (l.map res) ++ DirectSum.of _ 2 eta :: (r.map res) := by
        rw [List.map_append, List.map_cons, hresη]
      have h1 := hC d 0 (l ++ DirectSum.of _ 2 ξ :: r) y
      have h2 := hC d 0 (l ++ r) y
      rw [hm] at h1
      rw [LinearMap.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul]
      refine mul_left_cancel₀ hc ?_
      rw [← h1, hdiv', h2, hpairη d]
      ring
  intro y
  have hy := LinearMap.congr_fun hcov y
  rwa [LinearMap.smul_apply, smul_eq_mul] at hy

end HodgeAtoms
