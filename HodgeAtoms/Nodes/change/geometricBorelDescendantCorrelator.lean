module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_add
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_smul
public import HodgeAtoms.Nodes.change.geometricBorelDescendantValuePure
public import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.integral_degree
public import HodgeAtoms.Nodes.def.iritani.borel_loop_integer_grading_public.borelIntegerGrading.api
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

section

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- A polynomial with the geometric value of a descendant integral is determined by it. -/
theorem geometricBorelDescendantValue_unique
    (inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)))
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin n → ℕ)
    (p q : Polynomial ℂ)
    (hp : IsGeometricBorelDescendantValue Y n d v a p)
    (hq : IsGeometricBorelDescendantValue Y n d v a q) : p = q := by
  obtain ⟨⟨s, m, c, h⟩, -⟩ := hp
  exact inj (h.trans (hq.2 s m c).symm)

/-- The correlator family is additive in the first insertion slot. -/
theorem correlator_slot_add
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (C : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H → Module.Dual (Polynomial ℂ) H)
      (hin : ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (xs : List H) (b : H),
        IsGeometricBorelDescendantValue Y (xs ++ [b]).length d (xs ++ [b]).get
          (fun i => if i.val = xs.length then k else 0) (C d k xs b))
      (inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)))
      (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (x x' : H) (xs : List H),
      C d k ((x + x') :: xs) = C d k (x :: xs) + C d k (x' :: xs) := by
  classical
  intro _ C hin inj d k x x' xs
  letI := Module.compHom (BorelCohomologyRing (ComplexPoint Y.over) ℂ) (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  refine LinearMap.ext fun b => ?_
  set v : Fin (x :: xs ++ [b]).length → BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
    (x :: xs ++ [b]).get with hv
  set v' : Fin (x :: xs ++ [b]).length → BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
    (x' :: xs ++ [b]).get with hv'
  set v'' : Fin (x :: xs ++ [b]).length → BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
    ((x + x') :: xs ++ [b]).get with hv''
  set ψ : Fin (x :: xs ++ [b]).length → ℕ := fun i => if i.val = xs.length + 1 then k else 0 with hψ
  have hV : IsGeometricBorelDescendantValue Y (x :: xs ++ [b]).length d v ψ (C d k (x :: xs) b) := by
    have h := hin d k (x :: xs) b
    simp only [List.length_cons] at h
    rwa [hψ, hv]
  have hV' : IsGeometricBorelDescendantValue Y (x :: xs ++ [b]).length d v' ψ (C d k (x' :: xs) b) := by
    have h := hin d k (x' :: xs) b
    simp only [List.length_cons] at h
    rwa [hψ, hv']
  have hV'' : IsGeometricBorelDescendantValue Y (x :: xs ++ [b]).length d v'' ψ
      (C d k ((x + x') :: xs) b) := by
    have h := hin d k ((x + x') :: xs) b
    simp only [List.length_cons] at h
    rwa [hψ, hv'']
  have hzero : ∀ (xx : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (j : Fin (x :: xs ++ [b]).length), (hj : (j : ℕ) ≠ 0) →
      ((xx :: xs ++ [b]).get j) = (xs ++ [b]).get ⟨j - 1, by
        have hlen : (x :: xs ++ [b]).length = (xs ++ [b]).length + 1 := by simp
        have hlt : j.val < (x :: xs ++ [b]).length := j.2
        have hne : j.val ≠ 0 := hj
        omega⟩ := by
    intro xx j hj
    rcases j with ⟨j, hj₂⟩
    have hj₀ : j ≠ 0 := hj
    cases j with
    | zero => exact absurd rfl hj₀
    | succ j => simp
  have hcompat : ∀ j : Fin (x :: xs ++ [b]).length, j ≠ ⟨0, by simp⟩ → v' j = v j := by
    intro j hj
    have hj₀ : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    rw [hv', hv, hzero x' j hj₀, hzero x j hj₀]
  have hadd : IsGeometricBorelDescendantValue Y (x :: xs ++ [b]).length d
      (Function.update v ⟨0, by simp⟩ (v ⟨0, by simp⟩ + v' ⟨0, by simp⟩))
      ψ (C d k (x :: xs) b + C d k (x' :: xs) b) :=
    geometricBorelDescendantValue_add Y (x :: xs ++ [b]).length d v v' ψ ⟨0, by simp⟩ _ _ hV hV'
      hcompat
  have hupdate : Function.update v ⟨0, by simp⟩ (v ⟨0, by simp⟩ + v' ⟨0, by simp⟩) = v'' := by
    funext i
    by_cases h : i = ⟨0, by simp⟩
    · subst h
      simp only [Function.update]
      split
      · rw [hv, hv', hv'']
        rfl
      · exact absurd trivial ‹_›
    · simp only [Function.update]
      split
      · exact absurd ‹_› h
      · rw [hv, hzero x i (fun h' => h (Fin.ext h')), hv'',
          hzero (x + x') i (fun h' => h (Fin.ext h'))]
  rw [hupdate] at hadd
  have hfin := geometricBorelDescendantValue_unique Y inj (x :: xs ++ [b]).length d v'' ψ
    _ _ hV'' hadd
  show C d k ((x + x') :: xs) b = (C d k (x :: xs) + C d k (x' :: xs)) b
  rw [LinearMap.add_apply]
  exact hfin

/-- The correlator family is homogeneous in the first insertion slot. -/
theorem correlator_slot_smul
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (C : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H → Module.Dual (Polynomial ℂ) H)
      (hin : ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (xs : List H) (b : H),
        IsGeometricBorelDescendantValue Y (xs ++ [b]).length d (xs ++ [b]).get
          (fun i => if i.val = xs.length then k else 0) (C d k xs b))
      (inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)))
      (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (r : Polynomial ℂ) (x : H)
      (xs : List H), C d k ((r • x) :: xs) = r • C d k (x :: xs) := by
  classical
  intro _ C hin inj d k r x xs
  letI := Module.compHom (BorelCohomologyRing (ComplexPoint Y.over) ℂ) (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  refine LinearMap.ext fun b => ?_
  set v : Fin (x :: xs ++ [b]).length → BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
    (x :: xs ++ [b]).get with hv
  set v'' : Fin (x :: xs ++ [b]).length → BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
    ((r • x) :: xs ++ [b]).get with hv''
  set ψ : Fin (x :: xs ++ [b]).length → ℕ := fun i => if i.val = xs.length + 1 then k else 0 with hψ
  have hV : IsGeometricBorelDescendantValue Y (x :: xs ++ [b]).length d v ψ (C d k (x :: xs) b) := by
    have h := hin d k (x :: xs) b
    simp only [List.length_cons] at h
    rwa [hψ, hv]
  have hV'' : IsGeometricBorelDescendantValue Y (x :: xs ++ [b]).length d v'' ψ
      (C d k ((r • x) :: xs) b) := by
    have h := hin d k ((r • x) :: xs) b
    simp only [List.length_cons] at h
    rwa [hψ, hv'']
  have hzero : ∀ (xx : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (j : Fin (x :: xs ++ [b]).length), (hj : (j : ℕ) ≠ 0) →
      ((xx :: xs ++ [b]).get j) = (xs ++ [b]).get ⟨j - 1, by
        have hlen : (x :: xs ++ [b]).length = (xs ++ [b]).length + 1 := by simp
        have hlt : j.val < (x :: xs ++ [b]).length := j.2
        have hne : j.val ≠ 0 := hj
        omega⟩ := by
    intro xx j hj
    rcases j with ⟨j, hj₂⟩
    have hj₀ : j ≠ 0 := hj
    cases j with
    | zero => exact absurd rfl hj₀
    | succ j => simp
  have hsmul := geometricBorelDescendantValue_smul Y (x :: xs ++ [b]).length d v ψ ⟨0, by simp⟩ r
    (C d k (x :: xs) b) hV
  have hupdate : Function.update v ⟨0, by simp⟩ (r • v ⟨0, by simp⟩) = v'' := by
    funext i
    by_cases h : i = ⟨0, by simp⟩
    · subst h
      simp only [Function.update]
      split
      · rw [hv, hv'']
        rfl
      · exact absurd trivial ‹_›
    · simp only [Function.update]
      split
      · exact absurd ‹_› h
      · rw [hv, hzero x i (fun h' => h (Fin.ext h')), hv'',
          hzero (r • x) i (fun h' => h (Fin.ext h'))]
  rw [hupdate] at hsmul
  have hfin := geometricBorelDescendantValue_unique Y inj (x :: xs ++ [b]).length d v'' ψ
    _ _ hV'' hsmul
  show C d k ((r • x) :: xs) b = (r • C d k (x :: xs)) b
  rw [LinearMap.smul_apply, smul_eq_mul]
  exact hfin

/-- The correlator family vanishes on the zero first insertion. -/
theorem correlator_slot_zero
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (C : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H → Module.Dual (Polynomial ℂ) H)
      (hin : ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (xs : List H) (b : H),
        IsGeometricBorelDescendantValue Y (xs ++ [b]).length d (xs ++ [b]).get
          (fun i => if i.val = xs.length then k else 0) (C d k xs b))
      (inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)))
      (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (xs : List H),
      C d k (0 :: xs) = 0 := by
  classical
  intro _ C hin inj d k xs
  have h := correlator_slot_add Y C hin inj d k 0 0 xs
  simp only [add_zero] at h
  exact add_eq_left.mp h.symm

end

end HodgeAtoms
