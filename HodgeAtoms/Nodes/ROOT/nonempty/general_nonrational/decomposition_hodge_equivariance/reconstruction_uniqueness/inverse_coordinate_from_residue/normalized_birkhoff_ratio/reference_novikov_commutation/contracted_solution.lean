module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.descendant_correlator_slide
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.bilinear_extend

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open scoped Classical MonObj

namespace HodgeAtoms


/-- The two-point descendant operator in a contracted class commutes with base divisors. -/
theorem ordinaryFundamentalSolutionInputs_contracted
    (Y X : SmoothProjectiveComplexVariety) (π : Y.over ⟶ X.over) [IsProper π.left]
    (hbase_π : π.left ≫ X.structureMap = Y.structureMap) :
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let D := effectiveNumericalCurveClasses Y.structureMap
    ∀ (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H),
      OrdinaryFundamentalSolutionInputs Y B cor →
      ∃ A : D → ℕ → H →ₗ[ℂ] Module.Dual ℂ H,
        (∀ d j x, A d j x = cor d j [x]) ∧
        ∀ (d : D), properNumericalCurvePushforward π.left hbase_π d.val = 0 →
        ∀ (j : ℕ) (ξ : (TopCat.of (ComplexPoint X.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (x : H),
          let c := ordinaryCohomologyPullback ℂ (Point.continuousMap π) (DirectSum.of _ 2 ξ)
          B.symm (A d j (c * x)) = c * B.symm (A d j x) := by
  classical
  intro H D B cor hin
  let Hq := OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
  let changeY : Hq → H :=
    DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
  have hPair := hin.1
  have hMulti := hin.2.1
  have hCorDesc := hin.2.2
  -- Linear maps `A d j x = cor d j [x]`.
  have hA_exists : ∀ (d : D) (j : ℕ),
      ∃ A : H →ₗ[ℂ] Module.Dual ℂ H, ∀ x, A x = cor d j [x] := by
    intro d j
    obtain ⟨Mlt, hMlt⟩ := hMulti d j 1
    have hOfFn : ∀ x : H, Mlt (Fin.cons (α := fun _ : Fin 1 => H) x Fin.elim0) = cor d j [x] := by
      intro x
      have h := hMlt (Fin.cons (α := fun _ : Fin 1 => H) x Fin.elim0)
      have hlist : List.ofFn (Fin.cons (α := fun _ : Fin 1 => H) x Fin.elim0) = [x] := by simp
      simpa only [hlist] using h
    refine ⟨{ toFun := fun x => Mlt (Fin.cons (α := fun _ : Fin 1 => H) x Fin.elim0)
              map_add' := ?_
              map_smul' := ?_ }, hOfFn⟩
    · intro x y
      have h := Mlt.cons_add (Fin.elim0 : Fin 0 → H) x y
      simpa using h
    · intro r x
      have h := Mlt.cons_smul (Fin.elim0 : Fin 0 → H) r x
      simpa using h
  let A : D → ℕ → H →ₗ[ℂ] Module.Dual ℂ H := fun d j => (hA_exists d j).choose
  have hA : ∀ (d : D) (j : ℕ) (x : H), A d j x = cor d j [x] :=
    fun d j => (hA_exists d j).choose_spec
  let pOf (u : (TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) : Hq :=
    ordinaryCohomologyPullback ℚ (Point.continuousMap π) (DirectSum.of _ 2 u)
  have hd0 : properNumericalCurvePushforward π.left hbase_π
      (0 : D).val = 0 := by
    change properNumericalCurvePushforward π.left hbase_π 0 = 0
    exact (properNumericalCurvePushforward π.left hbase_π).map_zero
  -- The slide identities in rational descendant correlators.
  have slideH2 : ∀ (u : (TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) (d : D),
      properNumericalCurvePushforward π.left hbase_π d.val = 0 → ∀ (j : ℕ) (x y : Hq),
      (descendantCorrelators Y 2 ![0, j]).2 d ![pOf u * x, y] =
        (descendantCorrelators Y 2 ![0, j]).2 d ![x, pOf u * y] := by
    intro u d hd0 j x y
    have h := descendantCorrelators_snd_slide Y X π hbase_π 2 d hd0
      ![0, j] (0 : Fin 2) (1 : Fin 2) (by decide) u ![x, y] x y
    have hL : Function.update (Function.update (![x, y] : Fin 2 → Hq) 0 (pOf u * x)) 1 y =
        ![pOf u * x, y] := by
      funext r; fin_cases r <;> simp
    have hR : Function.update (Function.update (![x, y] : Fin 2 → Hq) 0 x) 1 (pOf u * y) =
        ![x, pOf u * y] := by
      funext r; fin_cases r <;> simp
    rw [← hL, ← hR]
    exact h
  have slideH3 : ∀ (u : (TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) (x y : Hq),
      (descendantCorrelators Y 3 (fun _ => 0)).2 0 ![pOf u * x, y, 1] =
        (descendantCorrelators Y 3 (fun _ => 0)).2 0 ![x, pOf u * y, 1] := by
    intro u x y
    have h := descendantCorrelators_snd_slide Y X π hbase_π 3 0 hd0 (fun _ => 0)
      (0 : Fin 3) (1 : Fin 3) (by decide) u ![x, y, 1] x y
    have hL : Function.update
          (Function.update (![x, y, 1] : Fin 3 → Hq) 0 (pOf u * x)) 1 y =
        ![pOf u * x, y, 1] := by
      funext r; fin_cases r <;> simp
    have hR : Function.update
          (Function.update (![x, y, 1] : Fin 3 → Hq) 0 x) 1 (pOf u * y) =
        ![x, pOf u * y, 1] := by
      funext r; fin_cases r <;> simp
    rw [← hL, ← hR]
    exact h
  have hcorTwo : ∀ (d : D) (j : ℕ) (x y : Hq),
      cor d j [changeY x] (changeY y) =
        ((descendantCorrelators Y 2 ![0, j]).2 d ![x, y] : ℚ) := by
    intro d j x y
    have h := hCorDesc d j [x] y
    dsimp only at h
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.length_cons, List.length_nil] at h
    have hpow : (fun i : Fin 2 => if i.val = 1 then j else 0) = ![0, j] := by
      funext i; fin_cases i <;> simp
    have hget : ([x, y] : List Hq).get = ![x, y] := by
      funext i; fin_cases i <;> simp
    rw [hpow, hget] at h
    simpa only [changeY] using h

  refine ⟨A, hA, ?_⟩
  intro d hd j ξ x c
  have hb : ∀ v w : H, B (c * v) w = B v (c * w) := by
    refine fun v w => bilinear_commute_extends Y X π B.toLinearMap ?_ ξ v w
    intro u t s p
    change B (changeY (p * t)) (changeY s) = B (changeY t) (changeY (p * s))
    rw [hPair, hPair]
    exact congrArg (fun q : ℚ => (q : ℂ)) (slideH3 u t s)
  have ha : ∀ v w : H, A d j (c * v) w = A d j v (c * w) := by
    refine fun v w => bilinear_commute_extends Y X π (A d j) ?_ ξ v w
    intro u t s p
    change A d j (changeY (p * t)) (changeY s) = A d j (changeY t) (changeY (p * s))
    rw [hA, hA, hcorTwo, hcorTwo]
    exact congrArg (fun q : ℚ => (q : ℂ)) (slideH2 u d hd j t s)
  apply B.injective
  apply LinearMap.ext
  intro y
  rw [B.apply_symm_apply, hb, B.apply_symm_apply, ha]

end HodgeAtoms
