module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.predicate
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.ordinary_maps
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.tensor_injective
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.tensor_surjective
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Equiv

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

/-- Rank-two equivariant Gromov–Witten values are unique: if two two-parameter polynomials
both specialize to the rank-one integrals on every one-parameter subgroup, they are equal,
because infinitely many integer specializations force the difference to vanish. -/
theorem torusGromovWitten_unique (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (n : ℕ) (δ : effectiveNumericalCurveClasses V.structureMap)
    (v : Fin n → torusBorelCohomology Bool (ComplexPoint V.over)) (p₁ p₂ : MvPolynomial Bool ℂ)
    (hp₁ : IsTorusGromovWittenValue V n δ v p₁) (hp₂ : IsTorusGromovWittenValue V n δ v p₂) :
    p₁ = p₂ := by
  classical
  rw [isTorusGromovWittenValue_iff] at hp₁ hp₂
  have hpoly : ∀ a b : ℤ, MvPolynomial.eval (fun i : Bool => if i then (a : ℂ) else (b : ℂ))
      (p₁ - p₂) = 0 := by
    intro a b
    obtain ⟨stages, mark, compat, h₁⟩ := (hp₁ a b).1
    have h₂ := (hp₂ a b).2 stages mark compat
    have h12 : Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ)
          (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
            else Polynomial.C (b : ℂ) * Polynomial.X) p₁) =
        Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ)
          (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
            else Polynomial.C (b : ℂ) * Polynomial.X) p₂) :=
      h₁.trans h₂.symm
    have hq0 : Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ)
        (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
          else Polynomial.C (b : ℂ) * Polynomial.X) (p₁ - p₂)) = 0 := by
      rw [map_sub, map_sub, h12, sub_self]
    have hq0poly : MvPolynomial.aeval (R := ℂ)
        (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
          else Polynomial.C (b : ℂ) * Polynomial.X) (p₁ - p₂) = 0 := by
      by_contra hne
      have hex : ∃ r, (MvPolynomial.aeval (fun i : Bool => if i then
            Polynomial.C (a : ℂ) * Polynomial.X
            else Polynomial.C (b : ℂ) * Polynomial.X) (p₁ - p₂)).coeff r ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (by ext m; rw [Polynomial.coeff_zero]; exact h m)
      obtain ⟨r, hr⟩ := hex
      have hcomponent := aeval_borelLambda_punit_component_ne_zero _ r hr
      rw [hq0] at hcomponent
      exact hcomponent (DirectSum.zero_apply _)
    have hcomp : (Polynomial.aeval (R := ℂ) (1 : ℂ)).comp
          (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
            else Polynomial.C (b : ℂ) * Polynomial.X)) =
        MvPolynomial.aeval (fun i : Bool => if i then (a : ℂ) else (b : ℂ)) := by
      apply MvPolynomial.algHom_ext
      intro i
      cases i <;> simp
    have h3 := congrArg (fun F : MvPolynomial Bool ℂ →ₐ[ℂ] ℂ => F (p₁ - p₂)) hcomp
    rw [AlgHom.comp_apply, hq0poly, map_zero] at h3
    exact h3.symm
  -- Show `P := p₁ - p₂ = 0` from vanishing at all `(a, b) ∈ ℤ × ℤ`.
  set P : MvPolynomial Bool ℂ := p₁ - p₂
  set f : Bool → Option Unit := fun i => if i then some () else none with hf
  have hf_inj : Function.Injective f := by
    intro i j hij
    cases i <;> cases j <;> simp [hf] at hij ⊢
  have hkey : ∀ a b : ℤ,
      MvPolynomial.eval (fun x : Option Unit => Option.elim x (b : ℂ) (fun _ => (a : ℂ)))
        (MvPolynomial.rename f P) = 0 := by
    intro a b
    have hcompf : (fun x : Option Unit => Option.elim x (b : ℂ) (fun _ => (a : ℂ))) ∘ f
        = fun i : Bool => if i then (a : ℂ) else (b : ℂ) := by
      funext i
      cases i <;> rfl
    have h1 := hpoly a b
    rw [← hcompf, ← MvPolynomial.eval_rename] at h1
    exact h1
  set Q := MvPolynomial.optionEquivLeft ℂ Unit (MvPolynomial.rename f P) with hQ
  have hmap : ∀ a : ℤ,
      Polynomial.map (MvPolynomial.eval (fun _ : Unit => (a : ℂ))) Q = 0 := by
    intro a
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hsub : (Set.range fun b : ℤ => (b : ℂ)) ⊆
        {x : ℂ | Polynomial.IsRoot
          (Polynomial.map (MvPolynomial.eval (fun _ : Unit => (a : ℂ))) Q) x} := by
      rintro x ⟨b, rfl⟩
      have hzero := hkey a b
      rw [MvPolynomial.optionEquivLeft_elim_eval, ← hQ] at hzero
      exact hzero
    exact (Set.infinite_range_of_injective Int.cast_injective).mono hsub
  have hcoeff : ∀ k : ℕ, MvPolynomial.uniqueAlgEquiv ℂ Unit (Q.coeff k) = 0 := by
    intro k
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hsub : (Set.range fun a : ℤ => (a : ℂ)) ⊆
        {x : ℂ | Polynomial.IsRoot (MvPolynomial.uniqueAlgEquiv ℂ Unit (Q.coeff k)) x} := by
      rintro x ⟨a, rfl⟩
      have hmapk := congrArg (fun p : Polynomial ℂ => p.coeff k) (hmap a)
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hmapk
      show (MvPolynomial.uniqueAlgEquiv ℂ Unit (Q.coeff k)).IsRoot (a : ℂ)
      rw [Polynomial.IsRoot.def, MvPolynomial.eval_uniqueAlgEquiv (fun _ : Unit => (a : ℂ))]
      exact hmapk
    exact (Set.infinite_range_of_injective Int.cast_injective).mono hsub
  have hQcoeff : ∀ k : ℕ, Q.coeff k = 0 := by
    intro k
    have hk := hcoeff k
    rw [← map_zero (MvPolynomial.uniqueAlgEquiv ℂ Unit)] at hk
    exact (MvPolynomial.uniqueAlgEquiv ℂ Unit).injective hk
  have hQ0 : Q = 0 := by
    ext k
    rw [hQcoeff k]
    simp
  have hrename0 : MvPolynomial.rename f P = 0 := by
    have hle := hQ0
    rw [hQ, ← map_zero (MvPolynomial.optionEquivLeft ℂ Unit)] at hle
    exact (MvPolynomial.optionEquivLeft ℂ Unit).injective hle
  have hP0 : P = 0 := by
    have h' := hrename0
    rw [← map_zero (MvPolynomial.rename f)] at h'
    exact MvPolynomial.rename_injective f hf_inj h'
  exact sub_eq_zero.mp hP0

/-- The equivariant parameter map is bijective on a point: the rank-two torus Borel cohomology
of a point is canonically the two-variable complex polynomial ring. -/
theorem torusBorelParameterHom_punit_bijective :
    Function.Bijective
      (fun p : MvPolynomial Bool ℂ => (torusBorelParameterHom Bool PUnit.{1} p).val) := by
  let _ : Unique ↥(TopCat.of PUnit.{1}) := inferInstanceAs (Unique PUnit.{1})
  let pointZeroOneClass :
      ↥((TopCat.of PUnit.{1}).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) :=
    ((TopCat.of PUnit.{1}).singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ)).homologyπ 0
      ((TopCat.of PUnit.{1}).constSingularCocycle ℚ (𝟙 (ModuleCat.of ℚ ℚ)))
  let pointZeroCohomologyPunitEquiv :
      ↥((TopCat.of PUnit.{1}).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) ≃ₗ[ℚ]
        ℚ :=
    (TauCeti.singularCohomologyPointZeroIso (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
      (TopCat.of PUnit.{1})).toLinearEquiv.trans
        (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ))
  have hpointOne : pointZeroCohomologyPunitEquiv pointZeroOneClass = 1 := by
    show (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ)
        (ModuleCat.homLinearEquiv
          ((TauCeti.singularCohomologyPointZeroIso (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
            (TopCat.of PUnit.{1})).toLinearEquiv pointZeroOneClass)) = 1
    rw [CategoryTheory.Iso.toLinearEquiv_apply,
      TauCeti.singularCohomologyPointZeroIso_hom_constSingularCocycle]
    rfl
  let ordinaryCohomologyPunitLinearMap : OrdinaryCohomologyRing PUnit.{1} ℚ →ₗ[ℚ] ℚ :=
    pointZeroCohomologyPunitEquiv.toLinearMap.comp
      (DirectSum.component ℚ ℕ
        (fun n : ℕ =>
          ↥((TopCat.of PUnit.{1}).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) n)) 0)
  have hlinOne : ordinaryCohomologyPunitLinearMap 1 = 1 := by
    rw [show (1 : OrdinaryCohomologyRing PUnit.{1} ℚ) =
        DirectSum.of (fun n : ℕ =>
          ↥((TopCat.of PUnit.{1}).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) n)) 0 pointZeroOneClass from
      (singularCohomologyCupAlgebra (TopCat.of PUnit.{1}) ℚ).2.1]
    show pointZeroCohomologyPunitEquiv
      (DirectSum.component ℚ ℕ
        (fun n : ℕ =>
          ↥((TopCat.of PUnit.{1}).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) n)) 0
        (DirectSum.of (fun n : ℕ =>
          ↥((TopCat.of PUnit.{1}).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) n)) 0 pointZeroOneClass)) = 1
    rw [← DirectSum.lof_eq_of ℚ, DirectSum.component.lof_self]
    exact hpointOne
  have hsmulOne : ∀ x : OrdinaryCohomologyRing PUnit.{1} ℚ,
      x = ordinaryCohomologyPunitLinearMap x • (1 : OrdinaryCohomologyRing PUnit.{1} ℚ) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n v =>
      by_cases hn : n = 0
      · subst hn
        rw [show (1 : OrdinaryCohomologyRing PUnit.{1} ℚ) =
            DirectSum.of (fun n : ℕ =>
              ↥((TopCat.of PUnit.{1}).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                (ModuleCat.of ℚ ℚ) n)) 0 pointZeroOneClass from
          (singularCohomologyCupAlgebra (TopCat.of PUnit.{1}) ℚ).2.1,
          ← DirectSum.of_smul ℚ]
        congr 1
        have hfl : ordinaryCohomologyPunitLinearMap
            (DirectSum.of (fun n : ℕ =>
              ↥((TopCat.of PUnit.{1}).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                (ModuleCat.of ℚ ℚ) n)) 0 v) = pointZeroCohomologyPunitEquiv v := by
          show pointZeroCohomologyPunitEquiv
            (DirectSum.component ℚ ℕ
              (fun n : ℕ =>
                ↥((TopCat.of PUnit.{1}).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                  (ModuleCat.of ℚ ℚ) n)) 0
              (DirectSum.of (fun n : ℕ =>
                ↥((TopCat.of PUnit.{1}).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                  (ModuleCat.of ℚ ℚ) n)) 0 v)) = _
          rw [← DirectSum.lof_eq_of ℚ, DirectSum.component.lof_self]
        rw [hfl]
        apply pointZeroCohomologyPunitEquiv.injective
        rw [map_smul, hpointOne, smul_eq_mul, mul_one]
      · have hv : v = 0 := by
          have h0 := TauCeti.isZero_singularCohomology_point (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) (TopCat.of PUnit.{1}) hn
          exact (ModuleCat.isZero_iff_subsingleton.mp h0).elim v 0
        simp [hv]
    | add x y hx hy => rw [map_add, add_smul, ← hx, ← hy]
  have hfinite : ∀ j : ℕ, Module.Finite ℚ
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of PUnit.{1}) j : Type) := by
    intro n
    let _ : ContractibleSpace ↥(TopCat.of PUnit.{1}) :=
      inferInstanceAs (ContractibleSpace PUnit.{1})
    let _ : Module.Finite ℚ ↑(ModuleCat.of ℚ ℚ) := Module.Finite.self ℚ
    have hH : Module.Finite ℚ
        (AlgebraicTopology.Singular.Homology ℚ (TopCat.of PUnit.{1}) n : Type) :=
      ModuleCat.finite_singularHomology_of_contractibleSpace (ModuleCat.of ℚ ℚ)
        (TopCat.of PUnit.{1}) n
    let _ : Module.Finite ℚ
        (AlgebraicTopology.Singular.Homology ℚ (TopCat.of PUnit.{1}) n : Type) := hH
    have hDual : Module.Finite ℚ (Module.Dual ℚ
        (AlgebraicTopology.Singular.Homology ℚ (TopCat.of PUnit.{1}) n : Type)) :=
      inferInstance
    exact (Module.Finite.equiv_iff
      (AlgebraicTopology.Singular.cohomologyEquivDualHomology ℚ (TopCat.of PUnit.{1}) n)).mpr hDual
  let ordinaryCohomologyPunitEval :
      (MvPolynomial Bool ℂ ⊗[ℚ] OrdinaryCohomologyRing PUnit.{1} ℚ) →ₗ[ℚ] MvPolynomial Bool ℂ :=
    (TensorProduct.rid ℚ (MvPolynomial Bool ℂ)).toLinearMap.comp
      (TensorProduct.map LinearMap.id ordinaryCohomologyPunitLinearMap)
  have hevalOne : ∀ p : MvPolynomial Bool ℂ,
      ordinaryCohomologyPunitEval (p ⊗ₜ[ℚ] (1 : OrdinaryCohomologyRing PUnit.{1} ℚ)) = p := by
    intro p
    show (TensorProduct.rid ℚ (MvPolynomial Bool ℂ))
        ((TensorProduct.map LinearMap.id ordinaryCohomologyPunitLinearMap)
          (p ⊗ₜ[ℚ] (1 : OrdinaryCohomologyRing PUnit.{1} ℚ))) = p
    rw [TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply, hlinOne, one_smul]
  have htmul_inj : Function.Injective
      (fun p : MvPolynomial Bool ℂ => p ⊗ₜ[ℚ] (1 : OrdinaryCohomologyRing PUnit.{1} ℚ)) := by
    intro p q h
    dsimp only at h
    have hp := hevalOne p
    rw [h, hevalOne q] at hp
    exact hp.symm
  have htmul_surj : Function.Surjective
      (fun p : MvPolynomial Bool ℂ => p ⊗ₜ[ℚ] (1 : OrdinaryCohomologyRing PUnit.{1} ℚ)) := by
    intro a
    induction a using TensorProduct.inductionOn with
    | tmul p x =>
      refine ⟨ordinaryCohomologyPunitLinearMap x • p, ?_⟩
      show (ordinaryCohomologyPunitLinearMap x • p) ⊗ₜ[ℚ]
          (1 : OrdinaryCohomologyRing PUnit.{1} ℚ) = p ⊗ₜ[ℚ] x
      rw [TensorProduct.smul_tmul, ← hsmulOne x]
    | add x y hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      dsimp only at hp hq
      refine ⟨p + q, ?_⟩
      show (p + q) ⊗ₜ[ℚ] (1 : OrdinaryCohomologyRing PUnit.{1} ℚ) = x + y
      rw [TensorProduct.add_tmul, hp, hq]
  let _ : ∀ j : ℕ, Module.Finite ℚ
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of PUnit.{1}) j : Type) := hfinite
  have htrivial : ∀ (t : Bool → ℂˣ) (y : PUnit.{1}), t • y = y :=
    fun _ _ => Subsingleton.elim _ _
  have hτij := tensorMapC_injective PUnit.{1} htrivial
  have hτsurj := tensorMapC_surjective PUnit.{1} htrivial
  have hcomp : ∀ p : MvPolynomial Bool ℂ,
      trivialTorusBorelTensorMapC PUnit.{1} htrivial
          (p ⊗ₜ[ℚ] (1 : OrdinaryCohomologyRing PUnit.{1} ℚ)) =
        (torusBorelParameterHom Bool PUnit.{1} p).val := by
    intro p
    rw [trivialTorusBorelTensorMapC_tmul, map_one, mul_one]
  have hbij : Function.Bijective (fun p : MvPolynomial Bool ℂ =>
      trivialTorusBorelTensorMapC PUnit.{1} htrivial
        (p ⊗ₜ[ℚ] (1 : OrdinaryCohomologyRing PUnit.{1} ℚ))) :=
    ⟨hτij.comp htmul_inj, fun y => by
      obtain ⟨x, hx⟩ := hτsurj y
      obtain ⟨p, hp⟩ := htmul_surj x
      exact ⟨p, (congrArg (trivialTorusBorelTensorMapC PUnit.{1} htrivial) hp).trans hx⟩⟩
  have hfun : (fun p : MvPolynomial Bool ℂ =>
        trivialTorusBorelTensorMapC PUnit.{1} htrivial
          (p ⊗ₜ[ℚ] (1 : OrdinaryCohomologyRing PUnit.{1} ℚ))) =
      (fun p : MvPolynomial Bool ℂ => (torusBorelParameterHom Bool PUnit.{1} p).val) :=
    funext hcomp
  rw [hfun] at hbij
  exact hbij

end HodgeAtoms
