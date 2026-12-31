module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_borel_point_weight_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_borel_trivial_action_product
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Product
public import Mathlib.Analysis.CStarAlgebra.Classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.RingTheory.GradedAlgebra.FiniteType
public import TauCeti.Topology.Algebra.Module.FiniteDimension

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

/-! For a trivial action, the finite Borel model is identified with
`ℙⁿ × F`. This theorem states the canonical degree-`k` Künneth map on the
actual quotient, using pullback along its two projections and powers of the
specified weight-one first Chern class. It also states naturality for the
zero-padding inclusions of finite Borel models.

The ring equivalence `e` allows the complex coefficients to live in the
universe of `F` (take `A = ULift ℂ`). The simplex evaluation identity
specifies the pullback of the fixed weight-one class with these coefficients. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective"]
theorem kunnethMapBijective (F : Type u) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (A : Type u) [CommRing A] (e : ℂ ≃+* A) :
    let R := ModuleCat.of A A
    let C := ModuleCat.of ℂ ℂ
    let M := borelApproximation F
    let P := fun n ↦ TopCat.of (TauCeti.ComplexProjectiveSpace n)
    let H := fun (X : TopCat.{u}) k ↦ X.singularCohomology R A R k
    let J := fun n k ↦ {j : ℕ // j ≤ n ∧ 2 * j ≤ k}
    let G := fun n k (j : J n k) ↦ (H (TopCat.of F) (k - 2 * j.1) : Type u)
    ∃ (K : (n k : ℕ) → DirectSum (J n k) (G n k) ≃ₗ[A] H (M n) k)
      (lambdaM : ∀ n, H (M n) 2),
      (∀ (n : ℕ) (φ : ((P n).singularCochainComplex C ℂ C).cycles 2),
        ((P n).singularCochainComplex C ℂ C).homologyπ 2 φ = weightOneChernClass n →
        ∃ ψ : ((M n).singularCochainComplex R A R).cycles 2,
          ((M n).singularCochainComplex R A R).homologyπ 2 ψ = lambdaM n ∧
          ∀ σ : (TopCat.toSSet.obj (M n)) _⦋2⦌,
            let s := (M n).toSSetObjEquiv (.op (SimplexCategory.mk 2)) σ
            let τ := ((P n).toSSetObjEquiv (.op (SimplexCategory.mk 2))).symm
              ((finiteModelProjectiveProjection F n).comp s)
            TauCeti.cochainValuesEquiv A R (TopCat.toSSet.obj (M n)) 2
                (((M n).singularCochainComplex R A R).iCycles 2 ψ) σ =
              e (TauCeti.cochainValuesEquiv ℂ C (TopCat.toSSet.obj (P n)) 2
                (((P n).singularCochainComplex C ℂ C).iCycles 2 φ) τ)) ∧
      (∀ (n k : ℕ) (j : J n k) (a : G n k j),
        K n k (DirectSum.of (G n k) j a) =
          (M n).singularCup A (λ_ R).inv (λ_ R).hom (k - 2 * j.1) (2 * j.1) k (by omega)
            (TopCat.singularCohomologyMap (finiteModelProjection F htriv n)
              (k - 2 * j.1) a)
            (Nat.rec
              (((M n).singularCochainComplex R A R).homologyπ 0
                ((M n).constSingularCocycle A (𝟙 R)))
              (fun r previous ↦ (M n).singularCup A (λ_ R).inv (λ_ R).hom
                (2 * r) 2 (2 * (r + 1)) (by omega) previous (lambdaM n)) j.1)) ∧
      (∀ (n m : ℕ) (hnm : n ≤ m) (k : ℕ) (a : DirectSum (J m k) (G m k)),
        TopCat.singularCohomologyMap (finiteModelInclusion F n m hnm) k (K m k a) =
        K n k (DirectSum.toModule A (J m k) (DirectSum (J n k) (G n k))
          (fun j ↦ if hj : j.1 ≤ n then
            DirectSum.lof A (J n k) (G n k) ⟨j.1, ⟨hj, j.2.2⟩⟩
          else 0) a)) := by
  classical
  intro R C M P H J G
  let B := borelApproximation (PUnit.{u + 1})
  let p := finiteModelProjection F htriv
  let pull {X Y : TopCat.{u}} (f : X ⟶ Y) (d : ℕ) : H Y d ⟶ H X d :=
    TopCat.singularCohomologyMap f d
  obtain ⟨q, hProduct, hProjection, hpIncl, hqIncl⟩ :=
    finiteBorelTrivialActionProduct F htriv
  obtain ⟨lambdaB, hRep, hLambda, hProj, hFin, hBasis, hZero⟩ :=
    finiteBorelPointWeightBasis A e
  let lambdaM (n : ℕ) : H (M n) 2 := pull (q n) 2 (lambdaB n)
  let pow (X : TopCat.{u}) (b : H X 2) (j : ℕ) : H X (2 * j) :=
    Nat.rec ((X.singularCochainComplex R A R).homologyπ 0 (X.constSingularCocycle A (𝟙 R)))
      (fun r previous ↦ X.singularCup A (λ_ R).inv (λ_ R).hom
        (2 * r) 2 (2 * (r + 1)) (by omega) previous b) j
  let power (n : ℕ) (j : ℕ) : H (M n) (2 * j) := pow (M n) (lambdaM n) j
  have pull_pow {X Y : TopCat.{u}} (f : X ⟶ Y) (b : H Y 2) (j : ℕ) :
      pull f (2 * j) (pow Y b j) = pow X (pull f 2 b) j := by
    induction j with
    | zero => exact TopCat.singularCohomologyMap_homologyπ_constSingularCocycle f A (𝟙 R)
    | succ j ih =>
      change pull f _ (Y.singularCup A (λ_ R).inv (λ_ R).hom
        (2 * j) 2 (2 * (j + 1)) (by omega) (pow Y b j) b) =
        X.singularCup A (λ_ R).inv (λ_ R).hom
          (2 * j) 2 (2 * (j + 1)) (by omega) (pow X (pull f 2 b) j) (pull f 2 b)
      exact (TopCat.singularCup_naturality f A (λ_ R).inv (λ_ R).hom
        (2 * j) 2 (2 * (j + 1)) (by omega) (pow Y b j) b).symm.trans
          (congrArg (fun c ↦ X.singularCup A (λ_ R).inv (λ_ R).hom
            (2 * j) 2 (2 * (j + 1)) (by omega) c (pull f 2 b)) ih)
  let generator (n k : ℕ) (j : J n k) : G n k j →ₗ[A] H (M n) k :=
    ((M n).singularCup A (λ_ R).inv (λ_ R).hom
      (k - 2 * j.1) (2 * j.1) k (by have := j.2.2; omega)).flip (power n j.1) ∘ₗ
      (pull (p n) (k - 2 * j.1)).hom
  let L (n k : ℕ) := DirectSum.toModule A (J n k) (H (M n) k) (generator n k)
  have hBij (n k : ℕ) : Function.Bijective (L n k) := by
    let I : ℕ → Type := fun d ↦ {j : ℕ // j ≤ n ∧ 2 * j = d}
    let b (d : ℕ) (i : I d) : H (B n) d := i.2.2 ▸ pow (B n) (lambdaB n) i.1
    let c (d : ℕ) (i : I d) : H (M n) d := pull (q n) d (b d i)
    let E := CartesianMonoidalCategory.lift (p n) (q n)
    let _ : IsIso E := hProduct n
    let _ : ∀ d, Projective (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{u} A) d).obj R).obj (B n)) := hProj n
    have hb : ∀ d ≤ k, LinearIndependent A (b d) ∧
        ⊤ ≤ Submodule.span A (Set.range (b d)) := fun d _ ↦ hBasis n d
    have hprod := TopCat.lerayHirsch_fst_bijective (TopCat.of F) b hb
      (fun d _ ↦ hFin n d)
    have hLH : Function.Bijective (TopCat.lerayHirsch (p n) k c) := by
      refine (TopCat.lerayHirsch_bijective_iff_of_isIso E (𝟙 (TopCat.of F)) ?_ ?_).2 hprod
      · rw [Category.comp_id, CartesianMonoidalCategory.lift_fst]
      · intro d _ i
        change pull E d (pull (SemiCartesianMonoidalCategory.snd (TopCat.of F) (B n)) d
          (b d i)) = pull (q n) d (b d i)
        change TopCat.singularCohomologyMap E d
          (TopCat.singularCohomologyMap (SemiCartesianMonoidalCategory.snd (TopCat.of F) (B n))
            d (b d i)) = _
        rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
          CartesianMonoidalCategory.lift_snd]
    let S := Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = k}, I pq.val.1
    let σ : J n k ≃ S :=
      { toFun := fun j ↦ ⟨⟨(2 * j.1, k - 2 * j.1), by have := j.2.2; simp only; omega⟩,
          ⟨j.1, j.2.1, rfl⟩⟩
        invFun := fun s ↦ ⟨s.2.1, s.2.2.1, by
          have h₁ := s.1.2
          have h₂ := s.2.2.2
          omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := by
          rintro ⟨⟨⟨d, r⟩, h⟩, ⟨j, hj, hd⟩⟩
          have hd' : 2 * j = d := hd
          subst d
          obtain rfl : r = k - 2 * j := by simp only at h; omega
          rfl }
    let summand (s : S) := (H (TopCat.of F) s.1.val.2 : Type u)
    let index := DirectSum.lequivCongrLeft A (M := summand) σ.symm
    have hIndex (j : J n k) (a : G n k j) :
        index.symm (DirectSum.lof A (J n k) (G n k) j a) =
          DirectSum.lof A S summand (σ j) a := by
      exact DirectSum.lequivCongrLeft_symm_lof A (M := summand) (h := σ.symm) (k := j) (x := a)
    have hL : L n k = (TopCat.lerayHirsch (p n) k c).comp index.symm.toLinearMap := by
      apply DirectSum.linearMap_ext
      intro j
      apply LinearMap.ext
      intro a
      change L n k (DirectSum.lof A (J n k) (G n k) j a) =
        TopCat.lerayHirsch (p n) k c
          (index.symm (DirectSum.lof A (J n k) (G n k) j a))
      rw [hIndex]
      refine (DirectSum.toModule_lof A (φ := generator n k) j a).trans ?_
      have hdegrees : 2 * j.1 + (k - 2 * j.1) = k := by have := j.2.2; omega
      refine Eq.trans ?_ (TopCat.lerayHirsch_lof (p n) k c (2 * j.1) (k - 2 * j.1)
        hdegrees ⟨j.1, j.2.1, rfl⟩ a).symm
      change _ = (M n).singularCup A (λ_ R).inv (λ_ R).hom
        (k - 2 * j.1) (2 * j.1) k (by have := j.2.2; omega)
        (pull (p n) (k - 2 * j.1) a) (pull (q n) (2 * j.1) (pow (B n) (lambdaB n) j.1))
      rw [pull_pow]; rfl
    rw [hL]
    exact hLH.comp index.symm.bijective
  refine ⟨fun n k ↦ LinearEquiv.ofBijective (L n k) (hBij n k), lambdaM, ?_, ?_, ?_⟩
  · intro n φ hφ
    obtain ⟨ψ, hψ, hValues⟩ := hRep n φ hφ
    let qC := TopCat.singularCochainComplexMap (R := R) (k := A) (M := R) (q n)
    refine ⟨HomologicalComplex.cyclesMap qC 2 ψ, ?_, ?_⟩
    · change _ = HomologicalComplex.homologyMap qC 2 (lambdaB n)
      rw [← hψ, ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyπ_naturality]
      rfl
    · intro s
      let t := (TopCat.toSSet.map (q n)).app (.op (SimplexCategory.mk 2)) s
      have hcochain :
          ((M n).singularCochainComplex R A R).iCycles 2
              (HomologicalComplex.cyclesMap qC 2 ψ) =
            (qC.f 2) (((B n).singularCochainComplex R A R).iCycles 2 ψ) := by
        rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i]
        rfl
      rw [hcochain]
      dsimp only [qC]
      erw [TopCat.singularCochainComplexMap_f_apply,
        TauCeti.cochainValuesEquiv_chainComplexMap]
      have ht := hValues t
      dsimp only at ht ⊢
      rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ← ContinuousMap.comp_assoc,
        hProjection n] at ht
      exact ht
  · intro n k j a
    change L n k (DirectSum.lof A (J n k) (G n k) j a) = generator n k j a
    exact DirectSum.toModule_lof A (φ := generator n k) j a
  · intro n m hnm k a
    let f := finiteModelInclusion F n m hnm
    have hClass : pull f 2 (lambdaM m) = lambdaM n := by
      change TopCat.singularCohomologyMap f 2
          (TopCat.singularCohomologyMap (q m) 2 (lambdaB m)) =
        TopCat.singularCohomologyMap (q n) 2 (lambdaB n)
      rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hqIncl n m hnm,
        TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hLambda n m hnm]
    have hPow (j : ℕ) : pull f (2 * j) (power m j) = power n j := by
      change pull f (2 * j) (pow (M m) (lambdaM m) j) = pow (M n) (lambdaM n) j
      rw [pull_pow, hClass]
    have hPowerZero (j : ℕ) (hj : n < j) : power n j = 0 := by
      change pow (M n) (pull (q n) 2 (lambdaB n)) j = 0
      rw [← pull_pow, show pow (B n) (lambdaB n) j = 0 from hZero n j hj]
      exact (pull (q n) (2 * j)).hom.map_zero
    have hp (r : ℕ) (x : H (TopCat.of F) r) : pull f r (pull (p m) r x) = pull (p n) r x := by
      change TopCat.singularCohomologyMap f r (TopCat.singularCohomologyMap (p m) r x) =
        TopCat.singularCohomologyMap (p n) r x
      rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hpIncl n m hnm]
    let truncateSummand (j : J m k) : G m k j →ₗ[A] DirectSum (J n k) (G n k) :=
      if hj : j.1 ≤ n then DirectSum.lof A (J n k) (G n k) ⟨j.1, hj, j.2.2⟩ else 0
    let truncate := DirectSum.toModule A (J m k) (DirectSum (J n k) (G n k)) truncateSummand
    have hCup (j : J m k) (x : G m k j) : pull f k (generator m k j x) =
        (M n).singularCup A (λ_ R).inv (λ_ R).hom (k - 2 * j.1) (2 * j.1) k
          (by have := j.2.2; omega) (pull (p n) (k - 2 * j.1) x) (power n j.1) := by
      have hdeg : (k - 2 * j.1) + (2 * j.1) = k := by have := j.2.2; omega
      exact (TopCat.singularCup_naturality f A (λ_ R).inv (λ_ R).hom
        (k - 2 * j.1) (2 * j.1) k hdeg (pull (p m) (k - 2 * j.1) x) (power m j.1)).symm.trans
        (congrArg₂ (fun b c ↦ (M n).singularCup A (λ_ R).inv (λ_ R).hom
          (k - 2 * j.1) (2 * j.1) k hdeg b c) (hp (k - 2 * j.1) x) (hPow j.1))
    have h : (pull f k).hom.comp (L m k) = (L n k).comp truncate := by
      apply DirectSum.linearMap_ext
      intro j
      apply LinearMap.ext
      intro x
      change pull f k (L m k (DirectSum.lof A (J m k) (G m k) j x)) =
        L n k (truncate (DirectSum.lof A (J m k) (G m k) j x))
      rw [show L m k (DirectSum.lof A (J m k) (G m k) j x) = generator m k j x
        from DirectSum.toModule_lof A (φ := generator m k) j x, hCup j x]
      rw [DirectSum.toModule_lof A (φ := truncateSummand) j x]
      dsimp only [truncateSummand]
      by_cases hj : j.1 ≤ n
      · rw [dite_eq_left hj]
        exact (DirectSum.toModule_lof A (φ := generator n k) ⟨j.1, hj, j.2.2⟩ x).symm
      · rw [dite_eq_right hj, LinearMap.zero_apply, (L n k).map_zero, hPowerZero j.1 (by omega), map_zero]
    exact DFunLike.congr_fun h a

end HodgeAtoms

end
