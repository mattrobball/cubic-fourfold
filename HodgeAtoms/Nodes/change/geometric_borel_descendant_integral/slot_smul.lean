module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison_unique
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_lambda.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_add
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_smul.scalar
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.lambda_mul
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.projective_restriction
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.stage_kunneth

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- The inverse cohomology comparison coming from `betti_hc_cochain_comparison` agrees with
`cohomologyModelInvFun`. -/
theorem cohomologyModelInvFun_eq_comparison (X : TopCat.{0}) (q : ℕ) :
    (HomologicalComplex.homologyMap ((betti_hc_cochain_comparison ℂ).choose X).inv q).hom =
      cohomologyModelInvFun ℂ X q := by
  have hc : (betti_hc_cochain_comparison ℂ).choose X = bettiHcCochainIso ℂ X :=
    betti_hc_cochain_comparison_unique ℂ X _ ((betti_hc_cochain_comparison ℂ).choose_spec.1 X)
  rw [hc]
  rfl

/-- `cohomologyModelInvFun` is natural with respect to continuous maps. -/
theorem cohomologyModelInvFun_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ)
    (x : AlgebraicTopology.Singular.Cohomology ℂ Y q) :
    cohomologyModelInvFun ℂ X q (AlgebraicTopology.Singular.cohomologyMap ℂ q f x) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        f q).hom (cohomologyModelInvFun ℂ Y q x) := by
  have hc : ∀ Z : TopCat.{0}, (betti_hc_cochain_comparison ℂ).choose Z = bettiHcCochainIso ℂ Z :=
    fun Z => betti_hc_cochain_comparison_unique ℂ Z _
      ((betti_hc_cochain_comparison ℂ).choose_spec.1 Z)
  have hnat := congrArg (fun φ => φ (cohomologyModelInvFun ℂ Y q x))
    (((betti_hc_cochain_comparison ℂ).choose_spec.2.2.2.2 q).1 f)
  dsimp only [Iso.refl_trans, LinearMap.comp_apply] at hnat
  simp only [hc] at hnat
  change AlgebraicTopology.Singular.cohomologyMap ℂ q f
        (cohomologyModelFun ℂ Y q (cohomologyModelInvFun ℂ Y q x)) =
      cohomologyModelFun ℂ X q
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q).map
          (Opposite.op f)).hom (cohomologyModelInvFun ℂ Y q x)) at hnat
  rw [cohomologyModelFun_invFun ℂ Y q x] at hnat
  have h2 := congrArg (cohomologyModelInvFun ℂ X q) hnat
  have h3 := h2.trans (cohomologyModelInvFun_fun ℂ X q
    (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q).map
      f.op).hom (cohomologyModelInvFun ℂ Y q x)))
  rw [TauCeti.singularCohomologyFunctor_map, Quiver.Hom.unop_op] at h3
  exact h3

/-- Component `q` of `cohomologyInvTotal x` is `cohomologyModelInvFun ℂ B q (x q)`. -/
theorem cohomologyInvTotal_apply {B : TopCat.{0}}
    (x : DirectSum ℕ (fun j => ↥(AlgebraicTopology.Singular.Cohomology ℂ B j))) (q : ℕ) :
    (cohomologyInvTotal x) q = cohomologyModelInvFun ℂ B q (x q) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j y =>
    rw [cohomologyInvTotal_of]
    by_cases h : j = q
    · subst h
      simp only [DirectSum.of_eq_same]
    · have hne : q ≠ j := Ne.symm h
      rw [DirectSum.of_eq_of_ne (β := Hβ : B) j q _ hne,
        DirectSum.of_eq_of_ne (β := fun j => ↥(AlgebraicTopology.Singular.Cohomology ℂ B j))
          j q y hne, map_zero]
  | add x y hx hy =>
    simp only [map_add, DirectSum.add_apply, hx, hy]

/-- `cupL l x` vanishes in degrees strictly below `2`. -/
theorem cupL_apply_lt_two {B : TopCat.{0}}
    (l : (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) B 2 : Type))
    (x : DirectSum ℕ (fun j => ↥(AlgebraicTopology.Singular.Cohomology ℂ B j)))
    {q : ℕ} (hq : q < 2) :
    (cupL l x) q = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j y =>
    rw [cupL_of]
    exact DirectSum.of_eq_of_ne (j + 2) q _ (by omega)
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, hx, hy, add_zero]

/-- In degree `2 + m`, `cupL l x` is the cup product of `l` with the degree-`m` inverse comparison
of `x m`. -/
theorem cupL_apply_two_add {B : TopCat.{0}}
    (l : (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) B 2 : Type))
    (x : DirectSum ℕ (fun j => ↥(AlgebraicTopology.Singular.Cohomology ℂ B j))) (m : ℕ) :
    (cupL l x) (2 + m) =
      B.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 2 m (2 + m) rfl
        l (cohomologyModelInvFun ℂ B m (x m)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add, map_add]
  | of j y =>
    rw [cupL_of]
    by_cases hjm : j = m
    · subst hjm
      have hcomm : j + 2 = 2 + j := by omega
      have hcast : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h1 : j + 2 = n₁) (h2 : j + 2 = n₂)
          (a : (Hβ : B) j) (b : (Hβ : B) 2),
          hn ▸ (B.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
            j 2 n₁ h1 a b) =
          B.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
            j 2 n₂ h2 a b := by
        intro n₁ n₂ hn
        subst hn
        intro _ _ _ _
        rfl
      rw [← directSum_of_cast hcomm, DirectSum.of_eq_same, DirectSum.of_eq_same,
        hcast hcomm (by omega) hcomm]
      have hμ : (β_ (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ (ModuleCat.{0} ℂ))).hom ≫
          (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom = (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom := by
        rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id,
          Category.comp_id]
      have hc := TopCat.singularCup_gradedComm_tensorUnit (C := ModuleCat.{0} ℂ)
        B ℂ hμ (p := 2) (q := j) (n := 2 + j) rfl l (cohomologyModelInvFun ℂ B j y)
      rw [(show (-1 : ℤ) ^ (2 * j) = 1 from (show Even (2 * j) from ⟨j, by omega⟩).neg_one_pow),
        one_zsmul] at hc
      exact hc
    · have hne : m ≠ j := Ne.symm hjm
      rw [DirectSum.of_eq_of_ne (β := Hβ : B) (j + 2) (2 + m) _ (by omega),
        DirectSum.of_eq_of_ne (β := fun j => ↥(AlgebraicTopology.Singular.Cohomology ℂ B j))
          j m y hne, map_zero, map_zero]

/-- Multiplication by `borelLambda Z ℂ` vanishes in degrees strictly below `2`. -/
theorem borelLambda_mul_apply_lt_two
    (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (x : BorelCohomologyRing Z ℂ) {q : ℕ} (hq : q < 2) :
    (borelLambda Z ℂ * x) q = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [mul_add, DirectSum.add_apply, hx, hy, add_zero]
  | of j y =>
    rw [← of_borelLambda_two Z ℂ, DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_ne (2 + j) q _ (by omega)

/-- The degree-`2 + m` component of `borelLambda Z ℂ * x` depends only on the degree-`m`
component of `x`. -/
theorem borelLambda_mul_apply_two_add
    (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (x : BorelCohomologyRing Z ℂ) (m : ℕ) :
    (borelLambda Z ℂ * x) (2 + m) =
      (borelLambda Z ℂ * DirectSum.of (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Z j)) m (x m))
        (2 + m) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [mul_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add, mul_add,
      DirectSum.add_apply]
  | of j y =>
    by_cases hjm : j = m
    · subst hjm
      rw [DirectSum.of_eq_same]
    · have hne : m ≠ j := Ne.symm hjm
      rw [DirectSum.of_eq_of_ne (β := fun k => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Z k))
          j m y hne, map_zero, mul_zero, DirectSum.zero_apply,
        ← of_borelLambda_two Z ℂ, DirectSum.of_mul_of,
        DirectSum.of_eq_of_ne (β := fun k => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Z k))
          (2 + j) (2 + m) _ (by omega)]

/-- Same-stage uniqueness of the finite Borel descendant coefficients for `v` yields
multiplication by `Polynomial.X` on slot `i` for `IsGeometricBorelDescendantValue`. -/
theorem geometricBorelDescendantValue_smul_X_of_stage_unique
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) (v : Fin n → H)
      (a : Fin n → ℕ) (i : Fin n) (p : Polynomial ℂ),
      (∀ (s : ℕ)
        (stage₁ stage₂ : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s
          (2 * s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)),
        (∀ c : representedStableMapNumericalFiber Y d,
          IsGeometricStableMapBorelStage Y n c.val.2 s (stage₁.reindex (fun _ : PUnit.{1} => c))) →
        (∀ c : representedStableMapNumericalFiber Y d,
          IsGeometricStableMapBorelStage Y n c.val.2 s (stage₂.reindex (fun _ : PUnit.{1} => c))) →
        finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
            (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
            (mem_representedStableMapNumericalFiber Y d) stage₁
            (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) a =
          finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
            (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
            (mem_representedStableMapNumericalFiber Y d) stage₂
            (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) a) →
      IsGeometricBorelDescendantValue Y n d v a p →
      IsGeometricBorelDescendantValue Y n d
        (Function.update v i ((Polynomial.X : Polynomial ℂ) • v i)) a
        (Polynomial.X * p) := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro n d v a i p hv_uniq hp
  let v' : Fin n → H := Function.update v i ((Polynomial.X : Polynomial ℂ) • v i)
  have hX_smul : (Polynomial.X : Polynomial ℂ) • v i =
      borelLambda (ComplexPoint Y.over) ℂ * v i := by
    change (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ) Polynomial.X) *
      v i = _
    rw [Polynomial.aeval_X]
  have hgamma (s : ℕ) : (fun j => borelStageRestriction (ComplexPoint Y.over) s (v' j)) =
      Function.update (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) i
        (borelStageRestriction (ComplexPoint Y.over) s (borelLambda (ComplexPoint Y.over) ℂ) *
          borelStageRestriction (ComplexPoint Y.over) s (v i)) := by
    funext j
    by_cases hji : j = i
    · subst hji
      simp only [v', Function.update_self, hX_smul]
      exact borelStageRestriction_mul (ComplexPoint Y.over) s _ _
    · simp only [v', Function.update_of_ne hji]
  let lamB : ∀ s : ℕ, (Hβ : borelApproximation PUnit s) 2 := fun s =>
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (finiteModelProjectiveProjection PUnit s)) 2).hom (weightOneChernClass s)
  have hlamB_pull : ∀ {s t : ℕ} (hst : s ≤ t),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion PUnit s t hst) 2).hom (lamB t) = lamB s := by
    intro s t hst
    calc (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (finiteModelInclusion PUnit s t hst) 2).hom (lamB t)
        = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (finiteModelInclusion PUnit s t hst ≫
              TopCat.ofHom (finiteModelProjectiveProjection PUnit t)) 2).hom
            (weightOneChernClass t) :=
          pull_comp (finiteModelInclusion PUnit s t hst)
            (TopCat.ofHom (finiteModelProjectiveProjection PUnit t)) 2 (weightOneChernClass t)
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (finiteModelProjectiveProjection PUnit s) ≫
              TopCat.ofHom (cpIncl hst)) 2).hom (weightOneChernClass t) :=
          congrArg (fun φ => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) φ 2).hom (weightOneChernClass t))
            (finiteModelInclusion_proj hst)
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (finiteModelProjectiveProjection PUnit s)) 2).hom
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (cpIncl hst)) 2).hom (weightOneChernClass t)) :=
          (pull_comp (TopCat.ofHom (finiteModelProjectiveProjection PUnit s))
            (TopCat.ofHom (cpIncl hst)) 2 (weightOneChernClass t)).symm
      _ = lamB s := by
          dsimp only [lamB]
          rw [weightOneChernClass_cpIncl hst]
  let insertionAt : ∀ s, DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) j)) →ₗ[ℂ]
      DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s) :=
    fun s => DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s))
      fun j => (DirectSum.lof ℂ ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s) j).comp
        (if h : s ≤ j then
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
            (finiteModelInclusion (ComplexPoint Y.over) s j h).op).hom
        else
          let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
          (LinearEquiv.ofBijective
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              (finiteModelInclusion (ComplexPoint Y.over) j s hj).op).hom
            (finiteBorelCohomologyStability (ComplexPoint Y.over) j s j hj (by omega))).symm.toLinearMap)
  have hat (ins : Fin n → H) (s : ℕ) :
      (fun j => insertionAt s (ins j)) =
        (fun j => borelStageRestriction (ComplexPoint Y.over) s (ins j)) := by
    funext j
    exact congrArg (fun f => f (ins j))
      ((atStage_eq_atStageMap (ComplexPoint Y.over) s).trans
        (atStageMap_eq_borelStageRestriction (ComplexPoint Y.over) s))
  let coeff (ins : Fin n → H) (s : ℕ)
      (stage : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)) :
      DirectSum ℕ (fun j => ↥(Cohomology ℂ (borelApproximation PUnit s) j)) :=
    finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
      (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
      (mem_representedStableMapNumericalFiber Y d) stage
      (fun j => borelStageRestriction (ComplexPoint Y.over) s (ins j)) a
  have hslot (s : ℕ)
      (stage : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (mark : ∀ c : representedStableMapNumericalFiber Y d,
        IsGeometricStableMapBorelStage Y n c.val.2 s (stage.reindex (fun _ : PUnit.{1} => c))) :
      cohomologyInvTotal (coeff v' s stage) = cupL (lamB s) (coeff v s stage) := by
    dsimp only [coeff]
    rw [hgamma s]
    exact finiteBorelDescendantCoefficient_slot_lambda Y n d s stage mark
      (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) i a
  have hcoeff_lt (s : ℕ)
      (stage : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (mark : ∀ c : representedStableMapNumericalFiber Y d,
        IsGeometricStableMapBorelStage Y n c.val.2 s (stage.reindex (fun _ : PUnit.{1} => c)))
      {q : ℕ} (hq : q < 2) :
      cohomologyModelInvFun ℂ (borelApproximation PUnit s) q (coeff v' s stage q) = 0 := by
    rw [← cohomologyInvTotal_apply, hslot s stage mark, cupL_apply_lt_two _ _ hq]
  have hcoeff_two_add (s : ℕ)
      (stage : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (mark : ∀ c : representedStableMapNumericalFiber Y d,
        IsGeometricStableMapBorelStage Y n c.val.2 s (stage.reindex (fun _ : PUnit.{1} => c)))
      (m : ℕ) :
      cohomologyModelInvFun ℂ (borelApproximation PUnit s) (2 + m) (coeff v' s stage (2 + m)) =
        (borelApproximation PUnit s).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (λ_ (ModuleCat.of ℂ ℂ)).hom 2 m (2 + m) rfl (lamB s)
          (cohomologyModelInvFun ℂ (borelApproximation PUnit s) m (coeff v s stage m)) := by
    rw [← cohomologyInvTotal_apply, hslot s stage mark, cupL_apply_two_add]
  have hinj : ∀ {s q : ℕ}
      {x y : Cohomology ℂ (borelApproximation PUnit s) q},
      cohomologyModelInvFun ℂ (borelApproximation PUnit s) q x =
        cohomologyModelInvFun ℂ (borelApproximation PUnit s) q y → x = y := by
    intro s q x y hxy
    have h := congrArg (cohomologyModelFun ℂ (borelApproximation PUnit s) q) hxy
    rwa [cohomologyModelFun_invFun, cohomologyModelFun_invFun] at h
  have hcompat : ∀ (stages : ∀ s, FiniteBorelDescendantStage
        (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (mark : ∀ s (c : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n c.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => c))),
      (fun {P Q : Prop} (_ : P → Q → _) => Q)
        (representedBorelDescendantAssembly Y n d stages v a
          (stableMapBorelDescendantDegreeBound Y n d (fun j => (v j).support) a)) →
      (fun {P Q : Prop} (_ : P → Q → _) => Q)
        (representedBorelDescendantAssembly Y n d stages v' a
          (stableMapBorelDescendantDegreeBound Y n d (fun j => (v' j).support) a)) := by
    intro stages mark cv s t q hst hq
    change cohomologyMap ℂ q (finiteModelInclusion PUnit s t hst)
        ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages t)
          (fun j => insertionAt t (v' j)) a) q) =
      (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (stages s)
        (fun j => insertionAt s (v' j)) a) q
    rw [hat v' t, hat v' s]
    apply hinj
    rw [cohomologyModelInvFun_naturality]
    by_cases hq2 : q < 2
    · change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion PUnit s t hst) q).hom
          (cohomologyModelInvFun ℂ (borelApproximation PUnit t) q (coeff v' t (stages t) q)) =
        cohomologyModelInvFun ℂ (borelApproximation PUnit s) q (coeff v' s (stages s) q)
      rw [hcoeff_lt t (stages t) (mark t) hq2, hcoeff_lt s (stages s) (mark s) hq2, map_zero]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = 2 + m := ⟨q - 2, by omega⟩
      change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion PUnit s t hst) (2 + m)).hom
          (cohomologyModelInvFun ℂ (borelApproximation PUnit t) (2 + m)
            (coeff v' t (stages t) (2 + m))) =
        cohomologyModelInvFun ℂ (borelApproximation PUnit s) (2 + m)
          (coeff v' s (stages s) (2 + m))
      rw [hcoeff_two_add t (stages t) (mark t) m, hcoeff_two_add s (stages s) (mark s) m]
      rw [← singularCup_naturality_hom (finiteModelInclusion PUnit s t hst) 2 m (lamB t)
        (cohomologyModelInvFun ℂ (borelApproximation PUnit t) m (coeff v t (stages t) m))]
      rw [hlamB_pull hst, ← cohomologyModelInvFun_naturality]
      have hcv_m := cv s t m hst (by omega)
      change cohomologyMap ℂ m (finiteModelInclusion PUnit s t hst)
          ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
            (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
            (mem_representedStableMapNumericalFiber Y d) (stages t)
            (fun j => insertionAt t (v j)) a) m) =
        (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages s)
          (fun j => insertionAt s (v j)) a) m at hcv_m
      rw [hat v t, hat v s] at hcv_m
      exact congrArg (fun z => (borelApproximation PUnit s).singularCup ℂ
        (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 2 m (2 + m) rfl (lamB s)
        (cohomologyModelInvFun ℂ (borelApproximation PUnit s) m z)) hcv_m
  have hint_mul : ∀ (stages : ∀ s, FiniteBorelDescendantStage
        (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (mark : ∀ s (c : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n c.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => c)))
      (cv : (fun {P Q : Prop} (_ : P → Q → _) => Q)
        (representedBorelDescendantAssembly Y n d stages v a
          (stableMapBorelDescendantDegreeBound Y n d (fun j => (v j).support) a)))
      (cv' : (fun {P Q : Prop} (_ : P → Q → _) => Q)
        (representedBorelDescendantAssembly Y n d stages v' a
          (stableMapBorelDescendantDegreeBound Y n d (fun j => (v' j).support) a))),
      geometricBorelDescendantIntegral Y n d v' a stages mark cv' =
        borelLambda PUnit ℂ * geometricBorelDescendantIntegral Y n d v a stages mark cv := by
    intro stages mark cv cv'
    apply DirectSum.ext
    intro q
    by_cases hq2 : q < 2
    · rw [borelLambda_mul_apply_lt_two PUnit _ hq2]
      rw [geometricBorelDescendantIntegral_component Y n d v' a stages mark cv' q]
      rw [cohomologyModelInvFun_eq_comparison]
      exact hcoeff_lt q (stages q) (mark q) hq2
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = 2 + m := ⟨q - 2, by omega⟩
      rw [borelLambda_mul_apply_two_add PUnit _ m]
      have hb : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion PUnit m (2 + m) (by omega)) m).hom
            (cohomologyModelInvFun ℂ (borelApproximation PUnit (2 + m)) m
              (coeff v (2 + m) (stages (2 + m)) m)) =
          (geometricBorelDescendantIntegral Y n d v a stages mark cv) m := by
        rw [← cohomologyModelInvFun_naturality]
        rw [geometricBorelDescendantIntegral_component Y n d v a stages mark cv m]
        rw [cohomologyModelInvFun_eq_comparison]
        have hcv_m := cv m (2 + m) m (by omega) (by omega)
        change cohomologyMap ℂ m (finiteModelInclusion PUnit m (2 + m) (by omega))
            ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
              (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
              (mem_representedStableMapNumericalFiber Y d) (stages (2 + m))
              (fun j => insertionAt (2 + m) (v j)) a) m) =
          (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
            (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
            (mem_representedStableMapNumericalFiber Y d) (stages m)
            (fun j => insertionAt m (v j)) a) m at hcv_m
        rw [hat v (2 + m), hat v m] at hcv_m
        exact congrArg (cohomologyModelInvFun ℂ (borelApproximation PUnit m) m) hcv_m
      have hmul_eq := borelLambda_mul_of (Z := PUnit) m
        ((geometricBorelDescendantIntegral Y n d v a stages mark cv) m)
        (cohomologyModelInvFun ℂ (borelApproximation PUnit (2 + m)) m
          (coeff v (2 + m) (stages (2 + m)) m)) hb
      have hmul_at : (borelLambda PUnit ℂ *
          DirectSum.of (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) m
            ((geometricBorelDescendantIntegral Y n d v a stages mark cv) m)) (2 + m) =
        (borelApproximation PUnit (2 + m)).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (λ_ (ModuleCat.of ℂ ℂ)).hom 2 m (2 + m) rfl (lamB (2 + m))
          (cohomologyModelInvFun ℂ (borelApproximation PUnit (2 + m)) m
            (coeff v (2 + m) (stages (2 + m)) m)) := by
        refine (congrArg (fun f : BorelCohomologyRing PUnit ℂ => f (2 + m)) hmul_eq).trans ?_
        exact @DirectSum.of_eq_same ℕ _ _ _ (2 + m) _
      rw [hmul_at]
      rw [geometricBorelDescendantIntegral_component Y n d v' a stages mark cv' (2 + m)]
      rw [cohomologyModelInvFun_eq_comparison]
      exact hcoeff_two_add (2 + m) (stages (2 + m)) (mark (2 + m)) m
  have hval_X : Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.X * p) =
      borelLambda PUnit ℂ * Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) p := by
    rw [map_mul, Polynomial.aeval_X]
  obtain ⟨⟨stages₀, mark₀, cv₀, hval₀⟩, hp_all⟩ := hp
  have hcv : ∀ (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s
        (2 * s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (mark : ∀ s (c : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n c.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => c))),
      (fun {P Q : Prop} (_ : P → Q → _) => Q)
        (representedBorelDescendantAssembly Y n d stages v a
          (stableMapBorelDescendantDegreeBound Y n d (fun j => (v j).support) a)) := by
    intro stages mark s t r hst hr
    have hs := congrArg (fun z => z r) (hv_uniq s (stages s) (stages₀ s) (mark s) (mark₀ s))
    have ht := congrArg (fun z => z r) (hv_uniq t (stages t) (stages₀ t) (mark t) (mark₀ t))
    have h1 := cv₀ s t r hst hr
    change cohomologyMap ℂ r (finiteModelInclusion PUnit s t hst)
        ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages t)
          (fun j => insertionAt t (v j)) a) r) =
      (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (stages s)
        (fun j => insertionAt s (v j)) a) r
    change cohomologyMap ℂ r (finiteModelInclusion PUnit s t hst)
        ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages₀ t)
          (fun j => insertionAt t (v j)) a) r) =
      (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (stages₀ s)
        (fun j => insertionAt s (v j)) a) r at h1
    rw [hat v t, hat v s] at h1 ⊢
    rw [ht, hs]
    exact h1
  constructor
  · refine ⟨stages₀, mark₀, hcompat stages₀ mark₀ cv₀, ?_⟩
    rw [hval_X, hval₀, hint_mul stages₀ mark₀ cv₀ (hcompat stages₀ mark₀ cv₀)]
  · intro stages mark cv'
    rw [hval_X, hp_all stages mark (hcv stages mark), hint_mul stages mark (hcv stages mark) cv']

/-- Same-stage uniqueness of the finite Borel descendant coefficients yields `ℂ[λ]`-homogeneity
in one insertion slot for `IsGeometricBorelDescendantValue`. -/
theorem geometricBorelDescendantValue_smul_of_stage_unique
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) (v : Fin n → H)
      (a : Fin n → ℕ) (i : Fin n) (r p : Polynomial ℂ),
      (∀ (s : ℕ)
        (stage₁ stage₂ : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s
          (2 * s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)),
        (∀ c : representedStableMapNumericalFiber Y d,
          IsGeometricStableMapBorelStage Y n c.val.2 s (stage₁.reindex (fun _ : PUnit.{1} => c))) →
        (∀ c : representedStableMapNumericalFiber Y d,
          IsGeometricStableMapBorelStage Y n c.val.2 s (stage₂.reindex (fun _ : PUnit.{1} => c))) →
        ∀ (gamma : Fin n → DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s)),
          finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
              (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
              (mem_representedStableMapNumericalFiber Y d) stage₁ gamma a =
            finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
              (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
              (mem_representedStableMapNumericalFiber Y d) stage₂ gamma a) →
      IsGeometricBorelDescendantValue Y n d v a p →
      IsGeometricBorelDescendantValue Y n d (Function.update v i (r • v i)) a (r * p) := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro n d v a i r p hU hp
  induction r using Polynomial.induction_on with
  | C c =>
    exact geometricBorelDescendantValue_smul_scalar Y n d v a i c p hp
  | add r₁ r₂ hr₁ hr₂ =>
    let v₁ : Fin n → H := Function.update v i (r₁ • v i)
    let v₂ : Fin n → H := Function.update v i (r₂ • v i)
    have hupd : Function.update v i ((r₁ + r₂) • v i) = Function.update v₁ i (v₁ i + v₂ i) := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp only [v₁, v₂, Function.update_self, add_smul]
      · simp only [v₁, Function.update_of_ne hji]
    have hv₂ : ∀ j, j ≠ i → v₂ j = v₁ j := by
      intro j hji
      simp only [v₁, v₂, Function.update_of_ne hji]
    rw [hupd, add_mul]
    exact geometricBorelDescendantValue_add_of_stage_unique Y n d v₁ v₂ a i (r₁ * p) (r₂ * p)
      (fun s stage₁ stage₂ h₁ h₂ => hU s stage₁ stage₂ h₁ h₂ _)
      (fun s stage₁ stage₂ h₁ h₂ => hU s stage₁ stage₂ h₁ h₂ _)
      hr₁ hr₂ hv₂
  | monomial k c ih =>
    let q : Polynomial ℂ := Polynomial.C c * Polynomial.X ^ k
    have hpoly : Polynomial.C c * Polynomial.X ^ (k + 1) = Polynomial.X * q := by
      dsimp only [q]
      rw [pow_succ]
      ring
    have hupd : Function.update v i ((Polynomial.X * q) • v i) =
        Function.update (Function.update v i (q • v i)) i
          ((Polynomial.X : Polynomial ℂ) • Function.update v i (q • v i) i) := by
      rw [Function.update_self, ← mul_smul, Function.update_idem]
    rw [hpoly, hupd, mul_assoc]
    exact geometricBorelDescendantValue_smul_X_of_stage_unique Y n d
      (Function.update v i (q • v i)) a i (q * p)
      (fun s stage₁ stage₂ h₁ h₂ => hU s stage₁ stage₂ h₁ h₂ _) ih

end HodgeAtoms
