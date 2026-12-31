module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial.kunneth_generator
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.stage_kunneth
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Comp
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Basic
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import SymplecticGeometry.AlgebraicTopology.Singular.Nullhomotopic
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Composition of finite Borel approximation maps of equivariant continuous maps. -/
theorem borelApproximationMap_comp {X Y Z : Type} [TopologicalSpace X]
    [MulAction ℂˣ X] [TopologicalSpace Y] [MulAction ℂˣ Y]
    [TopologicalSpace Z] [MulAction ℂˣ Z]
    (f : C(Y, Z)) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (g : C(X, Y)) (hg : ∀ (t : ℂˣ) (x : X), g (t • x) = t • g x) (k : ℕ) :
    borelApproximationMap g hg k ≫ borelApproximationMap f hf k =
      borelApproximationMap (f.comp g) (fun t x => by simp [hg, hf]) k := by
  ext x
  induction x using TauCeti.BalancedProduct.ind with
  | h e x =>
    show borelApproximationMap f hf k
        (borelApproximationMap g hg k (TauCeti.BalancedProduct.mk ℂˣ e x)) =
      borelApproximationMap (f.comp g) _ k (TauCeti.BalancedProduct.mk ℂˣ e x)
    rw [borelApproximationMap_mk, borelApproximationMap_mk, borelApproximationMap_mk]
    rfl

/-- The Borel approximation map of the identity is the identity. -/
theorem borelApproximationMap_id (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] (k : ℕ) :
    borelApproximationMap (ContinuousMap.id Y) (fun _ _ => rfl) k =
      𝟙 (borelApproximation Y k) := by
  ext x
  induction x using TauCeti.BalancedProduct.ind with
  | h e y =>
    show borelApproximationMap (ContinuousMap.id Y) (fun _ _ => rfl) k
        (TauCeti.BalancedProduct.mk ℂˣ e y) =
      TauCeti.BalancedProduct.mk ℂˣ e y
    exact (borelApproximationMap_mk (ContinuousMap.id Y) (fun _ _ => rfl) k e y).trans rfl

/-- The fibre inclusion followed by the finite-model projection of a trivial action is the
identity. -/
theorem borelFibreInclusion_comp_finiteModelProjection
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (k : ℕ) :
    borelFibreInclusion F k ≫ finiteModelProjection F htriv k = 𝟙 (TopCat.of F) := by
  ext y
  change finiteModelProjection F htriv k (borelFibreInclusion F k y) = y
  rw [borelFibreInclusion_apply, finiteModelProjection_mk]

/-- The fibre inclusion is compatible with the zero-padding inclusion of finite Borel models. -/
theorem borelFibreInclusion_comp_finiteModelInclusion
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (k n : ℕ) (hkn : k ≤ n) :
    borelFibreInclusion F k ≫ finiteModelInclusion F k n hkn = borelFibreInclusion F n := by
  ext y
  change finiteModelInclusion F k n hkn (borelFibreInclusion F k y) =
    borelFibreInclusion F n y
  rw [borelFibreInclusion_apply, borelFibreInclusion_apply, finiteModelInclusion_mk]
  congr 1
  apply Subtype.ext
  funext i
  change Function.ExtendByZero.continuousLinearMap ℂ ℂ
      (Fin.castLE (Nat.add_le_add_right hkn 1))
      (Pi.single 0 (1 : ℂ) : Fin (k + 1) → ℂ) i =
    (Pi.single 0 (1 : ℂ) : Fin (n + 1) → ℂ) i
  rw [Function.ExtendByZero.continuousLinearMap_apply]
  by_cases hi : i.val < k + 1
  · let j : Fin (k + 1) := ⟨i.val, hi⟩
    have hji : Fin.castLE (Nat.add_le_add_right hkn 1) j = i := by
      ext; rfl
    have happly := Function.Injective.extend_apply (Fin.castLE_injective
      (Nat.add_le_add_right hkn 1))
      (Pi.single 0 (1 : ℂ) : Fin (k + 1) → ℂ) 0 j
    have h1 : Function.extend (Fin.castLE (Nat.add_le_add_right hkn 1))
        (Pi.single 0 (1 : ℂ) : Fin (k + 1) → ℂ) 0 i =
        (Pi.single 0 (1 : ℂ) : Fin (k + 1) → ℂ) j := by
      rw [← hji]
      exact happly
    rw [h1]
    show (Pi.single 0 (1 : ℂ) : Fin (k + 1) → ℂ) j =
      (Pi.single 0 (1 : ℂ) : Fin (n + 1) → ℂ) (Fin.castLE
        (Nat.add_le_add_right hkn 1) j)
    rw [Pi.single_apply, Pi.single_apply]
    have hzero_iff : (Fin.castLE (Nat.add_le_add_right hkn 1) j = 0) ↔ (j = 0) := by
      constructor
      · intro h
        ext
        have hc := congrArg Fin.val h
        simpa using hc
      · intro h
        rw [h]
        rfl
    simp [hzero_iff]
  · have hnot : i ∉ Set.range (Fin.castLE (Nat.add_le_add_right hkn 1)) := by
      rintro ⟨j, rfl⟩
      exact hi j.isLt
    rw [Function.extend_apply' _ _ _ hnot]
    have hinot : i ≠ 0 := by
      intro h
      subst h
      exact hi (Nat.succ_pos k)
    simp [Pi.single, hinot]

/-- Pulling a class on the finite Borel model along the fibre inclusion cancels the
finite-model projection of a trivial action. -/
theorem singularCohomologyMap_borelFibreInclusion_finiteModelProjection
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (m q : ℕ)
    (a : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) q).hom
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (finiteModelProjection F htriv m) q).hom a) = a := by
  rw [← TopCat.singularCohomologyMap_comp_apply (borelFibreInclusion F m)
    (finiteModelProjection F htriv m) q a]
  rw [borelFibreInclusion_comp_finiteModelProjection]
  rw [TopCat.singularCohomologyMap_id]
  rfl

/-- The composite of the fibre inclusion with the projective projection is constant. -/
theorem borelFibreInclusion_projectiveProjection_const
    (F : Type) [TopologicalSpace F] [Nonempty F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (s : ℕ) :
    borelFibreInclusion F s ≫ TopCat.ofHom (finiteModelProjectiveProjection F s) =
      TopCat.const (finiteModelProjectiveProjection F s
        (borelFibreInclusion F s (Classical.arbitrary F))) := by
  ext y
  change finiteModelProjectiveProjection F s (borelFibreInclusion F s y) =
    finiteModelProjectiveProjection F s (borelFibreInclusion F s (Classical.arbitrary F))
  rw [borelFibreInclusion_apply, borelFibreInclusion_apply]
  exact finiteModelProjectiveProjection_mk_eq s _ y (Classical.arbitrary F)

/-- The pullback of the weight-one Chern class along the fibre inclusion is zero. -/
theorem borelFibreInclusion_pullback_weightOneChernClass_two_eq_zero
    (F : Type) [TopologicalSpace F] [Nonempty F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (s : ℕ) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (borelFibreInclusion F s) 2).hom
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (finiteModelProjectiveProjection F s)) 2).hom
        (weightOneChernClass s)) = 0 := by
  have hmap := borelFibreInclusion_projectiveProjection_const F htriv s
  have hzero := TopCat.singularCohomologyMap_const_eq_zero
    (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
    (X := TopCat.of (TauCeti.ComplexProjectiveSpace s)) (Y := TopCat.of F)
    (finiteModelProjectiveProjection F s
      (borelFibreInclusion F s (Classical.arbitrary F))) (n := 2) (by norm_num)
  refine (TopCat.singularCohomologyMap_comp_apply (borelFibreInclusion F s)
    (TopCat.ofHom (finiteModelProjectiveProjection F s)) 2
    (weightOneChernClass s)).symm.trans ?_
  rw [hmap]
  rw [hzero]
  simp

/-- Powers of the zero class vanish in positive exponent. -/
theorem singularCohomologyCupPower_zero_val
    (X : TopCat.{u}) {K : Type u} [Field K] (j : ℕ) (hj : j ≠ 0) :
    (singularCohomologyCupPower X (K := K)
      (0 : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2)).val j = 0 := by
  induction j with
  | zero => exact absurd rfl hj
  | succ j ih =>
    rw [singularCohomologyCupPower_succ]
    simp

/-- On a homogeneous class, the constant coefficient in the polynomial presentation is the
pullback along the fibre inclusion. -/
theorem eval_zero_coeff_eq_fibreInclusion
    (F : Type) [TopologicalSpace F] [Nonempty F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (e : Polynomial (OrdinaryCohomologyRing F ℂ) ≃+*
      BorelCohomologyRing F ℂ)
    (he_C : ∀ a, e (Polynomial.C a) = ordinaryToBorelCohomology F htriv a)
    (he_X : e Polynomial.X = borelLambda F ℂ)
    (w : BorelCohomologyRing F ℂ) (m : ℕ)
    (hw : ∀ j, j ≠ m → w j = 0) :
    (e.symm w).coeff 0 =
      DirectSum.of
        (fun d : ℕ => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) d : Type)) m
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) m).hom (w m)) := by
  classical
  let A : ℕ → Type := fun d => (borelCohomology (ModuleCat.of ℂ ℂ) F d : Type)
  let O : ℕ → Type := fun d =>
    ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)
  let J := fun n k => {j : ℕ // j ≤ n ∧ 2 * j ≤ k}
  let G := fun n k (j : J n k) => O (k - 2 * j.1)
  let K := (kunnethMapBijective F htriv ℂ (RingEquiv.refl ℂ)).choose m m
  have hw_eq : w = DirectSum.of A m (w m) := by
    apply DirectSum.ext
    intro d
    by_cases hd : d = m
    · subst hd
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne (β := A) m d (w m) hd]
      exact hw d hd
  have key (y : borelCohomology (ModuleCat.of ℂ ℂ) F m) :
      (e.symm (DirectSum.of A m y)).coeff 0 =
        DirectSum.of O m
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) m).hom y) := by
    obtain ⟨v, rfl⟩ := K.surjective y
    induction v using DirectSum.induction_on with
    | zero =>
      change (e.symm (DirectSum.of A m (K 0))).coeff 0 =
        DirectSum.of O m
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) m).hom (K 0))
      have hK0 : K 0 = (0 : A m) := map_zero K
      have hhom0 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) m).hom (0 : A m) = 0 := map_zero _
      rw [hK0, map_zero (DirectSum.of A m), map_zero (e.symm), hhom0,
        map_zero (DirectSum.of O m)]
      simp
    | add v₁ v₂ h₁ h₂ =>
      change (e.symm (DirectSum.of A m (K (v₁ + v₂)))).coeff 0 =
        DirectSum.of O m
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) m).hom (K (v₁ + v₂)))
      have hKadd : K (v₁ + v₂) = K v₁ + K v₂ := map_add K v₁ v₂
      have hofadd : DirectSum.of A m (K v₁ + K v₂) =
          DirectSum.of A m (K v₁) + DirectSum.of A m (K v₂) := map_add (DirectSum.of A m) _ _
      have hes : e.symm (DirectSum.of A m (K (v₁ + v₂))) =
          e.symm (DirectSum.of A m (K v₁)) + e.symm (DirectSum.of A m (K v₂)) := by
        rw [hKadd, hofadd, map_add e.symm]
      have hsing : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) m).hom (K (v₁ + v₂)) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) m).hom (K v₁) +
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) m).hom (K v₂) := by
        rw [hKadd, map_add]
      rw [hes, Polynomial.coeff_add, hsing, map_add (DirectSum.of O m)]
      rw [h₁, h₂]
    | of j a =>
      rcases j with ⟨jv, hjle, hj2⟩
      let B := borelApproximation F m
      let lambda : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (finiteModelProjectiveProjection F m)) 2).hom
          (weightOneChernClass m)
      let phi : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (m - 2 * jv) :=
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelProjection F htriv m) (m - 2 * jv)).hom a
      let lambdaPower := (singularCohomologyCupPower B (K := ℂ) lambda).val jv
      let expected : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m :=
        B.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (2 * jv) (m - 2 * jv) m (by omega) lambdaPower phi
      have hK_eq : K (DirectSum.of (G m m) ⟨jv, hjle, hj2⟩ a) = expected := by
        apply DirectSum.of_injective (β := A) m
        have hk := kunnethMapBijective_choose_of F htriv m ⟨jv, hjle, hj2⟩ a
        have hp := borelLambda_pow_mul_ordinary F htriv (m - 2 * jv) jv m (by omega) a
        exact hk.trans hp
      have hkgen := kunnethMapBijective_choose_of F htriv m ⟨jv, hjle, hj2⟩ a
      have hsymm : e.symm (DirectSum.of A m
          (K (DirectSum.of (G m m) ⟨jv, hjle, hj2⟩ a))) =
          Polynomial.C (DirectSum.of O (m - 2 * jv) a) * Polynomial.X ^ jv := by
        apply e.injective
        rw [e.apply_symm_apply, map_mul, map_pow, he_C, he_X]
        exact hkgen
      have hcoeff : (e.symm (DirectSum.of A m
            (K (DirectSum.of (G m m) ⟨jv, hjle, hj2⟩ a)))).coeff 0 =
          if jv = 0 then DirectSum.of O (m - 2 * jv) a else 0 := by
        rw [hsymm, Polynomial.coeff_C_mul_X_pow]
        by_cases hj : jv = 0
        · subst jv
          simp
        · simp [hj, Ne.symm hj]
      change (e.symm (DirectSum.of A m
          (K (DirectSum.of (G m m) ⟨jv, hjle, hj2⟩ a)))).coeff 0 =
        DirectSum.of O m
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) m).hom
            (K (DirectSum.of (G m m) ⟨jv, hjle, hj2⟩ a)))
      rw [hcoeff]
      by_cases hj : jv = 0
      · subst jv
        have hfiber : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) m).hom
              (K (DirectSum.of (G m m) ⟨0, hjle, hj2⟩ a)) = a := by
          rw [hK_eq]
          dsimp only [expected, lambdaPower, lambda, phi, B]
          have hpow : (singularCohomologyCupPower (borelApproximation F m) (K := ℂ)
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ)
                (TopCat.ofHom (finiteModelProjectiveProjection F m)) 2).hom
                (weightOneChernClass m))).val 0 =
              (borelApproximation F m).singularCohomologyZeroOne (k := ℂ) := by
            rw [TopCat.singularCohomologyZeroOne_def]
            exact (singularCohomologyCupPower _ _).2.1
          rw [hpow]
          simp only [Nat.mul_zero, Nat.sub_zero]
          let phi' := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (finiteModelProjection F htriv m) m).hom a
          have hunit : ((borelApproximation F m).singularCup ℂ
              (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 0 m m (by omega))
              ((borelApproximation F m).singularCohomologyZeroOne (k := ℂ)) phi' = phi' := by
            have h := TopCat.singularCup_constSingularCocycle_left
              (C := ModuleCat.{0} ℂ) (R := 𝟙_ (ModuleCat.{0} ℂ))
              (S := ModuleCat.of ℂ ℂ) (M := 𝟙_ (ModuleCat.{0} ℂ))
              (N := ModuleCat.of ℂ ℂ) (X := borelApproximation F m) (k := ℂ)
              (u := (λ_ (ModuleCat.of ℂ ℂ)).inv) (μ := (λ_ (ModuleCat.of ℂ ℂ)).hom)
              (e := 𝟙 (𝟙_ (ModuleCat.{0} ℂ))) (η := 𝟙 (𝟙_ (ModuleCat.{0} ℂ)))
              (by rfl) (by simp) (q := m) (Nat.zero_add m) phi'
            simpa only [phi', TopCat.singularCohomologyZeroOne_def] using h
          have hstep := congrArg
            (fun y => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) m) y) hunit
          refine hstep.trans ?_
          simpa only [phi'] using singularCohomologyMap_borelFibreInclusion_finiteModelProjection
            F htriv m m a
        rw [hfiber]
        simp
      · rw [if_neg hj]
        have hfiber0 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) m).hom
              (K (DirectSum.of (G m m) ⟨jv, hjle, hj2⟩ a)) = 0 := by
          rw [hK_eq]
          dsimp only [expected, lambdaPower, lambda, phi, B]
          rw [← TopCat.singularCup_naturality (borelFibreInclusion F m) ℂ
            (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
            (2 * jv) (m - 2 * jv) m (by omega)]
          have hlambda0 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) (2 * jv))
                ((singularCohomologyCupPower (borelApproximation F m) (K := ℂ)
                  ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                    (M := ModuleCat.of ℂ ℂ)
                    (TopCat.ofHom (finiteModelProjectiveProjection F m)) 2).hom
                    (weightOneChernClass m))).val jv) = 0 := by
            change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) (2 * jv)).hom
                ((singularCohomologyCupPower (borelApproximation F m) (K := ℂ)
                  ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                    (M := ModuleCat.of ℂ ℂ)
                    (TopCat.ofHom (finiteModelProjectiveProjection F m)) 2).hom
                    (weightOneChernClass m))).val jv) = 0
            rw [cupPower_map (borelFibreInclusion F m)]
            have hpull : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) 2).hom
                ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                  (M := ModuleCat.of ℂ ℂ)
                  (TopCat.ofHom (finiteModelProjectiveProjection F m)) 2).hom
                  (weightOneChernClass m)) = 0 :=
              borelFibreInclusion_pullback_weightOneChernClass_two_eq_zero F htriv m
            rw [hpull]
            exact singularCohomologyCupPower_zero_val (TopCat.of F) jv hj
          have hstep := congrArg
            (fun x => ((TopCat.of F).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
              (λ_ (ModuleCat.of ℂ ℂ)).hom (2 * jv) (m - 2 * jv) m (by omega)) x
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F m) (m - 2 * jv))
                ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                  (M := ModuleCat.of ℂ ℂ) (finiteModelProjection F htriv m) (m - 2 * jv)).hom a)))
            hlambda0
          refine hstep.trans ?_
          simp
        rw [hfiber0]
        simp
  rw [hw_eq]
  simpa using key (w m)



section StageGeometry

open Manifold Bundle
open scoped Manifold ContDiff Topology

/-- The affine chart section `(w, y) ↦ [i.insertNth 1 w, y]` of a finite Borel model. -/
noncomputable def affineSection (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) :
    ↥(borelApproximation Y s) :=
  let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
  TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
    ⟨v, by
      change v ≠ 0
      intro h
      have hz := congrFun h i
      simp [v] at hz⟩ p.2

/-- The affine chart section `affineSection Y s i` is injective. -/
theorem affineSection_injective (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) :
    Function.Injective (affineSection Y s i) := by
  intro p q h
  obtain ⟨w1, y1⟩ := p
  obtain ⟨w2, y2⟩ := q
  let v1 : Fin (s + 1) → ℂ := i.insertNth 1 w1
  let v2 : Fin (s + 1) → ℂ := i.insertNth 1 w2
  have hv1 : v1 ≠ 0 := by
    intro h0
    have hz := congrFun h0 i
    simp [v1] at hz
  have hv2 : v2 ≠ 0 := by
    intro h0
    have hz := congrFun h0 i
    simp [v2] at hz
  change TauCeti.BalancedProduct.mk ℂˣ
      (E := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) ⟨v1, hv1⟩ y1 =
    TauCeti.BalancedProduct.mk ℂˣ
      (E := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) ⟨v2, hv2⟩ y2 at h
  obtain ⟨g, hgvec, hgy⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp h
  have hcoord := congrFun (congrArg Subtype.val hgvec) i
  simp [v1, v2, Fin.insertNth_apply_same] at hcoord
  have hgc : (g : ℂ) = 1 := by
    simpa [Units.smul_def, smul_eq_mul] using hcoord
  have hg : g = 1 := Units.ext (by simpa using hgc)
  subst hg
  have hvec : v2 = v1 := by
    have h := congrArg Subtype.val hgvec
    change (1 : ℂˣ) • v2 = v1 at h
    simpa using h
  have hw : w2 = w1 := by
    funext j
    have hc := congrFun hvec (i.succAbove j)
    simpa [v1, v2, Fin.insertNth_apply_succAbove] using hc
  have hy : y2 = y1 := by simpa using hgy
  rw [hw, hy]

/-- The fibre inclusion of a compact complex manifold into its `s`-th finite Borel
model is a holomorphic smooth embedding for the stage complex chart structure. -/
theorem borelFibreInclusion_isSmoothEmbedding_stage
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    {d : ℕ} [ChartedSpace (Fin d → ℂ) F] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F]
    (hF : BorelStageComplexManifolds F d) (s : ℕ) :
    letI := (hF s).choose_spec.choose_spec.choose
    letI := (hF s).choose_spec.choose_spec.choose_spec.1
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + s) → ℂ) ω
      (borelFibreInclusion F s) := by
  letI := (hF s).choose
  letI := (hF s).choose_spec.choose
  letI := (hF s).choose_spec.choose_spec.choose
  letI := (hF s).choose_spec.choose_spec.choose_spec.1
  have htriv := (hF s).choose_spec.choose_spec.choose_spec.2
  let g0 : F → (Fin s → ℂ) × F := fun y => (0, y)
  have hg0 : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ)
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) ω g0 := by
    have hc : extChartAt 𝓘(ℂ, Fin s → ℂ) (0 : Fin s → ℂ) (0 : Fin s → ℂ) = 0 := by
      rw [extChartAt_self_apply]
      rfl
    simpa [g0] using
      TauCeti.isSmoothEmbedding_prodMkRight_of_extChartAt_eq_zero
        (I := 𝓘(ℂ, Fin d → ℂ)) (J := 𝓘(ℂ, Fin s → ℂ))
        (c := (0 : Fin s → ℂ)) hc
  have haff : Manifold.IsSmoothEmbedding
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin (d + s) → ℂ) ω
      (affineSection F s 0) := by
    refine IsLocalDiffeomorph.isSmoothEmbedding (htriv 0) ?_ (affineSection_injective F s 0)
    simp
  have hcomp := haff.comp_of_boundaryless hg0 (by simp : (1 : WithTop ℕ∞) ≤ ω)
  have heq : ((affineSection F s 0) ∘ g0) =
      (borelFibreInclusion F s : F → ↥(borelApproximation F s)) := by
    funext y
    rw [borelFibreInclusion_apply]
    let v0 : Fin (s + 1) → ℂ := (0 : Fin (s + 1)).insertNth 1 (0 : Fin s → ℂ)
    have hv0 : v0 ≠ 0 := by
      intro h0
      have hz := congrFun h0 0
      simp [v0] at hz
    change TauCeti.BalancedProduct.mk ℂˣ
      (E := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) ⟨v0, hv0⟩ y =
      TauCeti.BalancedProduct.mk ℂˣ
        (E := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
        ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (s + 1) → ℂ); simp⟩ y
    have hvec : (⟨v0, hv0⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) =
        ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (s + 1) → ℂ); simp⟩ := by
      apply Subtype.ext
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [v0, Fin.insertNth_apply_same]
      · intro k
        simp [v0, Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero k))]
    rw [hvec]
  rwa [heq] at hcomp

/-- Linear-algebra criterion for transversality of a square with retractions of both
embeddings and a map commuting with the retractions. -/
theorem hnormal_of_retractions_linear
    {P D X Y : Type*} [AddCommGroup P] [Module ℂ P]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (A : P →ₗ[ℂ] D) (B : P →ₗ[ℂ] X) (J : D →ₗ[ℂ] Y) (F : X →ₗ[ℂ] Y)
    (RX : X →ₗ[ℂ] P) (RD : Y →ₗ[ℂ] D)
    (hFB : ∀ p, F (B p) = J (A p))
    (hRXB : ∀ p, RX (B p) = p)
    (hRDJ : ∀ d, RD (J d) = d)
    (hRDF : ∀ x, RD (F x) = A (RX x))
    (hFinj : Function.Injective F)
    (hfin : Module.finrank ℂ (X ⧸ LinearMap.range B) =
      Module.finrank ℂ (Y ⧸ LinearMap.range J)) :
    ∃ hcarry : LinearMap.range B ≤ (LinearMap.range J).comap F,
      Function.Bijective ((LinearMap.range B).mapQ (LinearMap.range J) F hcarry) := by
  have hpre : ∀ x : X, F x ∈ LinearMap.range J → x ∈ LinearMap.range B := by
    intro x hx
    obtain ⟨d, hd⟩ := hx
    have hRD : RD (F x) = d := by
      rw [← hd, hRDJ d]
    have hA : A (RX x) = d := by
      rw [← hRD, hRDF x]
    have hFx : F x = F (B (RX x)) := by
      calc F x = J d := hd.symm
        _ = J (A (RX x)) := by rw [hA]
        _ = F (B (RX x)) := (hFB (RX x)).symm
    refine ⟨RX x, ?_⟩
    exact (hFinj hFx).symm
  have hcarry : LinearMap.range B ≤ (LinearMap.range J).comap F := by
    rintro _ ⟨p, rfl⟩
    exact ⟨A p, (hFB p).symm⟩
  have hmk : ∀ x : X,
      ((LinearMap.range B).mapQ (LinearMap.range J) F hcarry)
        (Submodule.Quotient.mk x) = Submodule.Quotient.mk (F x) :=
    fun x => Submodule.mapQ_apply _ _ _ x
  have hinj : Function.Injective
      ((LinearMap.range B).mapQ (LinearMap.range J) F hcarry) := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range B) t
    rw [hmk, Submodule.Quotient.mk_eq_zero] at ht
    rw [Submodule.Quotient.mk_eq_zero]
    exact hpre x ht
  have hsurj : Function.Surjective
      ((LinearMap.range B).mapQ (LinearMap.range J) F hcarry) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  exact ⟨hcarry, hinj, hsurj⟩

end StageGeometry

end HodgeAtoms
