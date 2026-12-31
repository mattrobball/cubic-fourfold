module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.Algebra.DirectSum.Prod
public import TauCeti.LinearAlgebra.LinearEquiv.Basic

public section

open scoped DirectSum

namespace HodgeAtoms

/-- Graded assembly for the ordinary blowup splitting, without geometry: for
arbitrary graded `R`-modules `X k`, `Z k`, `B k`, degree maps `φ k : X k →ₗ[R] B k`
and shifted center maps `centerDegMap ℓ k : Z k →ₗ[R] B (k + 2(ℓ+1))`, if in
every output degree `t` there is a bijective linear map `F t` on
`X t × (∀ i : {ℓ : Fin (r-1) // 2ℓ+2 ≤ t}, Z (t-2ℓ-2))` given by `φ t` plus the
sum over the active `i` of the transported center maps, then the total shifted
direct-sum map `(⨁ k, X k) × (⨁ ℓ, ⨁ k, Z k) → ⨁ t, B t` is bijective. -/
@[blueprint "ordinary_blowup_graded_assembly"]
theorem ordinaryBlowupGradedAssembly
    {R : Type*} [CommSemiring R] {r : ℕ}
    {X Z B : ℕ → Type*}
    [∀ k, AddCommMonoid (X k)] [∀ k, Module R (X k)]
    [∀ k, AddCommMonoid (Z k)] [∀ k, Module R (Z k)]
    [∀ k, AddCommMonoid (B k)] [∀ k, Module R (B k)]
    (φ : ∀ k, X k →ₗ[R] B k)
    (centerDegMap : ∀ ℓ : Fin (r - 1), ∀ k : ℕ, Z k →ₗ[R] B (k + 2 * (ℓ.val + 1)))
    (hblock : ∀ t : ℕ, ∃ F : (X t × ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (t - 2 * i.val.val - 2)) →ₗ[R] B t,
      Function.Bijective F ∧ ∀ (a : X t)
        (z : ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t}, Z (t - 2 * i.val.val - 2)),
        F (a, z) = φ t a + ∑ i, LinearEquiv.cast (R := R) (M := B)
          (show (t - 2 * i.val.val - 2) + 2 * (i.val.val + 1) = t by
            have _hi := i.property; omega)
          (centerDegMap i.val (t - 2 * i.val.val - 2) (z i))) :
    let φStar : (⨁ k : ℕ, X k) →ₗ[R] (⨁ k : ℕ, B k) := DirectSum.lmap φ
    let centerMap (ℓ : Fin (r - 1)) : (⨁ k : ℕ, Z k) →ₗ[R] (⨁ k : ℕ, B k) :=
      DirectSum.toModule R ℕ (⨁ k : ℕ, B k) fun k =>
        (DirectSum.lof R ℕ (fun m => B m) (k + 2 * (ℓ.val + 1))).comp
          (centerDegMap ℓ k)
    let splittingMap :
        ((⨁ k : ℕ, X k) × (⨁ _ : Fin (r - 1), ⨁ k : ℕ, Z k)) →ₗ[R]
          (⨁ k : ℕ, B k) :=
      φStar.comp (LinearMap.fst R _ _) +
        (DirectSum.toModule R (Fin (r - 1)) (⨁ k : ℕ, B k) centerMap).comp
          (LinearMap.snd R _ _)
    Function.Bijective splittingMap := by
  classical
  choose F hF using hblock
  -- Reindexing `(ℓ, k) ↔ (t, i)` with `t = k + 2(ℓ+1)`.
  let eIdx : (Σ _ℓ : Fin (r - 1), ℕ) ≃
      (Σ t : ℕ, {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t}) :=
    { toFun := fun p => ⟨p.2 + 2 * (p.1.val + 1), ⟨p.1, by omega⟩⟩
      invFun := fun q => ⟨q.2.val, q.1 - 2 * q.2.val.val - 2⟩
      left_inv := by
        rintro ⟨ℓ, k⟩
        simp only [Sigma.mk.inj_iff]
        refine ⟨trivial, ?_⟩
        rw [heq_iff_eq]
        omega
      right_inv := by
        rintro ⟨t, ⟨ℓ, hℓ⟩⟩
        simp only [Sigma.mk.inj_iff]
        have ht : (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t := by omega
        refine ⟨ht, ?_⟩
        rw [Subtype.heq_iff_coe_eq (fun x => by omega)] }
  -- Regroup the center direct sums by output degree.
  let Ec1 : (⨁ _ℓ : Fin (r - 1), ⨁ k : ℕ, Z k) ≃ₗ[R]
      (⨁ p : Σ _ℓ : Fin (r - 1), ℕ, Z p.2) :=
    (DirectSum.sigmaLcurryEquiv (R := R)
      (δ := fun (_ℓ : Fin (r - 1)) (k : ℕ) => Z k)).symm
  let Ec2 : (⨁ p : Σ _ℓ : Fin (r - 1), ℕ, Z p.2) ≃ₗ[R]
      (⨁ q : Σ t : ℕ, {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (q.1 - 2 * q.2.val.val - 2)) :=
    DirectSum.lequivCongrLeft R eIdx
  let Ec3 : (⨁ q : Σ t : ℕ, {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (q.1 - 2 * q.2.val.val - 2)) ≃ₗ[R]
      (⨁ t : ℕ, ⨁ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (t - 2 * i.val.val - 2)) :=
    DirectSum.sigmaLcurryEquiv (R := R)
      (δ := fun (t : ℕ) (i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t}) =>
        Z (t - 2 * i.val.val - 2))
  let Ec4 : (⨁ t : ℕ, ⨁ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (t - 2 * i.val.val - 2)) ≃ₗ[R]
      (⨁ t : ℕ, ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (t - 2 * i.val.val - 2)) :=
    DirectSum.congrLinearEquiv fun t =>
      DirectSum.linearEquivFunOnFintype R _ _
  let Ec : (⨁ _ℓ : Fin (r - 1), ⨁ k : ℕ, Z k) ≃ₗ[R]
      (⨁ t : ℕ, ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (t - 2 * i.val.val - 2)) :=
    Ec1.trans (Ec2.trans (Ec3.trans Ec4))
  -- Pair the `X` part with the regrouped center part, degree by degree.
  let E : ((⨁ k : ℕ, X k) × (⨁ _ℓ : Fin (r - 1), ⨁ k : ℕ, Z k)) ≃ₗ[R]
      (⨁ t : ℕ, X t × ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (t - 2 * i.val.val - 2)) :=
    (LinearEquiv.prodCongr (LinearEquiv.refl R _) Ec).trans
      (DirectSum.prodLinearEquiv R X
        (fun t => ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
          Z (t - 2 * i.val.val - 2))).symm
  let eF : ∀ t : ℕ, (X t × ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (t - 2 * i.val.val - 2)) ≃ₗ[R] B t :=
    fun t => LinearEquiv.ofBijective (F t) (hF t).1
  let Etot : ((⨁ k : ℕ, X k) × (⨁ _ℓ : Fin (r - 1), ⨁ k : ℕ, Z k)) ≃ₗ[R]
      (⨁ t : ℕ, B t) :=
    E.trans (DirectSum.congrLinearEquiv eF)
  intro φStar centerMap splittingMap
  have hinl : ∀ k (a : X k), Etot (DirectSum.lof R ℕ X k a, 0) =
      splittingMap (DirectSum.lof R ℕ X k a, 0) := by
    intro k a
    have hform := (hF k).2 a 0
    simp [Etot, E, Ec, eF, splittingMap, φStar, centerMap]
    rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
    show DirectSum.lof R ℕ B k (F k (a, 0)) = DirectSum.lof R ℕ B k (φ k a)
    rw [hform]
    congr 1
    simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero]
  have hinr : ∀ (ℓ : Fin (r - 1)) (k : ℕ) (z : Z k),
      Etot (0, DirectSum.lof R (Fin (r - 1)) _ ℓ (DirectSum.lof R ℕ Z k z)) =
        splittingMap
          (0, DirectSum.lof R (Fin (r - 1)) _ ℓ (DirectSum.lof R ℕ Z k z)) := by
    intro ℓ k z
    set t := k + 2 * (ℓ.val + 1) with ht
    have hik : (⟨ℓ, k⟩ : Σ _ℓ : Fin (r - 1), ℕ) =
        eIdx.symm ⟨t, ⟨ℓ, by omega⟩⟩ := by
      show (⟨ℓ, k⟩ : Σ _ℓ : Fin (r - 1), ℕ) = ⟨ℓ, t - 2 * ℓ.val - 2⟩
      simp only [Sigma.mk.inj_iff]
      refine ⟨trivial, ?_⟩
      rw [heq_iff_eq]
      omega
    let y : Z (t - 2 * ℓ.val - 2) :=
      cast (congrArg (fun p : Σ _ℓ : Fin (r - 1), ℕ => Z p.2) hik) z
    have step1 :
        (DirectSum.sigmaLcurryEquiv (R := R)
          (δ := fun (_ℓ : Fin (r - 1)) (k : ℕ) => Z k)).symm
            (DirectSum.lof R (Fin (r - 1)) _ ℓ (DirectSum.lof R ℕ Z k z)) =
          DirectSum.lof R (Σ _ℓ : Fin (r - 1), ℕ) (fun p => Z p.2) ⟨ℓ, k⟩ z := by
      simp only [DirectSum.sigmaLcurryEquiv, DirectSum.lof]
      show DFinsupp.sigmaUncurry
          (δ := fun (_ℓ : Fin (r - 1)) (k : ℕ) => Z k)
          ((DFinsupp.lsingle ℓ) ((DFinsupp.lsingle k) z)) =
        (DFinsupp.lsingle (⟨ℓ, k⟩ : Σ _ℓ : Fin (r - 1), ℕ)) z
      simp only [DFinsupp.lsingle_apply]
      rw [DFinsupp.sigmaUncurry_single]
    have step2 :
        DirectSum.lequivCongrLeft R eIdx
            (DirectSum.lof R (Σ _ℓ : Fin (r - 1), ℕ) (fun p => Z p.2) ⟨ℓ, k⟩ z) =
          DirectSum.lof R _ _ ⟨t, ⟨ℓ, by omega⟩⟩ y :=
      DirectSum.lequivCongrLeft_lof (M := fun p : Σ _ℓ : Fin (r - 1), ℕ => Z p.2)
        R hik z y rfl
    have step3 :
        DirectSum.sigmaLcurryEquiv (R := R)
            (δ := fun (t : ℕ) (i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t}) =>
              Z (t - 2 * i.val.val - 2))
            (DirectSum.lof R _ _ ⟨t, ⟨ℓ, by omega⟩⟩ y) =
          DirectSum.lof R ℕ _ t
            (DirectSum.lof R _ _ ⟨ℓ, by omega⟩ y) := by
      simp only [DirectSum.sigmaLcurryEquiv, DirectSum.lof]
      show DFinsupp.sigmaCurry
          (δ := fun (t : ℕ) (i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t}) =>
            Z (t - 2 * i.val.val - 2))
          ((DFinsupp.lsingle
            (⟨t, ⟨ℓ, by omega⟩⟩ : Σ t : ℕ, {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t})) y) =
        (DFinsupp.lsingle t)
          ((DFinsupp.lsingle
            (⟨ℓ, by omega⟩ : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t})) y)
      simp only [DFinsupp.lsingle_apply]
      rw [DFinsupp.sigmaCurry_single]
    have step3' :
        DirectSum.sigmaLcurryEquiv (R := R)
            (δ := fun (t : ℕ) (i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t}) =>
              Z (t - 2 * i.val.val - 2))
            (DirectSum.lof R _
              (fun i : Σ t : ℕ, {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t} =>
                Z (eIdx.symm i).2) ⟨t, ⟨ℓ, by omega⟩⟩ y) =
          DirectSum.lof R ℕ _ t
            (DirectSum.lof R _ _ ⟨ℓ, by omega⟩ y) :=
      step3
    have hcast : ∀ {a : ℕ} (h : k = a) (w : Z k),
        LinearEquiv.cast (R := R) (M := B)
            (show a + 2 * (ℓ.val + 1) = k + 2 * (ℓ.val + 1) by omega)
            (centerDegMap ℓ a (LinearEquiv.cast (R := R) (M := Z) h w)) =
          centerDegMap ℓ k w := by
      intro a h w
      subst h
      simp
    have hEc : Ec (DirectSum.lof R (Fin (r - 1)) _ ℓ (DirectSum.lof R ℕ Z k z)) =
        DirectSum.lof R ℕ _ t
          (Pi.single (⟨ℓ, by omega⟩ : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t}) y) := by
      simp only [Ec, Ec1, Ec2, Ec3, Ec4, LinearEquiv.trans_apply]
      rw [step1, step2, step3', DirectSum.coe_congrLinearEquiv]
      simp
    calc Etot (0, DirectSum.lof R (Fin (r - 1)) _ ℓ (DirectSum.lof R ℕ Z k z))
        = DirectSum.lof R ℕ B t
            (F t (0, Pi.single (⟨ℓ, by omega⟩ :
              {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t}) y)) := by
          simp only [Etot, E, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
            LinearEquiv.refl_apply, hEc, DirectSum.prodLinearEquiv_symm_zero_lof,
            DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof, eF]
          rfl
      _ = DirectSum.lof R ℕ B t (centerDegMap ℓ k z) := by
          congr 1
          rw [(hF t).2]
          simp only [map_zero, zero_add]
          rw [Finset.sum_eq_single
            (⟨ℓ, by omega⟩ : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t})]
          · simp only [Pi.single_eq_same]
            exact hcast (show k = t - 2 * ℓ.val - 2 by omega) z
          · intro i _ hi
            simp only [Pi.single_eq_of_ne hi, map_zero]
          · simp
      _ = splittingMap
            (0, DirectSum.lof R (Fin (r - 1)) _ ℓ (DirectSum.lof R ℕ Z k z)) := by
          simp [splittingMap, φStar, centerMap]
          rfl
  have hEq : Etot.toLinearMap = splittingMap := by
    apply LinearMap.prod_ext
    · refine DirectSum.linearMap_ext (R := R) fun k => ?_
      apply LinearMap.ext fun a => ?_
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearEquiv.coe_toLinearMap]
      exact hinl k a
    · refine DirectSum.linearMap_ext (R := R) fun ℓ => ?_
      refine DirectSum.linearMap_ext (R := R) fun k => ?_
      apply LinearMap.ext fun z => ?_
      simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearEquiv.coe_toLinearMap]
      exact hinr ℓ k z
  rw [← hEq]
  exact Etot.bijective

end HodgeAtoms
