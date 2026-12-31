module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.etale_completion
import Hironaka.Algebra.RegularSmooth.Stalk
import Hironaka.Scheme.IdealSheaf.Derivative.Pullback
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Oka.RingTheory.AdicCompletion.Algebra
import StacksFrontier.RingTheory.AdicCompletion.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

noncomputable section

universe u

/-- The `(X)`-adic completion of `K[X]_{(X)}` is isomorphic as a `K`-algebra to `K[[X]]`. -/
private lemma polynomial_adicCompletion_algEquiv_powerSeries (K : Type u) [Field K] :
    let m : Ideal (Polynomial K) := Ideal.span {Polynomial.X}
    haveI : m.IsPrime := by
      have hker : RingHom.ker (Polynomial.evalRingHom (0 : K)) = m := by
        ext p
        rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
          Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      rw [← hker]
      exact (RingHom.ker_isMaximal_of_surjective _ fun c => ⟨Polynomial.C c, by simp⟩).isPrime
    Nonempty
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m)) (Localization.AtPrime m)
        ≃ₐ[K] PowerSeries K) := by
  intro m
  have hm_ker : RingHom.ker (Polynomial.evalRingHom (0 : K)) = m := by
    ext p
    rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
      Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  have hmMax : m.IsMaximal := by
    rw [← hm_ker]
    exact RingHom.ker_isMaximal_of_surjective _ fun c => ⟨Polynomial.C c, by simp⟩
  -- Part 1: `AdicCompletion (maximalIdeal (Localization.AtPrime m)) (Localization.AtPrime m)
  --         ≃ₐ[K] AdicCompletion m (Polynomial K)`.
  let A := Polynomial K
  let S := Localization.AtPrime m
  have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing (S := S) m
  let eN (n : ℕ) : (A ⧸ m ^ n) ≃ₐ[A] S ⧸ IsLocalRing.maximalIdeal S ^ n :=
    IsLocalization.AtPrime.equivQuotMaximalIdealPow m S n
  let fS (n : ℕ) : AdicCompletion (IsLocalRing.maximalIdeal S) S →+* A ⧸ m ^ n :=
    (eN n).symm.toRingHom.comp
      (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) n).toRingHom
  have hfS : ∀ {i j : ℕ} (hij : i ≤ j),
      (Ideal.Quotient.factorPow m hij).comp (fS j) = fS i := by
    intro i j hij
    ext x
    apply (eN i).injective
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective
      ((eN j).symm (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) j x))
    have hj : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) j x =
        Ideal.Quotient.mk _ (algebraMap A S q) := by
      rw [← IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk m S j q, hq]
      exact ((eN j).apply_symm_apply _).symm
    have hi : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) i x =
        Ideal.Quotient.mk _ (algebraMap A S q) := by
      rw [← Stacks.AdicCompletion.factorPow_evalₐ (IsLocalRing.maximalIdeal S) hij x, hj]
      rfl
    have hgoal : (eN i) (Ideal.Quotient.factorPow m hij
        ((eN j).symm (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) j x))) =
        (eN i) ((eN i).symm (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) i x)) := by
      rw [← hq, Ideal.Quotient.factor_mk,
        IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk,
        AlgEquiv.apply_symm_apply, hi]
    simpa [fS] using hgoal
  let fA (n : ℕ) : AdicCompletion m A →+* S ⧸ IsLocalRing.maximalIdeal S ^ n :=
    (eN n).toRingHom.comp (AdicCompletion.evalₐ m n).toRingHom
  have hfA : ∀ {i j : ℕ} (hij : i ≤ j),
      (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal S) hij).comp (fA j) = fA i := by
    intro i j hij
    ext x
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ m j x)
    have hi : AdicCompletion.evalₐ m i x = Ideal.Quotient.mk (m ^ i) q := by
      rw [← Stacks.AdicCompletion.factorPow_evalₐ m hij x, ← hq]
      exact Ideal.Quotient.factor_mk _ q
    simp only [fA, RingHom.comp_apply]
    change Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal S) hij
        ((eN j) (AdicCompletion.evalₐ m j x)) = (eN i) (AdicCompletion.evalₐ m i x)
    rw [← hq, hi]
    rfl
  let toAhom : AdicCompletion (IsLocalRing.maximalIdeal S) S →+* AdicCompletion m A :=
    AdicCompletion.liftRingHom m fS hfS
  let toLochom : AdicCompletion m A →+* AdicCompletion (IsLocalRing.maximalIdeal S) S :=
    AdicCompletion.liftRingHom (IsLocalRing.maximalIdeal S) fA hfA
  have hAS : toLochom.comp toAhom = RingHom.id _ := by
    refine RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    dsimp only [toLochom]
    rw [AdicCompletion.evalₐ_liftRingHom]
    simp only [fA, RingHom.comp_apply]
    change (eN n) (AdicCompletion.evalₐ m n (AdicCompletion.liftRingHom m fS hfS x)) =
      AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) n x
    rw [AdicCompletion.evalₐ_liftRingHom]
    simp only [fS, RingHom.comp_apply]
    change (eN n) ((eN n).symm (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) n x)) = _
    rw [AlgEquiv.apply_symm_apply]
  have hSA : toAhom.comp toLochom = RingHom.id _ := by
    refine RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    dsimp only [toAhom]
    rw [AdicCompletion.evalₐ_liftRingHom]
    simp only [fS, RingHom.comp_apply]
    change (eN n).symm (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) n
        (AdicCompletion.liftRingHom (IsLocalRing.maximalIdeal S) fA hfA x)) =
      AdicCompletion.evalₐ m n x
    rw [AdicCompletion.evalₐ_liftRingHom]
    simp only [fA, RingHom.comp_apply]
    change (eN n).symm ((eN n) (AdicCompletion.evalₐ m n x)) = _
    rw [AlgEquiv.symm_apply_apply]
  let eRing : AdicCompletion (IsLocalRing.maximalIdeal S) S ≃+* AdicCompletion m A :=
    RingEquiv.ofRingHom toAhom toLochom hSA hAS
  have hcomm : ∀ k : K, eRing (algebraMap K _ k) = algebraMap K _ k := by
    intro k
    refine AdicCompletion.ext_evalₐ fun n => ?_
    rw [show (eRing : _ → _) (algebraMap K _ k) = toAhom (algebraMap K _ k) from rfl]
    dsimp only [toAhom]
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.algebraMap_apply,
      AdicCompletion.algebraMap_apply]
    simp only [fS, RingHom.comp_apply]
    change (eN n).symm (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) n
        (AdicCompletion.of (IsLocalRing.maximalIdeal S) S (algebraMap K S k))) =
      Ideal.Quotient.mk _ (algebraMap K A k)
    apply (eN n).injective
    rw [AlgEquiv.apply_symm_apply, AdicCompletion.evalₐ_of,
      IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk,
      IsScalarTower.algebraMap_apply K A S]
  let e₁ : AdicCompletion (IsLocalRing.maximalIdeal S) S ≃ₐ[K] AdicCompletion m A :=
    AlgEquiv.ofCommutes (e := eRing) hcomm
  -- Part 2: `AdicCompletion m (Polynomial K) ≃ₐ[K] PowerSeries K`.
  let J : Ideal (PowerSeries K) := Ideal.span {PowerSeries.X}
  have hm_pow (n : ℕ) : m ^ n = Ideal.span {Polynomial.X ^ n} := by
    simp [m, Ideal.span_singleton_pow]
  have hJ_pow (n : ℕ) : J ^ n = Ideal.span {PowerSeries.X ^ n} := by
    simp [J, Ideal.span_singleton_pow]
  have mem_m_pow (n : ℕ) (p : Polynomial K) : p ∈ m ^ n ↔ ∀ k < n, p.coeff k = 0 := by
    rw [hm_pow n, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  have mem_J_pow (n : ℕ) (φ : PowerSeries K) : φ ∈ J ^ n ↔ ∀ k < n, PowerSeries.coeff k φ = 0 := by
    rw [hJ_pow n, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  let coeAlg : Polynomial K →ₐ[K] PowerSeries K :=
    Polynomial.coeToPowerSeries.algHom K
  let fwd (n : ℕ) : (A ⧸ m ^ n) →ₐ[K] (PowerSeries K ⧸ J ^ n) :=
    Ideal.Quotient.liftₐ (m ^ n) ((Ideal.Quotient.mkₐ K (J ^ n)).comp coeAlg) fun p hp => by
      change Ideal.Quotient.mk (J ^ n) (p : PowerSeries K) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_J_pow]
      intro k hk
      rw [Polynomial.coeff_coe]
      exact (mem_m_pow n p).mp hp k hk
  let truncHom (n : ℕ) : PowerSeries K →ₐ[K] (A ⧸ m ^ n) :=
    { toFun := fun φ => Ideal.Quotient.mk (m ^ n) (PowerSeries.trunc n φ)
      map_one' := by
        rw [← map_one (Ideal.Quotient.mk (m ^ n)), Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_m_pow]
        intro k hk
        simp [PowerSeries.coeff_trunc, hk, PowerSeries.coeff_one, Polynomial.coeff_one]
      map_mul' := fun φ ψ => by
        rw [← map_mul (Ideal.Quotient.mk (m ^ n)), Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_m_pow]
        intro k hk
        rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hk,
          PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc φ ψ hk,
          ← Polynomial.coe_mul, Polynomial.coeff_coe, sub_self]
      map_zero' := by simp
      map_add' := fun φ ψ => by simp [map_add]
      commutes' := fun c => by
        change Ideal.Quotient.mk (m ^ n) (PowerSeries.trunc n (PowerSeries.C c)) =
          Ideal.Quotient.mk (m ^ n) (Polynomial.C c)
        rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_m_pow]
        intro k hk
        simp [PowerSeries.coeff_trunc, hk, PowerSeries.coeff_C, Polynomial.coeff_C] }
  let bwd (n : ℕ) : (PowerSeries K ⧸ J ^ n) →ₐ[K] (A ⧸ m ^ n) :=
    Ideal.Quotient.liftₐ (J ^ n) (truncHom n) fun φ hφ => by
      change Ideal.Quotient.mk (m ^ n) (PowerSeries.trunc n φ) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_m_pow]
      intro k hk
      rw [PowerSeries.coeff_trunc, ite_eq_left hk]
      exact (mem_J_pow n φ).mp hφ k hk
  have hcomp_fb (n : ℕ) : (fwd n).comp (bwd n) = AlgHom.id K (PowerSeries K ⧸ J ^ n) := by
    ext z
    obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk (J ^ n) (PowerSeries.trunc n φ : PowerSeries K) =
      Ideal.Quotient.mk (J ^ n) φ
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_J_pow]
    intro k hk
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hk, sub_self]
  have hcomp_bf (n : ℕ) : (bwd n).comp (fwd n) = AlgHom.id K (A ⧸ m ^ n) := by
    ext z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk (m ^ n) (PowerSeries.trunc n (p : PowerSeries K)) =
      Ideal.Quotient.mk (m ^ n) p
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_m_pow]
    intro k hk
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hk, Polynomial.coeff_coe, sub_self]
  let e (n : ℕ) : (A ⧸ m ^ n) ≃ₐ[K] (PowerSeries K ⧸ J ^ n) :=
    AlgEquiv.ofAlgHom (fwd n) (bwd n) (hcomp_fb n) (hcomp_bf n)
  have he : ∀ {a b : ℕ} (hab : a ≤ b),
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hab)).comp (e b).toAlgHom =
        (e a).toAlgHom.comp (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hab)) := by
    intro a b hab
    ext z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  let e₂ : AdicCompletion m A ≃ₐ[K] PowerSeries K :=
    AdicCompletion.equivOfQuotientEquiv (A := K) m J e he
  exact ⟨e₁.trans e₂⟩

/-- The maximal-ideal-adic completion of a local `K`-algebra `R` that is `K`-algebra-equivalent
to the localization of `K[X]` at `(X)` is `K[[t]]`, by transporting the completion across the
equivalence and composing with `polynomial_adicCompletion_algEquiv_powerSeries`. -/
theorem adicCompletion_maximalIdeal_algEquiv_powerSeries_of_algEquiv (K : Type u) [Field K]
    {R : Type u} [CommRing R] [Algebra K R] [IsLocalRing R]
    (m : Ideal (Polynomial K)) [m.IsPrime] (hm : m = Ideal.span {Polynomial.X})
    (e : R ≃ₐ[K] Localization.AtPrime m) :
    Nonempty (AdicCompletion (IsLocalRing.maximalIdeal R) R ≃ₐ[K] PowerSeries K) := by
  subst hm
  haveI : IsLocalRing (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal (Polynomial K))) :=
    IsLocalization.AtPrime.isLocalRing
      (S := Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal (Polynomial K)))
      (Ideal.span {Polynomial.X} : Ideal (Polynomial K))
  have hmap : IsLocalRing.maximalIdeal
        (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal (Polynomial K))) =
      (IsLocalRing.maximalIdeal R).map
        (e : R →+* Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal (Polynomial K))) :=
    (IsLocalRing.map_ringEquiv_maximalIdeal e.toRingEquiv).symm
  obtain ⟨e₁⟩ := Stacks.AdicCompletion.nonempty_algEquiv_of_algEquiv e
    (IsLocalRing.maximalIdeal R)
    (IsLocalRing.maximalIdeal
      (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal (Polynomial K)))) hmap
  obtain ⟨e₂⟩ := polynomial_adicCompletion_algEquiv_powerSeries K
  exact ⟨e₁.trans e₂⟩

/-- Étale morphism from an open neighborhood of a rational point on a smooth 1-dimensional
scheme over a field to `Spec K[X]`, sending the rational point to the origin `(X)`. -/
private lemma exists_etale_to_polynomial_origin {Y : Scheme.{u}} (K : Type u) [Field K]
    (πY : Y ⟶ Spec (CommRingCat.of K))
    (q : Spec (CommRingCat.of K) ⟶ Y) (hq : q ≫ πY = 𝟙 _)
    (x : Spec (CommRingCat.of K))
    (V : Y.Opens) (hx : q.base x ∈ V)
    (hV : SmoothOfRelativeDimension 1 (V.ι ≫ πY)) :
    ∃ (W : Scheme.{u}) (ιW : W ⟶ Y) (_ : IsOpenImmersion ιW)
      (y₁ : Spec (CommRingCat.of K) ⟶ W)
      (π : W ⟶ Spec (CommRingCat.of (Polynomial K))),
      Etale π ∧
      y₁ ≫ ιW = q ∧
      π ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = ιW ≫ πY ∧
      y₁ ≫ π = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) := by
  obtain ⟨U, _, hxU, g, hg, hgf⟩ :=
    SmoothOfRelativeDimension.exists_etale_affineSpace (V.ι ≫ πY) 1 ⟨q.base x, hx⟩
  let ιW : U.toScheme ⟶ Y := U.ι ≫ V.ι
  have : IsOpenImmersion ιW := inferInstance
  have hq_range : Set.range q ⊆ Set.range ιW := by
    rintro _ ⟨z, rfl⟩
    have hzx : z = x := Subsingleton.elim z x
    rw [hzx]
    exact ⟨⟨⟨q.base x, hx⟩, hxU⟩, rfl⟩
  let y₁ : Spec (CommRingCat.of K) ⟶ U.toScheme := IsOpenImmersion.lift ιW q hq_range
  have hy₁ : y₁ ≫ ιW = q := IsOpenImmersion.lift_fac ιW q hq_range
  -- Identify `𝔸(ULift (Fin 1); Spec K)` with `Spec K[X]`.
  let e_poly : Polynomial K ≃ₐ[K] MvPolynomial (ULift.{u} (Fin 1)) K :=
    AlgEquiv.ofAlgHom
      (Polynomial.aeval (MvPolynomial.X (ULift.up (0 : Fin 1))))
      (MvPolynomial.aeval fun _ => Polynomial.X)
      (by
        ext ⟨i⟩
        fin_cases i
        simp)
      (by ext; simp)
  let π₁ : U.toScheme ⟶ Spec (CommRingCat.of (Polynomial K)) :=
    g ≫ (AffineSpace.SpecIso _ (CommRingCat.of K)).hom ≫
      Spec.map e_poly.toRingEquiv.toCommRingCatIso.hom
  have hπ₁_over : π₁ ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = ιW ≫ πY := by
    have heC : Spec.map e_poly.toRingEquiv.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom Polynomial.C) =
        Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
      rw [← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
      change e_poly (Polynomial.C c) = MvPolynomial.C c
      exact e_poly.commutes c
    have hA : (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of K)).hom ≫
        Spec.map (CommRingCat.ofHom MvPolynomial.C) =
        𝔸(ULift.{u} (Fin 1); Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K) := by
      rw [← Iso.eq_inv_comp, AffineSpace.SpecIso_inv_over]
    simp only [π₁, Category.assoc, heC, hA, hgf, ιW]
  -- Translate the image of `y₁` in `Spec K[X]` to the origin `0`.
  obtain ⟨ev_op, hev_op⟩ := Scheme.Spec.map_surjective (y₁ ≫ π₁)
  let ev : Polynomial K →+* K := ev_op.unop.hom
  have hev_eq : y₁ ≫ π₁ = Spec.map (CommRingCat.ofHom ev) := hev_op.symm
  have hev_C : ev.comp Polynomial.C = RingHom.id K := by
    have hcomp : Spec.map (CommRingCat.ofHom (ev.comp Polynomial.C)) =
        Spec.map (CommRingCat.ofHom (RingHom.id K)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hev_eq, Category.assoc, hπ₁_over,
        reassoc_of% hy₁, hq]
      exact (Spec.map_id (CommRingCat.of K)).symm
    have hinj := Scheme.Spec.map_injective hcomp
    have := congrArg (fun f => f.unop.hom) hinj
    exact this
  let a : K := ev Polynomial.X
  let τ : Polynomial K ≃ₐ[K] Polynomial K :=
    AlgEquiv.ofAlgHom
      (Polynomial.aeval (Polynomial.X - Polynomial.C a))
      (Polynomial.aeval (Polynomial.X + Polynomial.C a))
      (by ext; simp)
      (by ext; simp)
  let π : U.toScheme ⟶ Spec (CommRingCat.of (Polynomial K)) :=
    π₁ ≫ Spec.map τ.toRingEquiv.toCommRingCatIso.hom
  have hEtale_π : Etale π := by
    have : Etale g := hg
    have : IsIso (Spec.map e_poly.toRingEquiv.toCommRingCatIso.hom) := inferInstance
    have : Etale π₁ := inferInstance
    have : IsIso (Spec.map τ.toRingEquiv.toCommRingCatIso.hom) := inferInstance
    infer_instance
  have hπ_over : π ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = ιW ≫ πY := by
    have hτC : Spec.map τ.toRingEquiv.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom Polynomial.C) =
        Spec.map (CommRingCat.ofHom Polynomial.C) := by
      rw [← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
      exact τ.commutes c
    rw [Category.assoc, hτC, hπ₁_over]
  have hy₁_π : y₁ ≫ π = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) := by
    rw [← Category.assoc, hev_eq, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext ?_)
    apply Polynomial.ringHom_ext
    · intro c
      change ev (τ (Polynomial.C c)) = Polynomial.evalRingHom (0 : K) (Polynomial.C c)
      have hτc : τ (Polynomial.C c) = Polynomial.C c := τ.commutes c
      rw [hτc, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      exact RingHom.congr_fun hev_C c
    · change ev (τ Polynomial.X) = Polynomial.evalRingHom (0 : K) Polynomial.X
      have hτX : τ Polynomial.X = Polynomial.X - Polynomial.C a := by simp [τ]
      rw [hτX, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X]
      have hev_Ca : ev (Polynomial.C a) = a := RingHom.congr_fun hev_C a
      rw [hev_Ca, sub_self]
  exact ⟨U.toScheme, ιW, inferInstance, y₁, π, hEtale_π, hy₁, hπ_over, hy₁_π⟩

/-- The one-variable completed local ring at a rational point where the fibre is smooth of
relative dimension one on a neighborhood. -/
@[blueprint "smoothPointCompletion"]
theorem smoothPoint_geometricFiber_completion {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f]
    (K : Type u) [Field K]
    (s : Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ S)
    (q : Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ pullback f s)
    (hq : q ≫ pullback.snd f s = 𝟙 _)
    (x : ↥(Scheme.Spec.obj (op (CommRingCat.of K))))
    (V : (pullback f s).Opens) (hx : q.base x ∈ V)
    (hV : SmoothOfRelativeDimension 1 (V.ι ≫ pullback.snd f s)) :
    let p := q.base x
    let R := (pullback f s).presheaf.stalk p
    letI : Algebra K R :=
      @AlgebraicGeometry.Scheme.stalkBaseAlgebra K _ (pullback f s) ⟨pullback.snd f s⟩ p
    let C := AdicCompletion (IsLocalRing.maximalIdeal R) R
    Nonempty (AlgEquiv K C (PowerSeries K)) := by
  intro p R C
  let : Algebra K R :=
    @AlgebraicGeometry.Scheme.stalkBaseAlgebra K _ (pullback f s) ⟨pullback.snd f s⟩ p
  -- Step 1: Obtain an étale chart `π : W ⟶ Spec K[X]` sending `y₁ x` to `(X)`.
  obtain ⟨W, ιW, hιW_open, y₁, π, hπ_et, hy₁, hπ_over, hy₁_π⟩ :=
    exists_etale_to_polynomial_origin K (pullback.snd f s) q hq x V hx hV
  have : IsOpenImmersion ιW := hιW_open
  have : Etale π := hπ_et
  let w : W := y₁.base x
  have hιWw : ιW.base w = p := by
    have := congrArg (fun m => m.base x) hy₁
    exact this
  let p₀ : Spec (CommRingCat.of (Polynomial K)) := π.base w
  have : p₀.asIdeal.IsPrime := p₀.isPrime
  have : x.asIdeal.IsPrime := x.isPrime
  have hx_bot : x.asIdeal = ⊥ := Ideal.eq_bot_of_prime x.asIdeal
  have hp₀_ideal : p₀.asIdeal = Ideal.span {Polynomial.X} := by
    have hp₀_eq : p₀ = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) x := by
      have := congrArg (fun m => m.base x) hy₁_π
      exact this
    rw [hp₀_eq]
    ext g
    change Polynomial.evalRingHom (0 : K) g ∈ x.asIdeal ↔ g ∈ Ideal.span {Polynomial.X}
    rw [hx_bot, Ideal.mem_bot, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
      Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  -- Step 2: Build the local K-algebra map `φ : Localization.AtPrime p₀.asIdeal →ₐ[K] R`.
  let sIso := Spec.stalkIso (CommRingCat.of (Polynomial K)) p₀
  let ιIso : (pullback f s).presheaf.stalk p ≅ W.presheaf.stalk w :=
    eqToIso (congrArg (pullback f s).presheaf.stalk hιWw.symm) ≪≫ asIso (ιW.stalkMap w)
  let φHom : CommRingCat.of (Localization.AtPrime p₀.asIdeal) ⟶
      (pullback f s).presheaf.stalk p :=
    sIso.inv ≫ π.stalkMap w ≫ ιIso.inv
  have hφ_comm : ∀ c : K, φHom.hom (algebraMap K (Localization.AtPrime p₀.asIdeal) c) =
      algebraMap K R c := by
    intro c
    -- Show `ιIso.hom (φHom.hom (algebraMap K _ c)) = ιIso.hom (algebraMap K R c)`.
    apply ιIso.commRingCatIsoToRingEquiv.injective
    change ιIso.hom.hom (φHom.hom (algebraMap K (Localization.AtPrime p₀.asIdeal) c)) =
      ιIso.hom.hom (algebraMap K R c)
    have h1 : ιIso.hom.hom (φHom.hom (algebraMap K (Localization.AtPrime p₀.asIdeal) c)) =
        (π.stalkMap w).hom (sIso.inv.hom (algebraMap K (Localization.AtPrime p₀.asIdeal) c)) := by
      change (φHom ≫ ιIso.hom).hom _ = _
      simp [φHom, Category.assoc]
    rw [h1]
    have halg : algebraMap K (Localization.AtPrime p₀.asIdeal) c =
        algebraMap (Polynomial K) (Localization.AtPrime p₀.asIdeal) (Polynomial.C c) :=
      IsScalarTower.algebraMap_apply K (Polynomial K) (Localization.AtPrime p₀.asIdeal) c
    rw [halg]
    have h2 : sIso.inv.hom (algebraMap (Polynomial K) (Localization.AtPrime p₀.asIdeal)
        (Polynomial.C c)) =
        ((Spec (CommRingCat.of (Polynomial K))).presheaf.germ ⊤ p₀ trivial).hom
          ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv.hom (Polynomial.C c)) := by
      have := RingHom.congr_fun
        (congrArg CommRingCat.Hom.hom (Spec.algebraMap_stalkIso_inv p₀)) (Polynomial.C c)
      simpa [sIso] using this
    rw [h2]
    have h3 : (π.stalkMap w).hom
        (((Spec (CommRingCat.of (Polynomial K))).presheaf.germ ⊤ p₀ trivial).hom
          ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv.hom (Polynomial.C c))) =
        (W.presheaf.germ ⊤ w trivial).hom
          (π.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv.hom
            (Polynomial.C c))) :=
      Scheme.Hom.germ_stalkMap_apply π ⊤ w trivial _
    rw [h3]
    have h4 : (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv.hom (Polynomial.C c) =
        (Spec.map (CommRingCat.ofHom Polynomial.C)).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c) := by
      have hnat := RingHom.congr_fun
        (congrArg CommRingCat.Hom.hom
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.C (R := K))))) c
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hnat
      exact hnat
    rw [h4]
    have h5 : π.appTop.hom ((Spec.map (CommRingCat.ofHom Polynomial.C)).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) =
        ιW.appTop.hom ((pullback.snd f s).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) := by
      have happ := congrArg Scheme.Hom.appTop hπ_over
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at happ
      exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom happ) _
    rw [h5]
    have h6 : (W.presheaf.germ ⊤ w trivial).hom
        (ιW.appTop.hom ((pullback.snd f s).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) =
        (ιW.stalkMap w).hom (((pullback f s).presheaf.germ ⊤ (ιW.base w) trivial).hom
          ((pullback.snd f s).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) :=
      (Scheme.Hom.germ_stalkMap_apply ιW ⊤ w trivial _).symm
    rw [h6]
    have h7 : algebraMap K R c =
        ((pullback f s).presheaf.germ ⊤ p trivial).hom
          ((pullback.snd f s).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) := by
      let : (pullback f s).Over (Spec (CommRingCat.of K)) := ⟨pullback.snd f s⟩
      rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
        Scheme.Modules.baseRingToGlobalSections_apply]
      rfl
    rw [h7]
    dsimp only [ιIso]
    change (ιW.stalkMap w).hom _ =
      (ιW.stalkMap w).hom ((eqToIso (congrArg (pullback f s).presheaf.stalk hιWw.symm)).hom.hom
        (((pullback f s).presheaf.germ ⊤ p trivial).hom _))
    congr 1
    have hgerm_eq : ∀ (z₁ z₂ : ↥(pullback f s)) (h : z₁ = z₂) (a : ↑Γ(pullback f s, ⊤)),
        ((pullback f s).presheaf.germ ⊤ z₁ trivial).hom a =
          (eqToIso (congrArg (pullback f s).presheaf.stalk h.symm)).hom.hom
            (((pullback f s).presheaf.germ ⊤ z₂ trivial).hom a) := by
      rintro z _ rfl a
      rfl
    exact hgerm_eq (ιW.base w) p hιWw _
  let φ : Localization.AtPrime p₀.asIdeal →ₐ[K] R :=
    { toRingHom := φHom.hom
      commutes' := hφ_comm }
  -- Step 3: Verify `φ` is local, formally étale, essentially of finite type, and bijective on
  -- residue fields.
  have hφ_local : IsLocalHom φ.toRingHom := by
    have : IsLocalHom sIso.inv.hom :=
      IsLocalHom.of_surjective _ sIso.symm.commRingCatIsoToRingEquiv.surjective
    have : IsLocalHom (π.stalkMap w).hom := inferInstance
    have : IsLocalHom ιIso.inv.hom :=
      IsLocalHom.of_surjective _ ιIso.symm.commRingCatIsoToRingEquiv.surjective
    exact RingHom.isLocalHom_comp ιIso.inv.hom ((π.stalkMap w).hom.comp sIso.inv.hom)
  have hφ_et : letI := φ.toRingHom.toAlgebra; Algebra.FormallyEtale (Localization.AtPrime p₀.asIdeal) R := by
    let := φ.toRingHom.toAlgebra
    let := sIso.inv.hom.toAlgebra
    let := (π.stalkMap w).hom.toAlgebra
    let := ιIso.inv.hom.toAlgebra
    let := ((π.stalkMap w).hom.comp sIso.inv.hom).toAlgebra
    have : IsScalarTower (Localization.AtPrime p₀.asIdeal)
        (↑((Spec (CommRingCat.of (Polynomial K))).presheaf.stalk p₀))
        (↑(W.presheaf.stalk w)) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower (Localization.AtPrime p₀.asIdeal) (↑(W.presheaf.stalk w)) R :=
      IsScalarTower.of_algebraMap_eq' rfl
    have : Algebra.FormallyEtale (Localization.AtPrime p₀.asIdeal)
        (↑((Spec (CommRingCat.of (Polynomial K))).presheaf.stalk p₀)) :=
      Algebra.FormallyEtale.of_equiv
        (AlgEquiv.ofCommutes (e := sIso.symm.commRingCatIsoToRingEquiv) fun _ => rfl)
    have : Algebra.FormallyEtale
        (↑((Spec (CommRingCat.of (Polynomial K))).presheaf.stalk p₀))
        (↑(W.presheaf.stalk w)) := by
      have : Algebra.FormallySmooth
          (↑((Spec (CommRingCat.of (Polynomial K))).presheaf.stalk p₀))
          (↑(W.presheaf.stalk w)) :=
        Scheme.Hom.formallySmooth_stalkMap π w
      have : Algebra.FormallyUnramified
          (↑((Spec (CommRingCat.of (Polynomial K))).presheaf.stalk p₀))
          (↑(W.presheaf.stalk w)) :=
        FormallyUnramified.stalkMap π w
      exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth
    have : Algebra.FormallyEtale (Localization.AtPrime p₀.asIdeal) (↑(W.presheaf.stalk w)) :=
      Algebra.FormallyEtale.comp (Localization.AtPrime p₀.asIdeal)
        (↑((Spec (CommRingCat.of (Polynomial K))).presheaf.stalk p₀))
        (↑(W.presheaf.stalk w))
    have : Algebra.FormallyEtale (↑(W.presheaf.stalk w)) R :=
      Algebra.FormallyEtale.of_equiv
        (AlgEquiv.ofCommutes (e := ιIso.symm.commRingCatIsoToRingEquiv) fun _ => rfl)
    exact Algebra.FormallyEtale.comp (Localization.AtPrime p₀.asIdeal) (↑(W.presheaf.stalk w)) R
  have hφ_ft : letI := φ.toRingHom.toAlgebra; Algebra.EssFiniteType (Localization.AtPrime p₀.asIdeal) R := by
    let := φ.toRingHom.toAlgebra
    let := sIso.inv.hom.toAlgebra
    let := (π.stalkMap w).hom.toAlgebra
    let := ιIso.inv.hom.toAlgebra
    let := ((π.stalkMap w).hom.comp sIso.inv.hom).toAlgebra
    have : IsScalarTower (Localization.AtPrime p₀.asIdeal)
        (↑((Spec (CommRingCat.of (Polynomial K))).presheaf.stalk p₀))
        (↑(W.presheaf.stalk w)) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower (Localization.AtPrime p₀.asIdeal) (↑(W.presheaf.stalk w)) R :=
      IsScalarTower.of_algebraMap_eq' rfl
    have : Algebra.EssFiniteType (Localization.AtPrime p₀.asIdeal)
        (↑((Spec (CommRingCat.of (Polynomial K))).presheaf.stalk p₀)) :=
      (Algebra.EssFiniteType.iff_of_algEquiv
        (AlgEquiv.ofCommutes (e := sIso.symm.commRingCatIsoToRingEquiv) fun _ => rfl)).mp
        inferInstance
    have : Algebra.EssFiniteType
        (↑((Spec (CommRingCat.of (Polynomial K))).presheaf.stalk p₀))
        (↑(W.presheaf.stalk w)) :=
      Scheme.Hom.essFiniteType_stalkMap_toAlgebra π w
    have : Algebra.EssFiniteType (Localization.AtPrime p₀.asIdeal) (↑(W.presheaf.stalk w)) :=
      Algebra.EssFiniteType.comp (Localization.AtPrime p₀.asIdeal)
        (↑((Spec (CommRingCat.of (Polynomial K))).presheaf.stalk p₀))
        (↑(W.presheaf.stalk w))
    have : Algebra.EssFiniteType (↑(W.presheaf.stalk w)) R :=
      (Algebra.EssFiniteType.iff_of_algEquiv
        (AlgEquiv.ofCommutes (e := ιIso.symm.commRingCatIsoToRingEquiv) fun _ => rfl)).mp
        inferInstance
    exact Algebra.EssFiniteType.comp (Localization.AtPrime p₀.asIdeal) (↑(W.presheaf.stalk w)) R
  -- Show `IsLocalRing.ResidueField.map φ.toRingHom` is bijective by showing `K` surjects onto
  -- `IsLocalRing.ResidueField R`.
  have hK_resR : Function.Bijective (algebraMap K (IsLocalRing.ResidueField R)) := by
    -- Build the retraction `R →+* K` from `q.stalkMap x`.
    let qIso := Spec.stalkIso (CommRingCat.of K) x
    have hK_loc_bij : Function.Bijective (algebraMap K (Localization.AtPrime x.asIdeal)) := by
      have hunit : x.asIdeal.primeCompl ≤ IsUnit.submonoid K := fun a ha => by
        have hne : a ≠ 0 := by
          intro h0
          apply ha
          rw [h0]
          exact Ideal.zero_mem _
        exact isUnit_iff_ne_zero.mpr hne
      exact (IsLocalization.atUnits K x.asIdeal.primeCompl (S := Localization.AtPrime x.asIdeal)
        hunit).bijective
    let locK_equiv : K ≃+* Localization.AtPrime x.asIdeal :=
      RingEquiv.ofBijective (algebraMap K (Localization.AtPrime x.asIdeal)) hK_loc_bij
    let ret : R →+* K := locK_equiv.symm.toRingHom.comp (qIso.hom.hom.comp (q.stalkMap x).hom)
    have hret_K : ∀ c : K, ret (algebraMap K R c) = c := by
      intro c
      apply locK_equiv.injective
      have h1 : locK_equiv (ret (algebraMap K R c)) =
          qIso.hom.hom ((q.stalkMap x).hom (algebraMap K R c)) :=
        locK_equiv.apply_symm_apply _
      rw [h1]
      change qIso.hom.hom ((q.stalkMap x).hom (algebraMap K R c)) =
        algebraMap K (Localization.AtPrime x.asIdeal) c
      have h7 : algebraMap K R c =
          ((pullback f s).presheaf.germ ⊤ p trivial).hom
            ((pullback.snd f s).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) := by
        let : (pullback f s).Over (Spec (CommRingCat.of K)) := ⟨pullback.snd f s⟩
        rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
          Scheme.Modules.baseRingToGlobalSections_apply]
        rfl
      rw [h7]
      have hgerm : (q.stalkMap x).hom (((pullback f s).presheaf.germ ⊤ p trivial).hom
          ((pullback.snd f s).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) =
          ((Spec (CommRingCat.of K)).presheaf.germ ⊤ x trivial).hom
            (q.appTop.hom ((pullback.snd f s).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) :=
        Scheme.Hom.germ_stalkMap_apply q ⊤ x trivial _
      rw [hgerm]
      have hid : q.appTop.hom ((pullback.snd f s).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) =
          (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c := by
        have happ := congrArg Scheme.Hom.appTop hq
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at happ
        exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom happ) _
      rw [hid]
      have hst : qIso.hom.hom (((Spec (CommRingCat.of K)).presheaf.germ ⊤ x trivial).hom
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) =
          algebraMap K (Localization.AtPrime x.asIdeal) c := by
        have hinv := RingHom.congr_fun
          (congrArg CommRingCat.Hom.hom (Spec.algebraMap_stalkIso_inv x)) c
        have hcomp := congrArg qIso.hom.hom hinv
        have hcancel : qIso.hom.hom (qIso.inv.hom (algebraMap K (Localization.AtPrime x.asIdeal) c)) =
            algebraMap K (Localization.AtPrime x.asIdeal) c := by
          change (qIso.inv ≫ qIso.hom).hom _ = _
          rw [Iso.inv_hom_id]
          rfl
        simpa [qIso, hcancel] using hcomp.symm
      exact hst
    have hret_local : IsLocalHom ret := by
      have : IsLocalHom (q.stalkMap x).hom := inferInstance
      have : IsLocalHom qIso.hom.hom :=
        IsLocalHom.of_surjective _ qIso.commRingCatIsoToRingEquiv.surjective
      have : IsLocalHom locK_equiv.symm.toRingHom :=
        IsLocalHom.of_surjective _ locK_equiv.symm.surjective
      exact RingHom.isLocalHom_comp locK_equiv.symm.toRingHom
        (qIso.hom.hom.comp (q.stalkMap x).hom)
    let resK_equiv : K ≃+* IsLocalRing.ResidueField K :=
      RingEquiv.ofBijective (IsLocalRing.residue K)
        ⟨(IsLocalRing.residue K).injective, IsLocalRing.residue_surjective⟩
    let ret_res : IsLocalRing.ResidueField R →+* K :=
      resK_equiv.symm.toRingHom.comp (IsLocalRing.ResidueField.map ret)
    have hret_res_K : ∀ c : K, ret_res (algebraMap K (IsLocalRing.ResidueField R) c) = c := by
      intro c
      apply resK_equiv.injective
      have h1 : resK_equiv (ret_res (algebraMap K (IsLocalRing.ResidueField R) c)) =
          IsLocalRing.ResidueField.map ret (algebraMap K (IsLocalRing.ResidueField R) c) :=
        resK_equiv.apply_symm_apply _
      rw [h1]
      change IsLocalRing.ResidueField.map ret (IsLocalRing.residue R (algebraMap K R c)) =
        IsLocalRing.residue K c
      rw [IsLocalRing.ResidueField.map_residue, hret_K c]
    refine ⟨(algebraMap K (IsLocalRing.ResidueField R)).injective, fun z => ⟨ret_res z, ?_⟩⟩
    apply ret_res.injective
    exact hret_res_K (ret_res z)
  have hK_resP : Function.Bijective
      (algebraMap K (IsLocalRing.ResidueField (Localization.AtPrime p₀.asIdeal))) := by
    refine ⟨(algebraMap K _).injective, fun z => ?_⟩
    obtain ⟨w', rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨⟨a, t, ht⟩, hw'⟩ := IsLocalization.surj p₀.asIdeal.primeCompl w'
    have hmod : ∀ g : Polynomial K,
        IsLocalRing.residue (Localization.AtPrime p₀.asIdeal) (algebraMap _ _ g) =
          algebraMap K (IsLocalRing.ResidueField (Localization.AtPrime p₀.asIdeal)) (g.eval 0) := by
      intro g
      rw [← sub_eq_zero]
      have hmem : g - Polynomial.C (g.eval 0) ∈ p₀.asIdeal := by
        rw [hp₀_ideal, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
          Polynomial.coeff_zero_eq_eval_zero]
        simp
      have hsub : IsLocalRing.residue (Localization.AtPrime p₀.asIdeal)
            (algebraMap (Polynomial K) (Localization.AtPrime p₀.asIdeal)
              (g - Polynomial.C (g.eval 0))) = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff,
          ← IsLocalization.AtPrime.map_eq_maximalIdeal p₀.asIdeal (Localization.AtPrime p₀.asIdeal)]
        exact Ideal.mem_map_of_mem _ hmem
      simpa [map_sub, IsScalarTower.algebraMap_apply K (Polynomial K)
        (Localization.AtPrime p₀.asIdeal), IsScalarTower.algebraMap_apply K
        (Localization.AtPrime p₀.asIdeal)
        (IsLocalRing.ResidueField (Localization.AtPrime p₀.asIdeal))] using hsub
    have ht_ne : t.eval 0 ≠ 0 := by
      intro h0
      apply ht
      change t ∈ p₀.asIdeal
      rw [hp₀_ideal, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
        Polynomial.coeff_zero_eq_eval_zero]
      exact h0
    refine ⟨a.eval 0 / t.eval 0, ?_⟩
    have hmul : IsLocalRing.residue (Localization.AtPrime p₀.asIdeal) w' *
        algebraMap K (IsLocalRing.ResidueField (Localization.AtPrime p₀.asIdeal)) (t.eval 0) =
        algebraMap K (IsLocalRing.ResidueField (Localization.AtPrime p₀.asIdeal)) (a.eval 0) := by
      rw [← hmod t, ← hmod a, ← map_mul]
      exact congrArg (IsLocalRing.residue (Localization.AtPrime p₀.asIdeal)) hw'
    rw [map_div₀]
    exact (eq_div_of_mul_eq ((map_ne_zero _).mpr ht_ne) hmul).symm
  have hφ_res : Function.Bijective (IsLocalRing.ResidueField.map φ.toRingHom) := by
    have hcomp : (IsLocalRing.ResidueField.map φ.toRingHom).comp
        (algebraMap K (IsLocalRing.ResidueField (Localization.AtPrime p₀.asIdeal))) =
        algebraMap K (IsLocalRing.ResidueField R) := by
      ext c
      change IsLocalRing.ResidueField.map φ.toRingHom
          (IsLocalRing.residue (Localization.AtPrime p₀.asIdeal) (algebraMap K _ c)) =
        IsLocalRing.residue R (algebraMap K R c)
      rw [IsLocalRing.ResidueField.map_residue]
      exact congrArg (IsLocalRing.residue R) (φ.commutes c)
    constructor
    · exact (IsLocalRing.ResidueField.map φ.toRingHom).injective
    · intro z
      obtain ⟨c, rfl⟩ := hK_resR.2 z
      exact ⟨algebraMap K _ c, RingHom.congr_fun hcomp c⟩
  -- Step 4: Apply `adicCompletion_algEquiv_of_formallyEtale` and compose with `K[X]_{(X)}^ ≃ K[[X]]`.
  have : IsNoetherianRing (Localization.AtPrime p₀.asIdeal) :=
    IsLocalization.isNoetherianRing p₀.asIdeal.primeCompl (Localization.AtPrime p₀.asIdeal)
      inferInstance
  obtain ⟨e_et⟩ := adicCompletion_algEquiv_of_formallyEtale K φ hφ_et hφ_ft hφ_res
  obtain ⟨e_poly⟩ := polynomial_adicCompletion_algEquiv_powerSeries K
  have hX_prime : (Ideal.span {Polynomial.X} : Ideal (Polynomial K)).IsPrime := by
    rw [← hp₀_ideal]
    exact p₀.isPrime
  have h_eq_loc_gen : ∀ (P₁ P₂ : Ideal (Polynomial K)) [P₁.IsPrime] [P₂.IsPrime], P₁ = P₂ →
      Nonempty
        (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P₁))
          (Localization.AtPrime P₁) ≃ₐ[K]
        AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P₂))
          (Localization.AtPrime P₂)) := by
    rintro P₁ P₂ _ _ rfl
    exact ⟨AlgEquiv.refl⟩
  obtain ⟨e_eq⟩ := h_eq_loc_gen p₀.asIdeal (Ideal.span {Polynomial.X}) hp₀_ideal
  exact ⟨e_et.symm.trans (e_eq.trans e_poly)⟩

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
