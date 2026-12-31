module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Constructible
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Basis
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.finrank_ge_constructible

public noncomputable section

open CategoryTheory AlgebraicGeometry Topology TensorProduct

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The geometric fibre count of a finite unramified morphism over an affine base is the
dimension of the corresponding residue-field fibre of its coordinate module. -/
private theorem fibre_count_eq_rank_affine {I T : Scheme.{u}} [IsAffine T] (p : I ⟶ T)
    [IsFinite p] [FormallyUnramified p] [LocallyOfFinitePresentation p] (d : T → ℕ)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ T),
      Finite {σ : Spec (.of K) ⟶ I // σ ≫ p = g} ∧
        Nat.card {σ : Spec (.of K) ⟶ I // σ ≫ p = g} = d (g default))
    (s : T) [Algebra (Γ(T, ⊤)) (Γ(I, ⊤))]
    (hAlg : algebraMap (Γ(T, ⊤)) (Γ(I, ⊤)) = p.appTop.hom) :
    let x : PrimeSpectrum (Γ(T, ⊤)) := T.isoSpec.hom s
    d s = Module.finrank (x.asIdeal.ResidueField)
      (x.asIdeal.ResidueField ⊗[Γ(T, ⊤)] Γ(I, ⊤)) := by
  classical
  intro x
  let R := Γ(T, ⊤)
  let A := Γ(I, ⊤)
  let κ := x.asIdeal.ResidueField
  let K := AlgebraicClosure κ
  -- Construct the geometric point `g : Spec K ⟶ T` over `s`.
  let φ : R →+* K := algebraMap R K
  let g : Spec (.of K) ⟶ T := Spec.map (CommRingCat.ofHom φ) ≫ T.isoSpec.inv
  have hgs : g default = s := by
    apply T.isoSpec.hom.homeomorph.injective
    change T.isoSpec.hom (g default) = x
    have h1 : T.isoSpec.hom (g default) = PrimeSpectrum.comap φ default := by
      change (g ≫ T.isoSpec.hom) default = _
      simp only [g, Category.assoc, Iso.inv_hom_id, Category.comp_id, Spec.map_apply]
      exact congrArg (PrimeSpectrum.comap φ) (Subsingleton.elim _ _)
    rw [h1]
    apply PrimeSpectrum.ext
    ext r
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    have hbot : (default : PrimeSpectrum K).asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right (default : PrimeSpectrum K).isPrime.ne_top
    rw [hbot, Ideal.mem_bot]
    change (algebraMap κ K) (algebraMap R κ r) = 0 ↔ r ∈ x.asIdeal
    rw [map_eq_zero_iff _ (algebraMap κ K).injective]
    change (IsLocalRing.residue (Localization.AtPrime x.asIdeal))
      (algebraMap R (Localization.AtPrime x.asIdeal) r) = 0 ↔ r ∈ x.asIdeal
    rw [IsLocalRing.residue_eq_zero_iff]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime x.asIdeal) x.asIdeal r
  have hd_eq : d s = Nat.card {σ : Spec (.of K) ⟶ I // σ ≫ p = g} := by
    rw [← hgs]
    exact (hd K g).2.symm
  -- Identify lifts `σ : Spec K ⟶ I` over `g` with `R`-algebra homs `A →ₐ[R] K`.
  have : IsAffine I := isAffine_of_isAffineHom p
  have hpSpec : p ≫ T.isoSpec.hom = I.isoSpec.hom ≫ Spec.map p.appTop := by
    simpa [Scheme.isoSpec] using Scheme.toSpecΓ_naturality p
  let eLift : {σ : Spec (.of K) ⟶ I // σ ≫ p = g} ≃ (A →ₐ[R] K) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        { toRingHom := (Spec.preimage (σ ≫ I.isoSpec.hom)).hom
          commutes' := fun r => by
            have h1 : Spec.map (p.appTop ≫ Spec.preimage (σ ≫ I.isoSpec.hom)) =
                Spec.map (CommRingCat.ofHom φ) := by
              rw [Spec.map_comp, Spec.map_preimage, Category.assoc, ← hpSpec,
                ← Category.assoc, hσ]
              simp [g]
            have h2 := Spec.map_injective h1
            have h3 := congrArg (fun f : R ⟶ CommRingCat.of K => f.hom r) h2
            change (Spec.preimage (σ ≫ I.isoSpec.hom)).hom (algebraMap R A r) = φ r
            rw [hAlg]
            exact h3 }
      invFun := fun ψ =>
        ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ I.isoSpec.inv, by
          rw [← cancel_mono T.isoSpec.hom]
          dsimp [g]
          rw [Category.assoc, Category.assoc, hpSpec, ← Category.assoc I.isoSpec.inv,
            Iso.inv_hom_id, Category.id_comp, ← Spec.map_comp, Category.assoc, Iso.inv_hom_id,
            Category.comp_id]
          congr 1
          ext r
          change ψ (p.appTop.hom r) = φ r
          rw [← hAlg]
          exact ψ.commutes r⟩
      left_inv := fun ⟨σ, _⟩ => by
        apply Subtype.ext
        rw [← cancel_mono I.isoSpec.hom]
        dsimp only
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact Spec.map_preimage (σ ≫ I.isoSpec.hom)
      right_inv := fun ψ => by
        ext a
        have h : Spec.preimage ((Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ I.isoSpec.inv) ≫
            I.isoSpec.hom) = CommRingCat.ofHom ψ.toRingHom := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Spec.preimage_map]
        exact congrArg (fun f : A ⟶ CommRingCat.of K => f.hom a) h }
  -- Base change to `B := K ⊗[R] A`
  let B := K ⊗[R] A
  let eAlg : (A →ₐ[R] K) ≃ (B →ₐ[K] K) :=
    { toFun := fun ψ => Algebra.TensorProduct.lift (AlgHom.id K K) ψ (fun _ _ => Commute.all _ _)
      invFun := fun χ => χ.restrictScalars R |>.comp Algebra.TensorProduct.includeRight
      left_inv := fun ψ => by
        ext a
        dsimp only
        rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul,
          AlgHom.id_apply, one_mul]
      right_inv := fun χ => by
        apply Algebra.TensorProduct.ext'
        intro c a
        dsimp only
        rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
          AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply]
        rw [← smul_eq_mul, ← map_smul, smul_tmul', smul_eq_mul, mul_one] }
  -- `B` is finite, formally unramified over the algebraically closed field `K`, hence formally étale.
  have : Module.Finite R A := by
    rw [← RingHom.finite_algebraMap, hAlg]
    exact p.finite_appTop
  have : Algebra.FormallyUnramified R A := by
    rw [← RingHom.formallyUnramified_algebraMap, hAlg]
    exact HasRingHomProperty.appTop (P := @FormallyUnramified) p inferInstance
  have : Module.Finite K B := inferInstance
  have : Algebra.FiniteType K B := Module.Finite.finiteType B
  have : Algebra.FormallyUnramified K B := inferInstance
  have : Algebra.FormallyEtale K B := Algebra.FormallyEtale.of_formallyUnramified_of_field K B
  let eBK : B ≃ₐ[K] (PrimeSpectrum B → K) := Algebra.FormallyEtale.equivPiOfIsSepClosed K B
  have : IsArtinianRing B := isArtinian_of_tower K inferInstance
  let J := PrimeSpectrum B
  have : Finite J := inferInstance
  -- Compute both `Nat.card (B →ₐ[K] K) = Nat.card J` and `Module.finrank K B = Nat.card J`.
  have hFintypeJ : Fintype J := Fintype.ofFinite J
  have hex : ∀ f : (J → K) →ₐ[K] K, ∃ j : J, f (Pi.single j 1) ≠ 0 := by
    intro f
    have hsum : ∑ j : J, f (Pi.single j 1) = 1 := by
      rw [← map_sum, Finset.univ_sum_single]
      exact map_one f
    by_contra hall
    push Not at hall
    exact zero_ne_one ((Finset.sum_eq_zero (fun j _ => hall j)).symm.trans hsum)
  let ePts : ((J → K) →ₐ[K] K) ≃ J :=
    { toFun := fun f => Classical.choose (hex f)
      invFun := fun j => Pi.evalAlgHom K (fun _ : J => K) j
      left_inv := fun f => by
        let j₀ : J := Classical.choose (hex f)
        have hj₀ : f (Pi.single j₀ 1) ≠ 0 := Classical.choose_spec (hex f)
        have hzero : ∀ j : J, j ≠ j₀ → f (Pi.single j 1) = 0 := by
          intro j hne
          have hmul : f (Pi.single j 1) * f (Pi.single j₀ 1) = 0 := by
            have h0 : (Pi.single j (1 : K) * Pi.single j₀ (1 : K) : J → K) = 0 := by
              ext i
              by_cases hi : i = j <;> simp [Pi.single_apply, hi, hne]
            rw [← map_mul, h0, map_zero]
          exact (mul_eq_zero.mp hmul).resolve_right hj₀
        have hone : f (Pi.single j₀ 1) = 1 := by
          have hsum : ∑ j : J, f (Pi.single j 1) = 1 := by
            rw [← map_sum, Finset.univ_sum_single]
            exact map_one f
          rw [Finset.sum_eq_single j₀ (fun j _ hne => hzero j hne) (by simp)] at hsum
          exact hsum
        ext v
        have hv : v = ∑ j : J, v j • Pi.single j (1 : K) := by
          ext i
          simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hv]
        rw [map_sum, Finset.sum_eq_single j₀]
        · rw [map_smul, hone, smul_eq_mul, mul_one]
          rfl
        · intro j _ hne
          rw [map_smul, hzero j hne, smul_zero]
        · simp
      right_inv := fun j => by
        have hspec := Classical.choose_spec (hex (Pi.evalAlgHom K (fun _ : J => K) j))
        by_contra hne
        change Classical.choose (hex (Pi.evalAlgHom K (fun _ : J => K) j)) ≠ j at hne
        change Pi.single (M := fun _ : J => K)
          (Classical.choose (hex (Pi.evalAlgHom K (fun _ : J => K) j))) (1 : K) j ≠ 0 at hspec
        exact hspec (Pi.single_eq_of_ne (M := fun _ : J => K) (Ne.symm hne) (1 : K)) }
  have hcard : Nat.card (B →ₐ[K] K) = Nat.card J := by
    let e1 : (B →ₐ[K] K) ≃ ((J → K) →ₐ[K] K) :=
      { toFun := fun f => f.comp eBK.symm.toAlgHom
        invFun := fun g => g.comp eBK.toAlgHom
        left_inv := fun f => by ext b; simp
        right_inv := fun g => by ext v; simp }
    exact Nat.card_congr (e1.trans ePts)
  have hfinrank_B : Module.finrank K B = Nat.card J := by
    have : Fintype J := Fintype.ofFinite J
    rw [eBK.toLinearEquiv.finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]
  have hfinrank_base : Module.finrank K B = Module.finrank κ (κ ⊗[R] A) := by
    let eAssoc : B ≃ₗ[K] K ⊗[κ] (κ ⊗[R] A) :=
      (Algebra.TensorProduct.cancelBaseChange R κ K K A).symm.toLinearEquiv
    rw [eAssoc.finrank_eq, Module.finrank_tensorProduct, Module.finrank_self, one_mul]
  rw [hd_eq, Nat.card_congr (eLift.trans eAlg), hcard, ← hfinrank_B, hfinrank_base]

/-- For the geometric fibre count `d` of a finite, formally unramified morphism `p : I ⟶ T`
locally of finite presentation with `T` affine, every superlevel set `{s | m ≤ d s}` is
constructible. -/
@[blueprint "fibre_count_ge_constructible_affine"]
theorem fibre_count_ge_constructible_affine {I T : Scheme.{u}} [IsAffine T] (p : I ⟶ T)
    [IsFinite p]
    [FormallyUnramified p] [LocallyOfFinitePresentation p] (d : T → ℕ)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ T),
      Finite {σ : Spec (.of K) ⟶ I // σ ≫ p = g} ∧
        Nat.card {σ : Spec (.of K) ⟶ I // σ ≫ p = g} = d (g default)) :
    ∀ m : ℕ, IsConstructible {s : T | m ≤ d s} := by
  intro m
  classical
  let R := Γ(T, ⊤)
  let M := Γ(I, ⊤)
  haveI : IsAffine I := isAffine_of_isAffineHom p
  letI : Algebra R M := p.appTop.hom.toAlgebra
  haveI : Module.Finite R M := p.finite_appTop
  haveI : Algebra.FinitePresentation R M := p.finitePresentation_appTop
  haveI : Module.FinitePresentation R M :=
    Module.FinitePresentation.of_finite_of_finitePresentation R M
  have hM := finrank_ge_constructible (R := R) M m
  let e : T ≃ₜ PrimeSpectrum R := T.isoSpec.hom.homeomorph
  have hRank (s : T) : d s =
      Module.finrank ((e s).asIdeal.ResidueField)
        ((e s).asIdeal.ResidueField ⊗[R] M) := by
    exact fibre_count_eq_rank_affine p d hd s rfl
  have hPre := hM.preimage_of_isOpenEmbedding e.isOpenEmbedding
  have hSet : {s : T | m ≤ d s} =
      e ⁻¹' {x : PrimeSpectrum R | m ≤ Module.finrank (x.asIdeal).ResidueField
        ((x.asIdeal).ResidueField ⊗[R] M)} := by
    ext s
    change m ≤ d s ↔ m ≤ Module.finrank ((e s).asIdeal).ResidueField
      ((e s).asIdeal.ResidueField ⊗[R] M)
    rw [hRank s]
  rw [hSet]
  exact hPre

end HodgeAtoms.Stack.IntegralSubstack
