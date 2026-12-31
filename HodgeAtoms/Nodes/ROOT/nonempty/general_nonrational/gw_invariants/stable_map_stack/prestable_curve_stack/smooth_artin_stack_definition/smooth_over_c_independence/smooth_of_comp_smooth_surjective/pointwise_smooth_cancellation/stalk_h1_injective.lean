module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Hironaka.Algebra.Smooth.StandardSmoothLift

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace HodgeAtoms

/-- If `Q.Ring` is flat over `P.Ring` and `fwd : Q.Ring ⊗[P.Ring] S →ₐ[P.Ring] B` is
injective and kills the base-changed kernel, the kernel base change is bijective. -/
theorem kernelLiftBaseChange_bijective_of_fixture
    {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    (P : Algebra.Extension R S) (Q : Algebra.Extension R B) (homPQ : P.Hom Q)
    [Algebra P.Ring Q.Ring] [Module.Flat P.Ring Q.Ring] [Algebra P.Ring B]
    (halg : algebraMap P.Ring Q.Ring = homPQ.toRingHom)
    (fwd : Q.Ring ⊗[P.Ring] S →ₐ[P.Ring] B)
    (hfwd_inj : Function.Injective fwd)
    (hfwd : ∀ q ∈ Q.ker,
      fwd (LinearMap.lTensor Q.Ring (Algebra.linearMap P.Ring S)
        (q ⊗ₜ[P.Ring] (1 : P.Ring))) = 0) :
    Function.Bijective ((homPQ.mapKer halg).liftBaseChange Q.Ring) := by
  have h_tri : ∀ z : Q.Ring ⊗[P.Ring] P.ker,
      ((homPQ.mapKer halg).liftBaseChange Q.Ring z).val =
        (TensorProduct.rid P.Ring Q.Ring) (LinearMap.lTensor Q.Ring P.ker.subtype z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul q p =>
      simp only [LinearMap.liftBaseChange_tmul, Algebra.Extension.Hom.mapKer_apply_coe,
        SetLike.val_smul, LinearMap.lTensor_tmul, Submodule.coe_subtype, Algebra.smul_def,
        TensorProduct.rid_tmul, Algebra.algebraMap_self_apply, mul_comm, ← halg]
    | add z₁ z₂ h₁ h₂ => simp only [map_add, Submodule.coe_add, h₁, h₂]
  constructor
  · intro z₁ z₂ h
    have h' : (TensorProduct.rid P.Ring Q.Ring) (LinearMap.lTensor Q.Ring P.ker.subtype z₁) =
        (TensorProduct.rid P.Ring Q.Ring) (LinearMap.lTensor Q.Ring P.ker.subtype z₂) := by
      rw [← h_tri, ← h_tri, h]
    have h'' := (TensorProduct.rid P.Ring Q.Ring).injective h'
    have hinj : Function.Injective (LinearMap.lTensor Q.Ring P.ker.subtype) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := Q.Ring)
        (f := P.ker.subtype) P.ker.injective_subtype
    exact hinj h''
  · rintro ⟨q, hq⟩
    have hex : Function.Exact (LinearMap.lTensor Q.Ring P.ker.subtype)
        (LinearMap.lTensor Q.Ring (Algebra.linearMap P.Ring S)) :=
      Module.Flat.lTensor_exact Q.Ring
        (LinearMap.exact_subtype_ker_map (Algebra.linearMap P.Ring S))
    have hmem : LinearMap.lTensor Q.Ring
        (Algebra.linearMap P.Ring S) (q ⊗ₜ[P.Ring] (1 : P.Ring)) = 0 := by
      apply hfwd_inj
      rw [map_zero]
      exact hfwd q hq
    obtain ⟨z, hz⟩ := (hex _).mp hmem
    refine ⟨z, Subtype.ext ?_⟩
    rw [h_tri, hz, TensorProduct.rid_tmul, one_smul]

/-- For a tower of commutative rings `R → S → B` with `S → B` standard smooth,
the base change map `B ⊗[S] H¹(L_{S/R}) → H¹(L_{B/R})` is injective. -/
theorem h1Cotangent_liftBaseChange_injective_of_isStandardSmooth
    {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    [Algebra.IsStandardSmooth S B] :
    Function.Injective ((Algebra.H1Cotangent.map R R S B).liftBaseChange B) := by
  let P : Algebra.Extension R S := (Algebra.Generators.self R S).toExtension
  have hφ : Function.Surjective (algebraMap P.Ring S) := P.algebraMap_surjective
  obtain ⟨ι, σ, hσ, hι, ⟨SP⟩⟩ := ‹Algebra.IsStandardSmooth S B›.out
  let _ : Algebra P.Ring B := ((algebraMap S B).comp (algebraMap P.Ring S)).toAlgebra
  have _ : IsScalarTower P.Ring S B := IsScalarTower.of_algebraMap_eq' rfl
  let L := Algebra.StandardSmoothLift.LiftedQuot hφ SP
  let Δ := Algebra.StandardSmoothLift.liftedJac hφ SP
  let Q_ring := Algebra.StandardSmoothLift.Ambient hφ SP
  have _ : IsScalarTower R P.Ring Q_ring := inferInstance
  let _ : Algebra R Q_ring :=
    { algebraMap := (algebraMap P.Ring Q_ring).comp (algebraMap R P.Ring)
      commutes' := fun _ _ => mul_comm _ _
      smul_def' := fun r q => by
        rw [RingHom.comp_apply, ← Algebra.smul_def, IsScalarTower.algebraMap_smul] }
  have hamb_ring : ∀ p : P.Ring,
      Algebra.StandardSmoothLift.ambientToS hφ SP (algebraMap P.Ring Q_ring p) =
        algebraMap P.Ring B p := by
    intro p
    rw [IsScalarTower.algebraMap_apply P.Ring L Q_ring,
      Algebra.StandardSmoothLift.ambientToS_algebraMap,
      Algebra.StandardSmoothLift.liftedToS_algebraMap]
  let fQ : Q_ring →ₐ[R] B :=
    { toRingHom := Algebra.StandardSmoothLift.ambientToS hφ SP
      commutes' := fun r => by
        change Algebra.StandardSmoothLift.ambientToS hφ SP
          (algebraMap P.Ring Q_ring (algebraMap R P.Ring r)) = _
        rw [hamb_ring]
        change algebraMap S B (algebraMap P.Ring S (algebraMap R P.Ring r)) = _
        rw [← IsScalarTower.algebraMap_apply R P.Ring S,
          ← IsScalarTower.algebraMap_apply R S B] }
  let Q : Algebra.Extension R B :=
    { Ring := Q_ring
      algebra₂ := fQ.toAlgebra
      isScalarTower := letI := fQ.toAlgebra; IsScalarTower.of_algebraMap_eq' fQ.comp_algebraMap.symm
      σ := fun b => (Algebra.StandardSmoothLift.ambientToS_surjective hφ SP b).choose
      algebraMap_σ := fun b => (Algebra.StandardSmoothLift.ambientToS_surjective hφ SP b).choose_spec }
  haveI : Algebra R Q.Ring := Q.algebra₁
  haveI : Algebra Q.Ring B := Q.algebra₂
  haveI := Q.isScalarTower
  let _ : Algebra P.Ring Q.Ring := (inferInstance : Algebra P.Ring Q_ring)
  let homPQ : P.Hom Q :=
    { toRingHom := algebraMap P.Ring Q_ring
      toRingHom_algebraMap := fun _ => rfl
      algebraMap_toRingHom := fun p => hamb_ring p }
  have _ : Algebra.IsStandardSmooth P.Ring Q_ring :=
    Algebra.StandardSmoothLift.isStandardSmooth_ambient hφ SP
  have _ : Algebra.Smooth P.Ring Q_ring := inferInstance
  have _ : Module.Flat P.Ring Q_ring := Algebra.Smooth.flat P.Ring Q_ring
  have _ : Algebra.Smooth S B := inferInstance
  have _ : Module.Flat S B := Algebra.Smooth.flat S B
  -- Show `Q_ring ⊗[P.Ring] S → B` is injective via a left inverse from `baseChangeEquiv`
  let fwd : Q_ring ⊗[P.Ring] S →ₐ[P.Ring] B :=
    Algebra.TensorProduct.lift
      { toRingHom := Algebra.StandardSmoothLift.ambientToS hφ SP
        commutes' := hamb_ring }
      (IsScalarTower.toAlgHom P.Ring S B)
      (fun _ _ => Commute.all _ _)
  let toQT : S ⊗[P.Ring] L →ₐ[P.Ring] Q_ring ⊗[P.Ring] S :=
    Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeRight (R := P.Ring) (A := Q_ring) (B := S))
      ((Algebra.TensorProduct.includeLeft (R := P.Ring) (A := Q_ring) (B := S)).comp
        (IsScalarTower.toAlgHom P.Ring L Q_ring))
      (fun _ _ => Commute.all _ _)
  let eInv := (Algebra.StandardSmoothLift.baseChangeEquiv hφ SP).symm
  let eInvAlg : B →ₐ[P.Ring] S ⊗[P.Ring] L :=
    { toFun := eInv
      map_one' := map_one eInv
      map_mul' := map_mul eInv
      map_zero' := map_zero eInv
      map_add' := map_add eInv
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_eq P.Ring S B, RingHom.comp_apply,
          Algebra.algebraMap_eq_smul_one, map_smul, map_one]
        change (algebraMap P.Ring S r • (1 : S)) ⊗ₜ[P.Ring] (1 : L) =
          algebraMap P.Ring (S ⊗[P.Ring] L) r
        rw [smul_eq_mul, mul_one, Algebra.TensorProduct.algebraMap_apply] }
  let bwd : B →ₐ[P.Ring] Q_ring ⊗[P.Ring] S := toQT.comp eInvAlg
  have h_left_inv : ∀ z : Q_ring ⊗[P.Ring] S, bwd (fwd z) = z := by
    have h_id : bwd.comp fwd = AlgHom.id P.Ring _ := by
      apply Algebra.TensorProduct.ext
      · apply AlgHom.toRingHom_injective
        apply IsLocalization.ringHom_ext (Submonoid.powers Δ)
        apply RingHom.ext
        intro l
        change bwd (fwd (algebraMap L Q_ring l ⊗ₜ[P.Ring] 1)) = algebraMap L Q_ring l ⊗ₜ[P.Ring] 1
        have h1 : fwd (algebraMap L Q_ring l ⊗ₜ[P.Ring] 1) =
            Algebra.StandardSmoothLift.baseChangeEquiv hφ SP (1 ⊗ₜ[P.Ring] l) := by
          simp only [fwd, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
          exact (Algebra.StandardSmoothLift.ambientToS_algebraMap hφ SP l).trans
            (Algebra.StandardSmoothLift.liftedToS_apply hφ SP l)
        rw [h1]
        change toQT ((Algebra.StandardSmoothLift.baseChangeEquiv hφ SP).symm
          (Algebra.StandardSmoothLift.baseChangeEquiv hφ SP (1 ⊗ₜ[P.Ring] l))) = _
        rw [AlgEquiv.symm_apply_apply]
        simp [toQT, Algebra.TensorProduct.lift_tmul]
      · ext s
        change bwd (fwd (1 ⊗ₜ[P.Ring] s)) = 1 ⊗ₜ[P.Ring] s
        have h1 : fwd (1 ⊗ₜ[P.Ring] s) =
            Algebra.StandardSmoothLift.baseChangeEquiv hφ SP (s ⊗ₜ[P.Ring] (1 : L)) := by
          have hs : algebraMap S B s =
              Algebra.StandardSmoothLift.baseChangeEquiv hφ SP (s ⊗ₜ[P.Ring] (1 : L)) := by
            rw [Algebra.algebraMap_eq_smul_one,
              ← map_one (Algebra.StandardSmoothLift.baseChangeEquiv hφ SP),
              ← map_smul (Algebra.StandardSmoothLift.baseChangeEquiv hφ SP)]
            congr 1
            change (s • (1 : S)) ⊗ₜ[P.Ring] (1 : L) = s ⊗ₜ[P.Ring] (1 : L)
            rw [smul_eq_mul, mul_one]
          simpa [fwd, Algebra.TensorProduct.lift_tmul] using hs
        rw [h1]
        change toQT ((Algebra.StandardSmoothLift.baseChangeEquiv hφ SP).symm
          (Algebra.StandardSmoothLift.baseChangeEquiv hφ SP (s ⊗ₜ[P.Ring] (1 : L)))) = _
        rw [AlgEquiv.symm_apply_apply]
        simp [toQT, Algebra.TensorProduct.lift_tmul]
    intro z
    exact DFunLike.congr_fun h_id z
  have h_fwd_inj : Function.Injective fwd := Function.LeftInverse.injective h_left_inv
  -- Kernel base change bijectivity from flatness of `P.Ring → Q_ring`
  haveI : Module.Flat P.Ring Q.Ring := inferInstanceAs (Module.Flat P.Ring Q_ring)
  have hH2 : Function.Bijective ((homPQ.mapKer rfl).liftBaseChange Q.Ring) :=
    kernelLiftBaseChange_bijective_of_fixture P Q homPQ (halg := rfl) (fwd := fwd)
      (hfwd_inj := h_fwd_inj) (fun q hq => by
        simpa [fwd, Algebra.TensorProduct.lift_tmul, Q, fQ, RingHom.algebraMap_toAlgebra]
          using hq)
  -- Injectivity on `P.H1Cotangent → Q.H1Cotangent`
  have hinj_PQ : Function.Injective ((Algebra.Extension.H1Cotangent.map homPQ).liftBaseChange B) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    apply Module.Flat.lTensor_preserves_injective_linearMap _
      Algebra.Extension.h1Cotangentι_injective
    apply (Algebra.Extension.tensorCotangent homPQ rfl hH2).injective
    simp only [map_zero]
    rw [← Algebra.Extension.h1Cotangentι.map_zero, ← hz]
    change ((Algebra.Extension.Cotangent.map homPQ).liftBaseChange B ∘ₗ
        Algebra.Extension.h1Cotangentι.baseChange B) z =
      (Algebra.Extension.h1Cotangentι ∘ₗ
        (Algebra.Extension.H1Cotangent.map homPQ).liftBaseChange B) z
    congr 1
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b y =>
      have hcy := DFunLike.congr_fun
        (Algebra.Extension.Cotangent.map_comp_h1Cotangentι homPQ) y
      simp only [LinearMap.comp_apply] at hcy
      simp only [LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, map_smul]
      exact congrArg (fun w => b • w) hcy
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  -- Factor through `Algebra.H1Cotangent.map R R S B`
  let gBQ : (Algebra.Generators.self R B).toExtension.Hom Q :=
    Algebra.Extension.defaultHom (R := R) (S := B) Q
  have hfactor_H1 : (Algebra.Extension.H1Cotangent.map gBQ) ∘ₗ
      ((Algebra.H1Cotangent.map R R S B).liftBaseChange B) =
      (Algebra.Extension.H1Cotangent.map homPQ).liftBaseChange B := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b y
    simp only [LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, map_smul]
    congr 1
    change Algebra.Extension.H1Cotangent.map gBQ
      (Algebra.Extension.H1Cotangent.map _ y) = Algebra.Extension.H1Cotangent.map homPQ y
    rw [← Algebra.Extension.H1Cotangent.map_comp_apply, Algebra.Extension.H1Cotangent.map_eq]
  intro z₁ z₂ hz
  apply hinj_PQ
  rw [← hfactor_H1]
  simp [hz]

/-- The composite base-change factorisation of the Jacobi–Zariski maps for
`R → S → B → T` through the cancelBaseChange equivalence. -/
theorem h1Cotangent_comp_factorization
    {R S B T : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing T]
    [Algebra R S] [Algebra R B] [Algebra S B] [Algebra R T] [Algebra S T] [Algebra B T]
    [IsScalarTower R S B] [IsScalarTower S B T] [IsScalarTower R B T] [IsScalarTower R S T] :
    ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) =
      ((Algebra.H1Cotangent.map R R B T).liftBaseChange T) ∘ₗ
        (LinearMap.baseChange T ((Algebra.H1Cotangent.map R R S B).liftBaseChange B)) ∘ₗ
        (TensorProduct.AlgebraTensorModule.cancelBaseChange S B T T
          (Algebra.H1Cotangent R S)).symm.toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro t z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul, map_smul]
  congr 1
  change Algebra.Extension.H1Cotangent.map _ z =
    Algebra.Extension.H1Cotangent.map _ (Algebra.Extension.H1Cotangent.map _ z)
  rw [← Algebra.Extension.H1Cotangent.map_comp_apply, Algebra.Extension.H1Cotangent.map_eq]

/-- For a tower of commutative rings `R → S → B → T` where `S → B` is standard smooth and
`B → T` is a localization at a submonoid `M`, the base change map
`T ⊗[S] H¹(L_{S/R}) → H¹(L_{T/R})` is injective. -/
theorem h1Cotangent_liftBaseChange_injective_of_isStandardSmooth_localization
    {R S B T : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing T]
    [Algebra R S] [Algebra R B] [Algebra S B] [Algebra R T] [Algebra S T] [Algebra B T]
    [IsScalarTower R S B] [IsScalarTower S B T] [IsScalarTower R B T] [IsScalarTower R S T]
    [Algebra.IsStandardSmooth S B] (M : Submonoid B) [IsLocalization M T] :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by
  have h_ss : Function.Injective ((Algebra.H1Cotangent.map R R S B).liftBaseChange B) :=
    h1Cotangent_liftBaseChange_injective_of_isStandardSmooth
  have h_loc : Function.Injective ((Algebra.H1Cotangent.map R R B T).liftBaseChange T) := by
    rw [← Algebra.tensorH1CotangentOfIsLocalization_toLinearMap R T M]
    exact (Algebra.tensorH1CotangentOfIsLocalization R T M).injective
  haveI _ : Module.Flat B T := IsLocalization.flat T M
  have h_lTensor : Function.Injective
      (LinearMap.baseChange T ((Algebra.H1Cotangent.map R R S B).liftBaseChange B)) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := T)
      ((Algebra.H1Cotangent.map R R S B).liftBaseChange B) h_ss
  have h_comp := h1Cotangent_comp_factorization (R := R) (S := S) (B := B) (T := T)
  intro a₁ a₂ hab
  rw [h_comp] at hab
  have e0 := h_loc hab
  have e1 := h_lTensor e0
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange S B T T
    (Algebra.H1Cotangent R S)).symm.injective e1

/-- If `S` is a localization of `A₀` at `p`, `T` is a localization of `B₀` at `q`, and
`A₀ → B₀` is standard smooth, then for any base ring `R` over which `S → T` is an `R`-algebra map,
the base change map `T ⊗[S] H¹(L_{S/R}) → H¹(L_{T/R})` is injective. -/
theorem h1Cotangent_liftBaseChange_injective_of_localizations
    {R A₀ B₀ S T : Type u}
    [CommRing R] [CommRing A₀] [CommRing B₀] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra A₀ B₀] [Algebra.IsStandardSmooth A₀ B₀]
    [Algebra A₀ S] [Algebra B₀ T] [Algebra A₀ T]
    [IsScalarTower A₀ S T] [IsScalarTower A₀ B₀ T]
    (p : Submonoid A₀) [IsLocalization p S] (q : Submonoid B₀) [IsLocalization q T] :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by
  let B := S ⊗[A₀] B₀
  have _ : IsScalarTower R S B := inferInstance
  let _ : Algebra R B :=
    { algebraMap := (algebraMap S B).comp (algebraMap R S)
      commutes' := fun _ _ => mul_comm _ _
      smul_def' := fun r b => by
        rw [RingHom.comp_apply, ← Algebra.smul_def, IsScalarTower.algebraMap_smul] }
  let ψ : B →ₐ[A₀] T :=
    Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom A₀ S T)
      (IsScalarTower.toAlgHom A₀ B₀ T)
      (fun _ _ => Commute.all _ _)
  have hψtmul : ∀ (a : S) (b : B₀),
      ψ (a ⊗ₜ b) = (algebraMap S T a) * (algebraMap B₀ T b) :=
    fun _ _ => rfl
  let _ : Algebra B T := ψ.toRingHom.toAlgebra
  have _ : IsScalarTower S B T :=
    IsScalarTower.of_algebraMap_eq fun s => by
      change algebraMap S T s = ψ (s ⊗ₜ 1)
      simp only [hψtmul, map_one, mul_one]
  have _ : IsScalarTower R B T :=
    IsScalarTower.of_algebraMap_eq fun r => by
      rw [IsScalarTower.algebraMap_apply R S B,
        ← IsScalarTower.algebraMap_apply S B T,
        ← IsScalarTower.algebraMap_apply R S T]
  let M : Submonoid B := q.map
    (Algebra.TensorProduct.includeRight (R := A₀) (A := S) (B := B₀)).toRingHom
  have hlocB : IsLocalization M T := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩⟩
      change IsUnit (ψ (1 ⊗ₜ b))
      rw [hψtmul, map_one, one_mul]
      exact IsLocalization.map_units T ⟨b, hb⟩
    · intro t
      obtain ⟨⟨b, ⟨d, hd⟩⟩, ht⟩ := IsLocalization.surj q t
      refine ⟨⟨1 ⊗ₜ b, ⟨1 ⊗ₜ d, ⟨d, hd, rfl⟩⟩⟩, ?_⟩
      change t * ψ (1 ⊗ₜ d) = ψ (1 ⊗ₜ b)
      rw [hψtmul, hψtmul, map_one, one_mul, one_mul]
      exact ht
    · intro z₁ z₂ hz
      have hz0 : ψ (z₁ - z₂) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hz
      have hclear : ∀ z : B, ∃ s ∈ p, ∃ b : B₀, (algebraMap A₀ S s) • z = 1 ⊗ₜ b := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul u b =>
          obtain ⟨a, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq p u
          refine ⟨s, hs, a • b, ?_⟩
          rw [TensorProduct.smul_tmul', smul_eq_mul,
            IsLocalization.mk'_spec' S a ⟨s, hs⟩, Algebra.algebraMap_eq_smul_one,
            TensorProduct.smul_tmul]
        | add x₁ x₂ hx₁ hx₂ =>
          obtain ⟨s₁, hs₁, b₁, h₁⟩ := hx₁
          obtain ⟨s₂, hs₂, b₂, h₂⟩ := hx₂
          refine ⟨s₁ * s₂, Submonoid.mul_mem _ hs₁ hs₂, s₂ • b₁ + s₁ • b₂, ?_⟩
          rw [map_mul, smul_add, mul_comm (algebraMap A₀ S s₁), mul_smul, h₁,
            mul_comm (algebraMap A₀ S s₂), mul_smul, h₂, TensorProduct.tmul_add]
          congr 1
          · rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
              Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
          · rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
              Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      obtain ⟨s, hs, b, hb⟩ := hclear (z₁ - z₂)
      have hψb : algebraMap B₀ T b = 0 := by
        have hψ1 : ψ (1 ⊗ₜ b) = algebraMap B₀ T b := by
          simp only [hψtmul, map_one, one_mul]
        have h0 : ψ (1 ⊗ₜ b) = 0 := by
          rw [← hb]
          have hsmul : (algebraMap A₀ S s) • (z₁ - z₂) =
              (algebraMap A₀ B s) * (z₁ - z₂) := by
            rw [← Algebra.smul_def, IsScalarTower.algebraMap_smul]
          rw [hsmul, map_mul, hz0, mul_zero]
        rw [hψ1] at h0
        exact h0
      obtain ⟨⟨d, hd⟩, hdb⟩ := IsLocalization.exists_of_eq (M := q) (hψb.trans (map_zero _).symm)
      rw [mul_zero] at hdb
      refine ⟨⟨1 ⊗ₜ d, ⟨d, hd, rfl⟩⟩, ?_⟩
      rw [← sub_eq_zero, ← mul_sub]
      obtain ⟨u, hu'⟩ := IsLocalization.map_units S ⟨s, hs⟩
      have hmul0 : (algebraMap A₀ S s) • (((1 : S) ⊗ₜ[A₀] d) * (z₁ - z₂)) = 0 := by
        rw [← mul_smul_comm, hb, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hdb, tmul_zero]
      rw [← hu'] at hmul0
      have := congrArg (fun v : B => (↑u⁻¹ : S) • v) hmul0
      simpa [smul_smul] using this
  exact h1Cotangent_liftBaseChange_injective_of_isStandardSmooth_localization (B := B) M

end HodgeAtoms

/-- For a smooth morphism `e : W ⟶ U`, any `f : U ⟶ V` and `x : W`, with stalks
`R = 𝒪_{V,f(e x)}`, `S = 𝒪_{U,e x}`, `T = 𝒪_{W,x}`, the base change map
`T ⊗[S] H¹(L_{S/R}) → H¹(L_{T/R})` is injective. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.pointwise_smooth_cancellation.stalk_h1_injective"]
theorem stalk_h1_injective {W U V : Scheme.{u}} (e : W ⟶ U) (f : U ⟶ V) [Smooth e] (x : W) :
    letI := (f.stalkMap (e x)).hom.toAlgebra
    letI := (e.stalkMap x).hom.toAlgebra
    letI := ((e.stalkMap x).hom.comp (f.stalkMap (e x)).hom).toAlgebra
    haveI : IsScalarTower (V.presheaf.stalk (f (e x))) (U.presheaf.stalk (e x))
        (W.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq' rfl
    Function.Injective ((Algebra.H1Cotangent.map (V.presheaf.stalk (f (e x)))
      (V.presheaf.stalk (f (e x))) (U.presheaf.stalk (e x)) (W.presheaf.stalk x)).liftBaseChange
        (W.presheaf.stalk x)) := by
  let _ : Algebra (V.presheaf.stalk (f (e x))) (U.presheaf.stalk (e x)) :=
    (f.stalkMap (e x)).hom.toAlgebra
  let _ : Algebra (U.presheaf.stalk (e x)) (W.presheaf.stalk x) :=
    (e.stalkMap x).hom.toAlgebra
  let _ : Algebra (V.presheaf.stalk (f (e x))) (W.presheaf.stalk x) :=
    ((e.stalkMap x).hom.comp (f.stalkMap (e x)).hom).toAlgebra
  have _ : IsScalarTower (V.presheaf.stalk (f (e x))) (U.presheaf.stalk (e x))
      (W.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨U₀, hU₀, W₀, hW₀, hxW₀, hle, hss⟩ := Smooth.exists_isStandardSmooth e x
  have hexU₀ : e x ∈ U₀ := hle hxW₀
  let _ : Algebra Γ(U, U₀) Γ(W, W₀) := (e.appLE U₀ W₀ hle).hom.toAlgebra
  have _ : Algebra.IsStandardSmooth Γ(U, U₀) Γ(W, W₀) := hss.toAlgebra
  let _ : Algebra Γ(U, U₀) (U.presheaf.stalk (e x)) :=
    U.presheaf.algebra_section_stalk ⟨e x, hexU₀⟩
  let _ : Algebra Γ(W, W₀) (W.presheaf.stalk x) :=
    W.presheaf.algebra_section_stalk ⟨x, hxW₀⟩
  let _ : Algebra Γ(U, U₀) (W.presheaf.stalk x) :=
    ((e.stalkMap x).hom.comp (U.presheaf.germ U₀ (e x) hexU₀).hom).toAlgebra
  have _ : IsScalarTower Γ(U, U₀) (U.presheaf.stalk (e x)) (W.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower Γ(U, U₀) Γ(W, W₀) (W.presheaf.stalk x) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    change (e.stalkMap x).hom ((U.presheaf.germ U₀ (e x) hexU₀).hom a) =
      (W.presheaf.germ W₀ x hxW₀).hom ((e.appLE U₀ W₀ hle).hom a)
    have h1 := e.germ_stalkMap U₀ x hexU₀
    have h2 : e.appLE U₀ W₀ hle ≫ W.presheaf.germ W₀ x hxW₀ =
        e.app U₀ ≫ W.presheaf.germ (e ⁻¹ᵁ U₀) x hexU₀ := by
      rw [Scheme.Hom.appLE, Category.assoc, W.presheaf.germ_res (homOfLE hle) x hxW₀]
    have h3 : U.presheaf.germ U₀ (e x) hexU₀ ≫ e.stalkMap x =
        e.appLE U₀ W₀ hle ≫ W.presheaf.germ W₀ x hxW₀ := h1.trans h2.symm
    exact congrArg (fun φ : Γ(U, U₀) ⟶ W.presheaf.stalk x => φ.hom a) h3
  have _ : IsLocalization (hU₀.primeIdealOf ⟨e x, hexU₀⟩).asIdeal.primeCompl
      (U.presheaf.stalk (e x)) := hU₀.isLocalization_stalk ⟨e x, hexU₀⟩
  have _ : IsLocalization (hW₀.primeIdealOf ⟨x, hxW₀⟩).asIdeal.primeCompl
      (W.presheaf.stalk x) := hW₀.isLocalization_stalk ⟨x, hxW₀⟩
  exact HodgeAtoms.h1Cotangent_liftBaseChange_injective_of_localizations
    (hU₀.primeIdealOf ⟨e x, hexU₀⟩).asIdeal.primeCompl
    (hW₀.primeIdealOf ⟨x, hxW₀⟩).asIdeal.primeCompl
