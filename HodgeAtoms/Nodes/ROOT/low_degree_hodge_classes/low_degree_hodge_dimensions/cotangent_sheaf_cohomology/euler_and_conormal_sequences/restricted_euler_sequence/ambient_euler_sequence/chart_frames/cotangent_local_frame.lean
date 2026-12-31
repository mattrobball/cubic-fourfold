module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.AlgebraicGeometry.Modules.Tilde
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import Oka.Algebra.Category.ModuleCat.Sheaf.Free
import Oka.AlgebraicGeometry.Modules.TildeExact

public section

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On each standard projective chart, the native Kähler differential sheaf is free on the differentials of the affine coordinate ratios. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.chart_frames.cotangent_local_frame"]
theorem cotangentLocalFrame :
    ∀ j : Fin 6,
      ∃ e : SheafOfModules.free
          (R := ((Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (MvPolynomial.X j) : Scheme)).ringCatSheaf)
          {i : Fin 6 // i ≠ j} ≅
          (Scheme.Modules.restrictFunctor
            (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (MvPolynomial.X j)).ι).obj
          (letI : ((Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))).Over (Spec (CommRingCat.of ℂ)) := ⟨(Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
              Spec.map (CommRingCat.ofHom
                (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom))⟩; ((Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))).relativeDifferentials ℂ),
        ∀ i : {i : Fin 6 // i ≠ j},
          (Scheme.Modules.restrictAppIso
            (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (MvPolynomial.X j)).ι
            (letI : ((Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))).Over (Spec (CommRingCat.of ℂ)) := ⟨(Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
                Spec.map (CommRingCat.ofHom
                  (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom))⟩; ((Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))).relativeDifferentials ℂ)
            ⊤).hom
            ((e.hom.val.app (Opposite.op ⊤))
              ((SheafOfModules.freeSection
                (R := ((Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                  (MvPolynomial.X j) : Scheme)).ringCatSheaf) i).eval (Opposite.op ⊤))) =
            Eq.mp
              (congrArg
                (fun V : (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).Opens =>
                  (Γ((letI : ((Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))).Over (Spec (CommRingCat.of ℂ)) := ⟨(Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
                      Spec.map (CommRingCat.ofHom
                        (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom))⟩; ((Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))).relativeDifferentials ℂ), V) : Type))
                ((Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                  (MvPolynomial.X j)).ι.image_top_eq_opensRange.trans
                  (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                    (MvPolynomial.X j)).opensRange_ι).symm)
              ((letI : ((Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))).Over (Spec (CommRingCat.of ℂ)) := ⟨(Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
                  Spec.map (CommRingCat.ofHom
                    (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom))⟩; ((Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))).universalDerivation ℂ).d
                (X := Opposite.op (Proj.basicOpen
                  (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X j)))
                ((Proj.basicOpenIsoAway
                  (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                  (MvPolynomial.X j)
                  (m := 1) (f_deg := MvPolynomial.isHomogeneous_X (R := ℂ) j)
                  (hm := by decide)).hom
                  (HomogeneousLocalization.Away.mk
                    (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                    (MvPolynomial.isHomogeneous_X (R := ℂ) j) 1
                    (MvPolynomial.X i.1)
                    (by simpa using MvPolynomial.isHomogeneous_X (R := ℂ) i.1)))) := by
  classical
  intro j
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let P : Scheme := Proj 𝒜
  let : P.Over (Spec (CommRingCat.of ℂ)) :=
    ⟨Proj.toSpecZero 𝒜 ≫
      Spec.map (CommRingCat.ofHom
        (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom)⟩
  let U : P.Opens := Proj.basicOpen 𝒜 (MvPolynomial.X j)
  let I := {i : Fin 6 // i ≠ j}
  have hX : ∀ k : Fin 6, (MvPolynomial.X k : MvPolynomial (Fin 6) ℂ) ∈ 𝒜 1 :=
    fun k => (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X (R := ℂ) k)
  have hXs : ∀ k : Fin 6, (MvPolynomial.X k : MvPolynomial (Fin 6) ℂ) ∈ 𝒜 (1 • 1) := by
    intro k
    simpa using hX k
  have hchart : IsAffineOpen U :=
    Proj.isAffineOpen_basicOpen 𝒜 (MvPolynomial.X j) (hX j) one_pos
  let M : (U : Scheme).Modules :=
    (Scheme.Modules.restrictFunctor U.ι).obj (P.relativeDifferentials ℂ)
  let : Algebra ℂ Γ(P, U) :=
    ((P.baseRingToStructurePresheaf ℂ).app (Opposite.op U)).hom.toAlgebra
  -- Step 1: ℂ-algebra equivalence between MvPolynomial I ℂ and Γ(P, U) sending X i to u_{i,j}
  have hAlg : ∃ eΓ : MvPolynomial I ℂ ≃ₐ[ℂ] Γ(P, U),
      ∀ i : I, eΓ (MvPolynomial.X i) =
        (Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X j) (m := 1)
          (f_deg := hX j) (hm := one_pos)).hom
          (HomogeneousLocalization.Away.mk 𝒜 (hX j) 1 (MvPolynomial.X i.1) (hXs i.1)) := by
    let D : MvPolynomial (Fin 6) ℂ →+* MvPolynomial I ℂ :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun k => if h : k = j then 1 else MvPolynomial.X ⟨k, h⟩)
    have hDj : D (MvPolynomial.X j) = 1 := by simp [D]
    have hDi : ∀ i : I, D (MvPolynomial.X i.1) = MvPolynomial.X i := by
      intro i
      simp [D, i.2]
    have hDu : IsUnit (D (MvPolynomial.X j)) := hDj ▸ isUnit_one
    let L : Localization.Away (MvPolynomial.X j : MvPolynomial (Fin 6) ℂ) →+* MvPolynomial I ℂ :=
      IsLocalization.Away.lift (MvPolynomial.X j) hDu
    let ψ : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j) →+* MvPolynomial I ℂ :=
      L.comp (algebraMap _ (Localization.Away (MvPolynomial.X j)))
    let c : ℂ →+* HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j) :=
      (HomogeneousLocalization.fromZeroRingHom 𝒜 _).comp
        (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom
    let φ : MvPolynomial I ℂ →+* HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j) :=
      MvPolynomial.eval₂Hom c
        (fun i => HomogeneousLocalization.Away.mk 𝒜 (hX j) 1 (MvPolynomial.X i.1) (hXs i.1))
    have hv : ∀ a : 𝒜 0,
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (MvPolynomial.X j)) a).val =
          Localization.mk (a : MvPolynomial (Fin 6) ℂ) 1 := fun _ => rfl
    have hLa : ∀ a : MvPolynomial (Fin 6) ℂ, L (algebraMap _ _ a) = D a :=
      fun _ => IsLocalization.lift_eq _ _
    have hLmk : ∀ (a : MvPolynomial (Fin 6) ℂ) (t : Submonoid.powers (MvPolynomial.X j)),
        L (Localization.mk a t) = D a := by
      intro a t
      have ht : D (t : MvPolynomial (Fin 6) ℂ) = 1 := by
        obtain ⟨k, hk⟩ := t.2
        rw [← hk, map_pow, hDj, one_pow]
      have h : Localization.mk a t *
          algebraMap (MvPolynomial (Fin 6) ℂ)
            (Localization.Away (MvPolynomial.X j)) t = algebraMap _ _ a := by
        rw [Localization.mk_eq_mk']
        exact IsLocalization.mk'_spec _ _ _
      have := congrArg L h
      rw [map_mul, hLa, hLa, ht, mul_one] at this
      exact this
    have hψφ : ψ.comp φ = RingHom.id (MvPolynomial I ℂ) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, φ, c, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_C, ψ, RingHom.id_apply]
        rw [HomogeneousLocalization.algebraMap_apply, hv, hLmk]
        exact (by simp [D] : D (MvPolynomial.C r) = MvPolynomial.C r)
      · intro i
        simp only [RingHom.comp_apply, φ, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, ψ, RingHom.id_apply,
          HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk]
        rw [hLmk, hDi i]
    have hφD : ∀ k : Fin 6,
        φ (D (MvPolynomial.X k)) =
          HomogeneousLocalization.Away.mk 𝒜 (hX j) 1 (MvPolynomial.X k) (hXs k) := by
      intro k
      by_cases hk : k = j
      · subst hk
        rw [hDj, map_one]
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one,
          ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩
      · rw [hDi ⟨k, hk⟩]
        simp [φ]
    have hadj : Algebra.adjoin (𝒜 0)
        (Set.range (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℂ)) = ⊤ := by
      refine eq_top_iff.2 fun p _ => ?_
      induction p using MvPolynomial.induction_on with
      | C r =>
        exact Subalgebra.algebraMap_mem _
          (⟨MvPolynomial.C r, (MvPolynomial.mem_homogeneousSubmodule 0 _).2
            (MvPolynomial.isHomogeneous_C _ r)⟩ : 𝒜 0)
      | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
      | mul_X p k hp => exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨k, rfl⟩)
    have hφψ : φ.comp ψ = RingHom.id (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j)) := by
      refine RingHom.ext fun x => ?_
      have hx : x ∈ (⊤ : Submodule (𝒜 0) (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j))) :=
        trivial
      rw [← HomogeneousLocalization.Away.span_mk_prod_pow_eq_top (hX j)
        (fun k => MvPolynomial.X k) hadj (fun _ => 1) (fun k => hX k)] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, ai, hai, rfl⟩ := hy
        simp only [RingHom.comp_apply, RingHom.id_apply, ψ,
          HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk]
        rw [hLmk, map_prod, map_prod]
        simp only [map_pow, hφD]
        apply (show Function.Injective
          (algebraMap (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j))
            (Localization.Away (MvPolynomial.X j : MvPolynomial (Fin 6) ℂ))) from
              HomogeneousLocalization.val_injective _)
        simp only [map_prod, map_pow, HomogeneousLocalization.algebraMap_apply,
          HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_prod]
        congr 1
        apply Subtype.ext
        simp only [SubmonoidClass.coe_pow, pow_one, Finset.prod_pow_eq_pow_sum]
        congr 1
        simpa using hai
      | zero => simp
      | add y z _ _ hy hz =>
        simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at *
        rw [hy, hz]
      | smul r y _ hy =>
        simp only [RingHom.comp_apply, RingHom.id_apply] at *
        rw [Algebra.smul_def, map_mul, map_mul, hy, HomogeneousLocalization.algebraMap_eq]
        congr 1
        rw [← (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm_apply_apply r]
        have h := congrArg (fun f => f (MvPolynomial.C
          (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ r))) hψφ
        simp only [RingHom.comp_apply, RingHom.id_apply] at h
        have hc : HomogeneousLocalization.fromZeroRingHom _ _
            ((ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm
              (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ r)) =
            φ (MvPolynomial.C (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ r)) := by
          simp [φ, c]
          rfl
        rw [hc, h]
    let eAway : MvPolynomial I ℂ ≃+* HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j) :=
      RingEquiv.ofRingHom φ ψ hφψ hψφ
    let isoAway := Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X j) (m := 1) (f_deg := hX j) (hm := one_pos)
    let eRing : MvPolynomial I ℂ ≃+* Γ(P, U) :=
      eAway.trans isoAway.commRingCatIsoToRingEquiv
    have hcomm : ∀ r : ℂ, eRing (algebraMap ℂ (MvPolynomial I ℂ) r) = algebraMap ℂ Γ(P, U) r := by
      intro r
      have hUcomp : U.ι ≫ (P ↘ Spec (CommRingCat.of ℂ)) =
          Proj.basicOpenToSpec 𝒜 (MvPolynomial.X j) ≫ Spec.map (CommRingCat.ofHom c) := by
        have h1 : Proj.awayι 𝒜 (MvPolynomial.X j) (hX j) one_pos ≫ (P ↘ Spec (CommRingCat.of ℂ)) =
            Spec.map (CommRingCat.ofHom c) := by
          change Proj.awayι 𝒜 (MvPolynomial.X j) (hX j) one_pos ≫
              (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom
                (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom)) =
            Spec.map (CommRingCat.ofHom c)
          rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
          rfl
        have h2 : U.ι = (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X j) (hX j) one_pos).hom ≫
            Proj.awayι 𝒜 (MvPolynomial.X j) (hX j) one_pos := by
          simp [Proj.awayι]
          rfl
        rw [h2, Category.assoc, h1, Proj.basicOpenIsoSpec_hom]
      have hApp : (P.baseRingToStructurePresheaf ℂ).app (Opposite.op U) ≫ U.topIso.inv =
          CommRingCat.ofHom c ≫ Proj.awayToSection 𝒜 (MvPolynomial.X j) ≫ U.topIso.inv := by
        rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, Category.assoc]
        have hL : (P ↘ Spec (CommRingCat.of ℂ)).appLE ⊤ U le_top ≫ U.topIso.inv =
            (U.ι ≫ (P ↘ Spec (CommRingCat.of ℂ))).appTop := by
          rw [Scheme.Hom.comp_appTop]
          have htop : U.ι.appTop = P.presheaf.map U.leTop.op ≫ U.topIso.inv := by
            simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appTop]
            rfl
          rw [htop, ← Category.assoc]
          congr 1
        rw [hL, hUcomp, Scheme.Hom.comp_appTop]
        have hbt : (Proj.basicOpenToSpec 𝒜 (MvPolynomial.X j)).appTop =
            (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection 𝒜 (MvPolynomial.X j) ≫ U.topIso.inv := by
          exact Proj.basicOpenToSpec_app_top 𝒜 (MvPolynomial.X j)
        have hsm : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
            (Spec.map (CommRingCat.ofHom c)).appTop =
            CommRingCat.ofHom c ≫ (Scheme.ΓSpecIso _).inv := by
          exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom c)).symm
        rw [← Category.assoc, hsm, Category.assoc, hbt, Iso.inv_hom_id_assoc]
      have hApp' : (P.baseRingToStructurePresheaf ℂ).app (Opposite.op U) =
          CommRingCat.ofHom c ≫ Proj.awayToSection 𝒜 (MvPolynomial.X j) := by
        rw [← cancel_mono U.topIso.inv, Category.assoc]
        exact hApp
      change isoAway.hom (φ (MvPolynomial.C r)) =
        ((P.baseRingToStructurePresheaf ℂ).app (Opposite.op U)) r
      rw [hApp']
      simp [isoAway, Proj.basicOpenIsoAway_hom, φ]
    refine ⟨AlgEquiv.ofRingEquiv (e := eRing) hcomm, fun i => ?_⟩
    simp [eRing, eAway, φ, isoAway]
    rfl
  obtain ⟨eΓ, heΓ⟩ := hAlg
  -- Step 2: Basis of Γ(P.relativeDifferentials ℂ, U) over Γ(P, U) given by d(u_{i,j})
  have hBasisP : ∃ b₀ : Module.Basis I Γ(P, U) Γ(P.relativeDifferentials ℂ, U),
      ∀ i : I, b₀ i =
        (P.universalDerivation ℂ).d (X := Opposite.op U) (eΓ (MvPolynomial.X i)) := by
    let D' : Derivation ℂ Γ(P, U) (I → Γ(P, U)) :=
      Derivation.mk'
        { toFun := fun a i => eΓ (MvPolynomial.pderiv i (eΓ.symm a))
          map_add' := fun a b => by ext i; simp
          map_smul' := fun r a => by ext i; simp }
        (fun a b => by
          ext i
          simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, map_add,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, AlgEquiv.apply_symm_apply])
    let toFun : Ω[Γ(P, U)⁄ℂ] →ₗ[Γ(P, U)] (I → Γ(P, U)) := D'.liftKaehlerDifferential
    let invFun : (I → Γ(P, U)) →ₗ[Γ(P, U)] Ω[Γ(P, U)⁄ℂ] :=
      { toFun := fun c => ∑ i : I, c i • KaehlerDifferential.D ℂ Γ(P, U) (eΓ (MvPolynomial.X i))
        map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by simp [Finset.smul_sum, mul_smul] }
    have hD'X : ∀ i : I, D' (eΓ (MvPolynomial.X i)) = Pi.single i (1 : Γ(P, U)) := by
      intro i
      ext k
      change eΓ (MvPolynomial.pderiv k (eΓ.symm (eΓ (MvPolynomial.X i)))) =
        Pi.single (M := fun _ => Γ(P, U)) i 1 k
      rw [AlgEquiv.symm_apply_apply, MvPolynomial.pderiv_X]
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki]
    have hright : ∀ c : I → Γ(P, U), toFun (invFun c) = c := by
      intro c
      simp only [toFun, invFun, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        Derivation.liftKaehlerDifferential_comp_D, hD'X]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hleft : ∀ ω : Ω[Γ(P, U)⁄ℂ], invFun (toFun ω) = ω := by
      have hlin : invFun.comp toFun = LinearMap.id := by
        apply (KaehlerDifferential.linearMapEquivDerivation ℂ Γ(P, U)).injective
        ext a
        simp only [KaehlerDifferential.linearMapEquivDerivation_apply_apply, LinearMap.comp_apply,
          LinearMap.id_apply, toFun, Derivation.liftKaehlerDifferential_comp_D]
        obtain ⟨p, rfl⟩ := eΓ.surjective a
        induction p using MvPolynomial.induction_on with
        | C r =>
          have hC : eΓ (MvPolynomial.C r) = algebraMap ℂ Γ(P, U) r := by
            rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
          rw [hC, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
        | add p q hp hq =>
          rw [map_add, map_add, map_add, map_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, map_smul, map_smul, hp]
          congr 1
          simp only [hD'X, invFun, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki
            simp [Pi.single_eq_of_ne hki]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
      intro ω
      exact LinearMap.congr_fun hlin ω
    let eΩ : Ω[Γ(P, U)⁄ℂ] ≃ₗ[Γ(P, U)] (I → Γ(P, U)) :=
      LinearEquiv.ofLinearMap toFun invFun (LinearMap.ext hright) (LinearMap.ext hleft)
    let bΩ : Module.Basis I Γ(P, U) Ω[Γ(P, U)⁄ℂ] := Module.Basis.ofEquivFun eΩ
    have hbΩ : ∀ i : I, bΩ i = KaehlerDifferential.D ℂ Γ(P, U) (eΓ (MvPolynomial.X i)) := by
      intro i
      apply eΩ.injective
      ext k
      change bΩ.equivFun (bΩ i) k = toFun (KaehlerDifferential.D ℂ Γ(P, U) (eΓ (MvPolynomial.X i))) k
      rw [Module.Basis.equivFun_self,
        show toFun (KaehlerDifferential.D ℂ Γ(P, U) (eΓ (MvPolynomial.X i))) =
          D' (eΓ (MvPolynomial.X i)) from Derivation.liftKaehlerDifferential_comp_D D' _,
        hD'X i]
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki, Ne.symm hki]
    let eSec := TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv ℂ P ⟨U, hchart⟩
    refine ⟨bΩ.map eSec, fun i => ?_⟩
    rw [Module.Basis.map_apply, hbΩ i]
    exact TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv_D ℂ P ⟨U, hchart⟩
      (eΓ (MvPolynomial.X i))
  obtain ⟨b₀, hb₀⟩ := hBasisP
  -- Step 3: Basis of Γ(M, ⊤) over Γ(U, ⊤) matching the target formula
  have hUeq : U.ι ''ᵁ ⊤ = U := U.ι.image_top_eq_opensRange.trans U.opensRange_ι
  have hBasisM : ∃ b : Module.Basis I Γ((U : Scheme), ⊤) Γ(M, ⊤),
      ∀ i : I,
        (Scheme.Modules.restrictAppIso U.ι (P.relativeDifferentials ℂ) ⊤).hom (b i) =
          Eq.mp
            (congrArg
              (fun V : P.Opens => (Γ(P.relativeDifferentials ℂ, V) : Type))
              hUeq.symm)
            ((P.universalDerivation ℂ).d (X := Opposite.op U) (eΓ (MvPolynomial.X i))) := by
    have hTransport : ∀ (V : P.Opens) (hV : V = U)
        (bU : Module.Basis I Γ(P, U) Γ(P.relativeDifferentials ℂ, U)),
        ∃ bV : Module.Basis I Γ(P, V) Γ(P.relativeDifferentials ℂ, V),
          ∀ i : I, bV i =
            Eq.mp (congrArg (fun W : P.Opens => (Γ(P.relativeDifferentials ℂ, W) : Type)) hV.symm)
              (bU i) := by
      rintro V rfl bU
      exact ⟨bU, fun _ => rfl⟩
    obtain ⟨bV, hbV⟩ := hTransport (U.ι ''ᵁ ⊤) hUeq b₀
    let rIso : Γ(P, U.ι ''ᵁ ⊤) ≃+* Γ((U : Scheme), ⊤) :=
      (U.ι.appIso ⊤).commRingCatIsoToRingEquiv
    let rApp := Scheme.Modules.restrictAppIso U.ι (P.relativeDifferentials ℂ) ⊤
    let eMod : Γ(M, ⊤) ≃ₗ[Γ((U : Scheme), ⊤)] (I → Γ((U : Scheme), ⊤)) :=
      { toFun := fun x i => rIso (bV.equivFun (rApp.hom x) i)
        invFun := fun c => rApp.inv (bV.equivFun.symm (fun i => rIso.symm (c i)))
        left_inv := fun x => by
          dsimp only
          have : (fun i => rIso.symm (rIso (bV.equivFun (rApp.hom x) i))) =
              bV.equivFun (rApp.hom x) := by
            ext i; exact rIso.symm_apply_apply _
          rw [this, LinearEquiv.symm_apply_apply]
          exact Iso.hom_inv_id_apply rApp x
        right_inv := fun c => by
          dsimp only
          ext i
          rw [Iso.inv_hom_id_apply rApp, LinearEquiv.apply_symm_apply, rIso.apply_symm_apply]
        map_add' := fun x y => by
          ext i
          simp [map_add]
        map_smul' := fun r x => by
          ext i
          have hsmul : rApp.hom (r • x) = (rIso.symm r) • rApp.hom x := by
            exact ConcreteCategory.congr_hom
              (Scheme.Modules.smul_restrictAppIso_hom U.ι (P.relativeDifferentials ℂ) ⊤ r) x
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hsmul, map_smul,
            map_mul, rIso.apply_symm_apply] }
    refine ⟨Module.Basis.ofEquivFun eMod, fun i => ?_⟩
    have hbi : Module.Basis.ofEquivFun eMod i = rApp.inv (bV i) := by
      apply eMod.injective
      ext k
      change (Module.Basis.ofEquivFun eMod).equivFun (Module.Basis.ofEquivFun eMod i) k =
        eMod (rApp.inv (bV i)) k
      rw [Module.Basis.equivFun_self]
      dsimp only [eMod, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Iso.inv_hom_id_apply rApp, Module.Basis.equivFun_self]
      by_cases hki : k = i
      · subst hki; simp
      · simp
    rw [hbi]
    change rApp.hom (rApp.inv (bV i)) = _
    rw [Iso.inv_hom_id_apply rApp, hbV i, hb₀ i]
  obtain ⟨b, hb⟩ := hBasisM
  -- Step 4: Global sections s : I → M.sections with (s i).eval (op ⊤) = b i
  let hTop : Limits.IsTerminal (⊤ : (U : Scheme).Opens) :=
    Limits.IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => rfl)
  let s : I → M.sections := fun i => SheafOfModules.sectionOfTerminal hTop M (b i)
  have hs : ∀ i : I, (s i).eval (Opposite.op ⊤) = b i := by
    intro i
    change M.val.map (hTop.from ⊤).op (b i) = b i
    have h1 : (hTop.from ⊤).op = 𝟙 (Opposite.op ⊤) :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    rw [h1, M.val.map_id]
    rfl
  let f : SheafOfModules.free (R := (U : Scheme).ringCatSheaf) I ⟶ M :=
    (SheafOfModules.freeHomEquiv M).symm s
  have hfapp : ∀ i : I,
      (f.val.app (Opposite.op ⊤))
        ((SheafOfModules.freeSection (R := (U : Scheme).ringCatSheaf) i).eval (Opposite.op ⊤)) =
        b i := by
    intro i
    exact (congrArg (fun t => t.eval (Opposite.op ⊤))
      (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection (M := M) s i)).trans (hs i)
  -- Step 5: f is an isomorphism since U is affine, both sheaves are quasicoherent, and f on ⊤ is bijective
  have hfTopBij : Function.Bijective (f.val.app (Opposite.op ⊤)) := by
    let toR : ((U : Scheme).ringCatSheaf.obj.obj (Opposite.op ⊤)) → Γ((U : Scheme), ⊤) := id
    let fromR : Γ((U : Scheme), ⊤) → ((U : Scheme).ringCatSheaf.obj.obj (Opposite.op ⊤)) := id
    have hfVal : ∀ x, (f.val.app (Opposite.op ⊤)) x =
        ∑ i : I, toR (SheafOfModules.freeEval (R := (U : Scheme).ringCatSheaf)
          (Opposite.op ⊤) x i) • b i := by
      intro x
      refine (SheafOfModules.val_app_eq_sum (Opposite.op ⊤) f x).trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      have hMi : (M.freeHomEquiv f i).eval (Opposite.op ⊤) = b i := by
        exact (congrArg (fun t => t.eval (Opposite.op ⊤))
          (congrFun ((SheafOfModules.freeHomEquiv M).apply_symm_apply s) i)).trans (hs i)
      rw [hMi]
      rfl
    constructor
    · intro x y hxy
      apply SheafOfModules.freeEval_injective (Opposite.op ⊤)
      have hEq : (fun i => toR (SheafOfModules.freeEval (R := (U : Scheme).ringCatSheaf)
            (Opposite.op ⊤) x i)) =
          (fun i => toR (SheafOfModules.freeEval (R := (U : Scheme).ringCatSheaf)
            (Opposite.op ⊤) y i)) := by
        apply b.equivFun.symm.injective
        rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply,
          ← hfVal x, ← hfVal y, hxy]
      exact hEq
    · intro y
      let a : I → ((U : Scheme).ringCatSheaf.obj.obj (Opposite.op ⊤)) := fun i => fromR (b.equivFun y i)
      refine ⟨SheafOfModules.freeEvalSymm (R := (U : Scheme).ringCatSheaf)
        (Opposite.op ⊤) a, ?_⟩
      rw [hfVal]
      have hfe : ∀ i : I,
          toR (SheafOfModules.freeEval (R := (U : Scheme).ringCatSheaf) (Opposite.op ⊤)
            (SheafOfModules.freeEvalSymm (R := (U : Scheme).ringCatSheaf)
              (Opposite.op ⊤) a) i) = b.equivFun y i := by
        intro i
        exact congrArg toR (congrFun (SheafOfModules.freeEval_freeEvalSymm (Opposite.op ⊤) a) i)
      simp_rw [hfe]
      exact b.sum_equivFun y
  have hfIso : IsIso f := by
    let A := CommRingCat.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j))
    let eSpec : (U : Scheme) ≅ Spec A := Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X j) (hX j) one_pos
    let F := Scheme.Modules.restrictFunctor eSpec.inv
    have hEqv : F.IsEquivalence :=
      AlgebraicGeometry.Scheme.Modules.instIsEquivalenceRestrictFunctorHom_oka eSpec.symm
    suffices hFf : IsIso (F.map f) by
      let E := @Functor.asEquivalence _ _ _ _ F hEqv
      have : IsIso (E.functor.map (f : (SheafOfModules.free (R := (U : Scheme).ringCatSheaf) I : (U : Scheme).Modules) ⟶ M)) := hFf
      exact E.fullyFaithfulFunctor.reflectsIsomorphisms.reflects
        (f : (SheafOfModules.free (R := (U : Scheme).ringCatSheaf) I : (U : Scheme).Modules) ⟶ M)
    let F1 := F.obj (SheafOfModules.free (R := (U : Scheme).ringCatSheaf) I)
    let F2 := F.obj M
    let F0 : (Spec A).Modules := SheafOfModules.free (R := (Spec A).ringCatSheaf) I
    let F' : SheafOfModules (U : Scheme).ringCatSheaf ⥤ SheafOfModules (Spec A).ringCatSheaf := F
    have : Limits.PreservesColimits F' :=
      (Scheme.Modules.restrictAdjunction eSpec.inv).leftAdjoint_preservesColimits
    let eFree : F0 ≅ F1 :=
      SheafOfModules.mapFreeIso F' I (Scheme.Modules.restrictUnitIso eSpec.inv).symm
    have h1 : IsIso F1.fromTildeΓ := by
      have hFreeIso : IsIso F0.fromTildeΓ :=
        inferInstanceAs (IsIso (Scheme.Modules.fromTildeΓ (R := A) (SheafOfModules.free.{0} I)))
      have hnatFree : (moduleSpecΓFunctor ⋙ tilde.functor A).map eFree.hom ≫ F1.fromTildeΓ =
          F0.fromTildeΓ ≫ eFree.hom :=
        Scheme.Modules.fromTildeΓNatTrans.naturality eFree.hom
      have hcompFree : IsIso ((moduleSpecΓFunctor ⋙ tilde.functor A).map eFree.hom ≫ F1.fromTildeΓ) := by
        rw [hnatFree]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ hFreeIso eFree.isIso_hom
      have hmapFree : IsIso ((moduleSpecΓFunctor ⋙ tilde.functor A).map eFree.hom) :=
        ((moduleSpecΓFunctor ⋙ tilde.functor A).mapIso eFree).isIso_hom
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hmapFree hcompFree
    have : (P.relativeDifferentials ℂ).IsQuasicoherent :=
      TauCeti.AlgebraicGeometry.isQuasicoherent_relativeDifferentials ℂ P
    have : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor U.ι _
    have : F2.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor eSpec.inv _
    have h2 : IsIso F2.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ F2).mp inferInstance
    have hnat : (tilde.functor A).map (moduleSpecΓFunctor.map (F.map f)) ≫ F2.fromTildeΓ =
        F1.fromTildeΓ ≫ F.map f :=
      Scheme.Modules.fromTildeΓNatTrans.naturality (F.map f)
    have : IsIso (moduleSpecΓFunctor.map (F.map f)) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      have hImTop : eSpec.inv ''ᵁ ⊤ = ⊤ := by
        rw [Scheme.Hom.image_top_eq_opensRange]
        exact Scheme.Hom.opensRange_of_isIso eSpec.inv
      have hMapEq : ∀ (V : (U : Scheme).Opens) (hV : V = ⊤),
          Function.Bijective (f.val.app (Opposite.op V)) := by
        rintro V rfl
        exact hfTopBij
      exact hMapEq (eSpec.inv ''ᵁ ⊤) hImTop
    have htildeIso : IsIso ((tilde.functor A).map (moduleSpecΓFunctor.map (F.map f))) :=
      ((tilde.functor A).mapIso (asIso (moduleSpecΓFunctor.map (F.map f)))).isIso_hom
    have hcomp : IsIso (F1.fromTildeΓ ≫ F.map f) :=
      hnat ▸ (@IsIso.comp_isIso _ _ _ _ _ _ _ htildeIso h2)
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h1 hcomp
  refine ⟨asIso f, fun i => ?_⟩
  change (Scheme.Modules.restrictAppIso U.ι (P.relativeDifferentials ℂ) ⊤).hom
      ((f.val.app (Opposite.op ⊤))
        ((SheafOfModules.freeSection (R := (U : Scheme).ringCatSheaf) i).eval (Opposite.op ⊤))) = _
  rw [hfapp i, hb i, heΓ i]

end
