module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Isogeny
import TauCeti.RingTheory.Flat.FractionRing
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
import Mathlib.CategoryTheory.Triangulated.Adjunction
public import TauCeti.RingTheory.RegularLocalRing.Basic

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

local notation "Characters" n:max => TauCeti.SplitTorus.characterGroup (ULift (Fin n))
local notation "Lattice" n:max => Additive (Characters n)

/-- The lattice and coefficient ring side of the isogeny comparison for a morphism of
diagonalizable groups given by a homomorphism of character groups: the induced lattice map is
injective with bijective rationalization, and it induces an isomorphism of rational Chow
coefficient rings, compatible with the character localization. -/
theorem isogenyCoefficientRing_facts {k : Type u} [Field k] {r s : ℕ}
    (f : Characters r ⟶ Characters s)
    (hρ : TauCeti.GroupScheme.IsIsogeny (DiagonalizableGroup.groupSchemeMap k f)) :
    Function.Bijective
        ((f.hom.hom.toAdditive.toIntLinearMap : Lattice r →ₗ[ℤ] Lattice s).baseChange ℚ).toFun ∧
      ∃ (eA : EquivariantChowCoefficients.{u} r ≃ₐ[ℚ] EquivariantChowCoefficients.{u} s)
        (eLoc : Localization (equivariantChowDenominators.{u} r) ≃+*
          Localization (equivariantChowDenominators.{u} s)),
        (∀ χ : Lattice r,
          eA (equivariantChowCharacterGenerator χ) =
            equivariantChowCharacterGenerator (f.hom.hom.toAdditive.toIntLinearMap χ)) ∧
        (∀ c : EquivariantChowCoefficients.{u} r,
          eLoc (algebraMap (EquivariantChowCoefficients.{u} r)
              (Localization (equivariantChowDenominators.{u} r)) c) =
            algebraMap (EquivariantChowCoefficients.{u} s)
              (Localization (equivariantChowDenominators.{u} s)) (eA c)) := by
  classical
  let p : Characters r →* Characters s := f.hom.hom
  have hHopf : CommHopfAlgCat.IsCentralIsogeny
      (_root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k p)) := by
    have h := hρ
    rw [DiagonalizableGroup.groupSchemeMap_def] at h
    have hIso : CommHopfAlgCat.IsIsogeny (DiagonalizableGroup.coordinateMap k f).hom := by
      apply (CommHopfAlgCat.isIsogeny_iff_isIsogeny_hopfSpec_map _).mpr
      exact ((GroupScheme.isogenies _).cancel_right_of_respectsIso _ _).mp
        (((GroupScheme.isogenies _).cancel_left_of_respectsIso _ _).mp h)
    rw [CommHopfAlgCat.isCentralIsogeny_iff]
    exact ⟨hIso.finite, hIso.faithfullyFlat,
      (HopfIdeal.isCentral_bot_iff_isCocomm.mpr inferInstance).mono bot_le⟩
  obtain ⟨hp, hquot⟩ := (DiagonalizableGroup.isCentralIsogeny_mapDomainBialgHom_iff k p).mp hHopf
  let : Finite (Characters s ⧸ p.range) := hquot
  let n := Nat.card (Characters s ⧸ p.range)
  have hn : n ≠ 0 := Nat.ne_of_gt Nat.card_pos
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let L : Lattice r →ₗ[ℤ] Lattice s := p.toAdditive.toIntLinearMap
  have hL : Function.Injective L := hp
  have hmultiple (χ : Lattice s) : ∃ ψ : Lattice r, L ψ = n • χ := by
    have hmem : (Additive.toMul χ : Characters s) ^ n ∈ p.range := by
      apply (QuotientGroup.eq_one_iff _).mp
      change (QuotientGroup.mk' p.range) ((Additive.toMul χ : Characters s) ^ n) = 1
      rw [map_pow]
      exact pow_card_eq_one'
    exact hmem
  let charHom {t : ℕ} (m : Characters t) :
      DiagonalizableGroup.multiplicativeCharacterGroup ⟶ Characters t :=
    FGCommGrpCat.ofHom (DiagonalizableGroup.uliftZPowersMulEquiv _ m)
  have charHom_comp (m : Characters r) : charHom m ≫ f = charHom (p m) := by
    change FGCommGrpCat.ofHom (DiagonalizableGroup.uliftZPowersMulEquiv _ m) ≫ f =
      FGCommGrpCat.ofHom (DiagonalizableGroup.uliftZPowersMulEquiv _ (p m))
    apply FGCommGrpCat.hom_ext
    simp only [FGCommGrpCat.hom_hom_comp, FGCommGrpCat.hom_hom_ofHom]
    apply (DiagonalizableGroup.uliftZPowersMulEquiv (Characters s)).symm.injective
    simp only [DiagonalizableGroup.uliftZPowersMulEquiv_symm_apply, MonoidHom.comp_apply,
      DiagonalizableGroup.uliftZPowersMulEquiv_apply, toAdd_ofAdd, zpow_one]
    rfl
  have hcharacter (χ : ULift.{u} (Fin r) →₀ ℤ) :
      DiagonalizableGroup.groupSchemeMap k f ≫ SplitTorus.characterGroupSchemeMap (R := k) χ =
        DiagonalizableGroup.characterGroupSchemeMap (R := k) (Characters s)
          (p (Multiplicative.ofAdd χ)) := by
    let m : Characters r := Multiplicative.ofAdd χ
    have hχ : SplitTorus.characterGroupSchemeMap (R := k) χ =
        DiagonalizableGroup.groupSchemeMap k (charHom m) :=
      (SplitTorus.characterGroupSchemeMap_def χ).trans
        (DiagonalizableGroup.characterGroupSchemeMap_def (Characters r) m)
    calc
      _ = DiagonalizableGroup.groupSchemeMap k f ≫
          DiagonalizableGroup.groupSchemeMap k (charHom m) := by rw [hχ]
      _ = DiagonalizableGroup.groupSchemeMap k (charHom m ≫ f) :=
        (DiagonalizableGroup.groupSchemeMap_comp k (charHom m) f).symm
      _ = DiagonalizableGroup.groupSchemeMap k (charHom (p m)) :=
        congrArg (DiagonalizableGroup.groupSchemeMap k) (charHom_comp m)
      _ = _ := (DiagonalizableGroup.characterGroupSchemeMap_def (R := k) _ _).symm
  -- The order of the cokernel clears the denominators in the rationalized character map.
  have transfer (q : ℚ) (χ : Lattice s) :
      q ⊗ₜ[ℤ] (n • χ) = ((n : ℚ) * q) ⊗ₜ[ℤ] χ := by
    rw [← Nat.cast_smul_eq_nsmul ℤ, TensorProduct.tmul_smul,
      Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℚ]
    rfl
  have hsurj : Function.Surjective (L.baseChange ℚ) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul q χ =>
      obtain ⟨ψ, hψ⟩ := hmultiple χ
      refine ⟨(q / (n : ℚ)) ⊗ₜ[ℤ] ψ, ?_⟩
      rw [LinearMap.baseChange_tmul, hψ, transfer, mul_div_cancel₀ _ hnQ]
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
  let eQ := LinearEquiv.ofBijective (L.baseChange ℚ)
    ⟨Module.Flat.lTensor_preserves_injective_linearMap L hL, hsurj⟩
  let A := EquivariantChowCoefficients.{u} r
  let B := EquivariantChowCoefficients.{u} s
  let Ar := Localization (equivariantChowDenominators.{u} r)
  let Bs := Localization (equivariantChowDenominators.{u} s)
  let F : A →ₐ[ℚ] B := SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℚ _).comp eQ.toLinearMap)
  let G : B →ₐ[ℚ] A := SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℚ _).comp eQ.symm.toLinearMap)
  have hF (v : ℚ ⊗[ℤ] Lattice r) :
      F (SymmetricAlgebra.ι ℚ _ v) = SymmetricAlgebra.ι ℚ _ (eQ v) :=
    SymmetricAlgebra.lift_ι_apply _ _
  have hG (v : ℚ ⊗[ℤ] Lattice s) :
      G (SymmetricAlgebra.ι ℚ _ v) = SymmetricAlgebra.ι ℚ _ (eQ.symm v) :=
    SymmetricAlgebra.lift_ι_apply _ _
  let eA : A ≃ₐ[ℚ] B := AlgEquiv.ofAlgHom F G
    (by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro v
      change F (G (SymmetricAlgebra.ι ℚ _ v)) = SymmetricAlgebra.ι ℚ _ v
      rw [hG, hF, eQ.apply_symm_apply])
    (by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro v
      change G (F (SymmetricAlgebra.ι ℚ _ v)) = SymmetricAlgebra.ι ℚ _ v
      rw [hF, hG, eQ.symm_apply_apply])
  have hgen (χ : Lattice r) :
      eA (equivariantChowCharacterGenerator χ) = equivariantChowCharacterGenerator (L χ) := by
    change F (SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] χ)) =
      SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] L χ)
    rw [hF]
    change SymmetricAlgebra.ι ℚ _ ((L.baseChange ℚ) ((1 : ℚ) ⊗ₜ[ℤ] χ)) = _
    rw [LinearMap.baseChange_tmul]
  have denominator {t : ℕ} (χ : Lattice t) (hχ : χ ≠ 0) :
      equivariantChowCharacterGenerator χ ∈ equivariantChowDenominators.{u} t :=
    Submonoid.subset_closure ⟨χ, hχ, rfl⟩
  have onDenominators {t : ℕ} {C : Type u} [CommRing C]
      (g : EquivariantChowCoefficients.{u} t →+* C)
      (hg : ∀ χ : Lattice t, χ ≠ 0 → IsUnit (g (equivariantChowCharacterGenerator χ))) :
      ∀ a : equivariantChowDenominators.{u} t, IsUnit (g a) := by
    rintro ⟨a, ha⟩
    induction ha using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨χ, hχ, rfl⟩ := hx
      exact hg χ hχ
    | one => simp
    | mul x y _ _ hx hy => exact (map_mul g x y).symm ▸ hx.mul hy
  let forward := (algebraMap B Bs).comp eA.toRingHom
  let backward := (algebraMap A Ar).comp eA.symm.toRingHom
  have hforward : ∀ a : equivariantChowDenominators.{u} r, IsUnit (forward a) := by
    apply onDenominators forward
    intro χ hχ
    have hne : L χ ≠ 0 := fun h => hχ (hL (h.trans (map_zero L).symm))
    change IsUnit (algebraMap B Bs (eA (equivariantChowCharacterGenerator χ)))
    rw [hgen]
    exact IsLocalization.map_units Bs ⟨_, denominator _ hne⟩
  -- A nonzero character on the source has a nonzero integral multiple in the image.
  have hbackward : ∀ a : equivariantChowDenominators.{u} s, IsUnit (backward a) := by
    apply onDenominators backward
    intro χ hχ
    obtain ⟨ψ, hψ⟩ := hmultiple χ
    have hψne : ψ ≠ 0 := by
      intro hz
      have hzero : n • χ = 0 := by rw [← hψ, hz, map_zero]
      exact hχ ((nsmul_right_injective hn) (hzero.trans (nsmul_zero n).symm))
    have hscaled : eA (equivariantChowCharacterGenerator ψ) =
        algebraMap ℚ B (n : ℚ) * equivariantChowCharacterGenerator χ := by
      have htmul : (1 : ℚ) ⊗ₜ[ℤ] (n • χ) = (n : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] χ) := by
        rw [TensorProduct.smul_tmul']
        exact transfer 1 χ
      rw [hgen, hψ]
      change SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] (n • χ)) =
        algebraMap ℚ B (n : ℚ) * SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] χ)
      rw [htmul, map_smul]
      exact Algebra.smul_def _ _
    have hclear : backward (equivariantChowCharacterGenerator χ) =
        backward (algebraMap ℚ B (n : ℚ)⁻¹) *
          algebraMap A Ar (equivariantChowCharacterGenerator ψ) := by
      have hproduct : algebraMap ℚ B (n : ℚ)⁻¹ *
          eA (equivariantChowCharacterGenerator ψ) = equivariantChowCharacterGenerator χ := by
        rw [hscaled, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hnQ, map_one, one_mul]
      rw [← hproduct, map_mul]
      simp [backward]
    rw [hclear]
    exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero hnQ)).map
      (backward.comp (algebraMap ℚ B))).mul
      (IsLocalization.map_units Ar ⟨_, denominator ψ hψne⟩)
  -- Both lifts extend their coefficient maps, so they are inverse by localization extensionality.
  let toLoc : Ar →+* Bs := IsLocalization.lift hforward
  let fromLoc : Bs →+* Ar := IsLocalization.lift hbackward
  have hto (a : A) : toLoc (algebraMap A Ar a) = forward a :=
    IsLocalization.lift_eq hforward a
  have hfrom (b : B) : fromLoc (algebraMap B Bs b) = backward b :=
    IsLocalization.lift_eq hbackward b
  let e := RingEquiv.ofRingHom toLoc fromLoc
    (by
      apply IsLocalization.ringHom_ext (equivariantChowDenominators.{u} s)
      apply RingHom.ext
      intro a
      change toLoc (fromLoc (algebraMap B Bs a)) = algebraMap B Bs a
      rw [hfrom]
      change toLoc (algebraMap A Ar (eA.symm a)) = _
      rw [hto]
      change algebraMap B Bs (eA (eA.symm a)) = _
      rw [eA.apply_symm_apply])
    (by
      apply IsLocalization.ringHom_ext (equivariantChowDenominators.{u} r)
      apply RingHom.ext
      intro a
      change fromLoc (toLoc (algebraMap A Ar a)) = algebraMap A Ar a
      rw [hto]
      change fromLoc (algebraMap B Bs (eA a)) = _
      rw [hfrom]
      change algebraMap A Ar (eA.symm (eA a)) = _
      rw [eA.symm_apply_apply])
  exact ⟨⟨Module.Flat.lTensor_preserves_injective_linearMap L hL, hsurj⟩, eA, e,
    hgen, fun c => hto c⟩

/-- An isogeny of split tori extends pullback of characters to an isomorphism of their
character-localized rational Chow coefficient rings. -/
theorem localizedEquivariantChowIsogenyCoefficientRing {k : Type u} [Field k] {r s : ℕ}
    (ρ : TauCeti.SplitTorus.groupScheme k (ULift (Fin s)) ⟶
      TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
    (hρ : TauCeti.GroupScheme.IsIsogeny ρ) :
    ∃ e : Localization (equivariantChowDenominators.{u} r) ≃+*
        Localization (equivariantChowDenominators.{u} s),
      ∀ (χ : ULift.{u} (Fin r) →₀ ℤ) (χ' : ULift.{u} (Fin s) →₀ ℤ),
        ρ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := k) χ =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := k) χ' →
        e (algebraMap (EquivariantChowCoefficients.{u} r) ((Localization (equivariantChowDenominators.{u} r)))
          (equivariantChowCharacterGenerator (r := r) χ)) =
        algebraMap (EquivariantChowCoefficients.{u} s) ((Localization (equivariantChowDenominators.{u} s)))
          (equivariantChowCharacterGenerator (r := s) χ') := by
  classical
  -- Recover the lattice map contravariantly from the given scheme morphism.
  let sourceComparison := DiagonalizableGroup.schemeFunctor_obj k (op (Characters s))
  let targetComparison := DiagonalizableGroup.schemeFunctor_obj k (op (Characters r))
  let full := DiagonalizableGroup.fullyFaithfulSchemeFunctor k
  let arrow := eqToHom sourceComparison ≫ ρ ≫ eqToHom targetComparison.symm
  let f : Characters r ⟶ Characters s := (full.preimage arrow).unop
  have hf : DiagonalizableGroup.groupSchemeMap k f = ρ := by
    have h := full.map_preimage arrow
    rw [DiagonalizableGroup.schemeFunctor_map] at h
    exact (cancel_epi (eqToHom sourceComparison)).mp
      ((cancel_mono (eqToHom targetComparison.symm)).mp (by
        simpa only [Category.assoc, arrow, f] using h))
  have hρf : TauCeti.GroupScheme.IsIsogeny (DiagonalizableGroup.groupSchemeMap k f) := by
    rw [hf]; exact hρ
  obtain ⟨-, eA, e, hgen, hcompat⟩ := isogenyCoefficientRing_facts f hρf
  let p : Characters r →* Characters s := f.hom.hom
  let L : Lattice r →ₗ[ℤ] Lattice s := p.toAdditive.toIntLinearMap
  let charHom {t : ℕ} (m : Characters t) :
      DiagonalizableGroup.multiplicativeCharacterGroup ⟶ Characters t :=
    FGCommGrpCat.ofHom (DiagonalizableGroup.uliftZPowersMulEquiv _ m)
  have charHom_comp (m : Characters r) : charHom m ≫ f = charHom (p m) := by
    change FGCommGrpCat.ofHom (DiagonalizableGroup.uliftZPowersMulEquiv _ m) ≫ f =
      FGCommGrpCat.ofHom (DiagonalizableGroup.uliftZPowersMulEquiv _ (p m))
    apply FGCommGrpCat.hom_ext
    simp only [FGCommGrpCat.hom_hom_comp, FGCommGrpCat.hom_hom_ofHom]
    apply (DiagonalizableGroup.uliftZPowersMulEquiv (Characters s)).symm.injective
    simp only [DiagonalizableGroup.uliftZPowersMulEquiv_symm_apply, MonoidHom.comp_apply,
      DiagonalizableGroup.uliftZPowersMulEquiv_apply, toAdd_ofAdd, zpow_one]
    rfl
  have hcharacter (χ : ULift.{u} (Fin r) →₀ ℤ) :
      ρ ≫ SplitTorus.characterGroupSchemeMap (R := k) χ =
        DiagonalizableGroup.characterGroupSchemeMap (R := k) (Characters s)
          (p (Multiplicative.ofAdd χ)) := by
    let m : Characters r := Multiplicative.ofAdd χ
    have hχ : SplitTorus.characterGroupSchemeMap (R := k) χ =
        DiagonalizableGroup.groupSchemeMap k (charHom m) :=
      (SplitTorus.characterGroupSchemeMap_def χ).trans
        (DiagonalizableGroup.characterGroupSchemeMap_def (Characters r) m)
    calc
      _ = DiagonalizableGroup.groupSchemeMap k f ≫
          DiagonalizableGroup.groupSchemeMap k (charHom m) :=
        congrArg₂ (fun f g => f ≫ g) hf.symm hχ
      _ = DiagonalizableGroup.groupSchemeMap k (charHom m ≫ f) :=
        (DiagonalizableGroup.groupSchemeMap_comp k (charHom m) f).symm
      _ = DiagonalizableGroup.groupSchemeMap k (charHom (p m)) :=
        congrArg (DiagonalizableGroup.groupSchemeMap k) (charHom_comp m)
      _ = _ := (DiagonalizableGroup.characterGroupSchemeMap_def (R := k) _ _).symm
  refine ⟨e, fun χ χ' hχ => ?_⟩
  let χr : Lattice r := Additive.ofMul (Multiplicative.ofAdd χ)
  let χs : Lattice s := Additive.ofMul (Multiplicative.ofAdd χ')
  have hχ' : L χr = χs := by
    have h := (hcharacter χ).symm.trans (hχ.trans (SplitTorus.characterGroupSchemeMap_def χ'))
    have hpχ := DiagonalizableGroup.characterGroupSchemeMap_injective
      (R := k) (Characters s) h
    change Additive.ofMul (p (Multiplicative.ofAdd χ)) =
      Additive.ofMul (Multiplicative.ofAdd χ')
    exact congrArg (Additive.ofMul : Characters s ≃ Lattice s) hpχ
  change e (algebraMap (EquivariantChowCoefficients.{u} r)
      (Localization (equivariantChowDenominators.{u} r))
      (equivariantChowCharacterGenerator (r := r) χr)) =
    algebraMap (EquivariantChowCoefficients.{u} s)
      (Localization (equivariantChowDenominators.{u} s))
      (equivariantChowCharacterGenerator (r := s) χs)
  rw [hcompat (equivariantChowCharacterGenerator χr), hgen χr, hχ']

end HodgeAtoms.Stack
