module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.FieldTheory.IntermediateField.Isomorphic
public import TauCeti.RingTheory.StrictHenselization.Map
import TauCeti.RingTheory.StrictHenselization.ResidueField

public noncomputable section

namespace HodgeAtoms

universe u

/-- Adjusting the source strict-henselization identification by a lifted
automorphism: the transported map `i₂ ∘ θ ∘ i₁⁻¹` of pointed étale colimits has
its own point `φΨ`, an embedding of separable closures over the residue field
of `A`. By normality it differs from the given `φr` by an automorphism `σ` of
the separable closure over `ResidueField A`; lifting `σ` to the strict
henselization of `A` (tag 04GU) and composing `i₁` with that lift makes the
transported point equal to `φr`, without disturbing the base agreements. -/
@[blueprint "strictHenselization_adjust_source_iso"]
theorem strictHenselization_adjust_source_iso {A B : Type u} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] {S T : Type (u + 1)} [CommRing S] [CommRing T]
    (ψ : A →+* B) [IsLocalHom ψ]
    (φr : SeparableClosure (IsLocalRing.ResidueField A) →+*
      SeparableClosure (IsLocalRing.ResidueField B))
    (hφr : φr.comp (algebraMap A (SeparableClosure (IsLocalRing.ResidueField A))) =
      (algebraMap B (SeparableClosure (IsLocalRing.ResidueField B))).comp ψ)
    (ιA : A →+* S) (ιB : B →+* T)
    (i₁ : S ≃+* ↥(TauCeti.StrictHenselization.algebra A
      (SeparableClosure (IsLocalRing.ResidueField A))))
    (i₂ : T ≃+* ↥(TauCeti.StrictHenselization.algebra B
      (SeparableClosure (IsLocalRing.ResidueField B))))
    (θ : S →+* T)
    (lamB : T →+* SeparableClosure (IsLocalRing.ResidueField B))
    (hι₁ : i₁.toRingHom.comp ιA =
      algebraMap A ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))))
    (hι₂ : i₂.toRingHom.comp ιB =
      algebraMap B ↥(TauCeti.StrictHenselization.algebra B
        (SeparableClosure (IsLocalRing.ResidueField B))))
    (hpt₂ : (TauCeti.StrictHenselization.toTarget B
        (SeparableClosure (IsLocalRing.ResidueField B))).toRingHom.comp
          i₂.toRingHom = lamB)
    (hθ : θ.comp ιA = ιB.comp ψ)
    (hΨloc : IsLocalHom (i₂.toRingHom.comp (θ.comp i₁.symm.toRingHom))) :
    ∃ (i₁' : S ≃+* ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))))
      (lamA : S →+* SeparableClosure (IsLocalRing.ResidueField A)),
      i₁'.toRingHom.comp ιA =
        algebraMap A ↥(TauCeti.StrictHenselization.algebra A
          (SeparableClosure (IsLocalRing.ResidueField A))) ∧
      lamA.comp ιA =
        algebraMap A (SeparableClosure (IsLocalRing.ResidueField A)) ∧
      (TauCeti.StrictHenselization.toTarget A
        (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom.comp
          i₁'.toRingHom = lamA ∧
      θ.comp ιA = ιB.comp ψ ∧
      lamB.comp θ = φr.comp lamA ∧
      (TauCeti.StrictHenselization.map ψ φr hφr).comp i₁'.toRingHom =
        i₂.toRingHom.comp θ := by
  have hι₁' : ∀ a : A, i₁.toRingHom (ιA a) =
      algebraMap A ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))) a := by
    intro a
    have h := DFunLike.congr_fun hι₁ a
    simpa using h
  have hι₂' : ∀ b : B, i₂.toRingHom (ιB b) =
      algebraMap B ↥(TauCeti.StrictHenselization.algebra B
        (SeparableClosure (IsLocalRing.ResidueField B))) b := by
    intro b
    have h := DFunLike.congr_fun hι₂ b
    simpa using h
  have hι₁coe : ∀ a : A, i₁ (ιA a) =
      algebraMap A ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))) a :=
    fun a => by simpa using hι₁' a
  have hι₂coe : ∀ b : B, i₂ (ιB b) =
      algebraMap B ↥(TauCeti.StrictHenselization.algebra B
        (SeparableClosure (IsLocalRing.ResidueField B))) b :=
    fun b => by simpa using hι₂' b
  have hsymmcoe : ∀ a : A, i₁.symm (algebraMap A
        ↥(TauCeti.StrictHenselization.algebra A
          (SeparableClosure (IsLocalRing.ResidueField A))) a) = ιA a := by
    intro a
    rw [← hι₁coe a]
    simp
  have hθ' : ∀ a : A, θ (ιA a) = ιB (ψ a) := by
    intro a
    have h := DFunLike.congr_fun hθ a
    simpa using h
  -- The transported map and its agreement over the base rings.
  set Ψ : ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))) →+*
      ↥(TauCeti.StrictHenselization.algebra B
        (SeparableClosure (IsLocalRing.ResidueField B))) :=
    i₂.toRingHom.comp (θ.comp i₁.symm.toRingHom) with hΨdef
  have hΨloc' : IsLocalHom Ψ := hΨloc
  have hΨbase : Ψ.comp (algebraMap A ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A)))) =
      (algebraMap B ↥(TauCeti.StrictHenselization.algebra B
        (SeparableClosure (IsLocalRing.ResidueField B)))).comp ψ := by
    ext a
    simp only [RingHom.comp_apply]
    rw [hΨdef]
    simp only [RingHom.comp_apply]
    have hsymm : i₁.symm.toRingHom (algebraMap A
        ↥(TauCeti.StrictHenselization.algebra A
          (SeparableClosure (IsLocalRing.ResidueField A))) a) = ιA a := by
      rw [← hι₁' a]
      simp
    rw [hsymm, hθ' a, hι₂' (ψ a)]
  haveI : IsLocalHom Ψ := hΨloc'
  -- The point of the transported map, through the residue fields of the
  -- strict henselizations.
  set φΨ : SeparableClosure (IsLocalRing.ResidueField A) →+*
      SeparableClosure (IsLocalRing.ResidueField B) :=
    (TauCeti.StrictHenselization.residueFieldEquiv B
        (SeparableClosure (IsLocalRing.ResidueField B))).toRingHom.comp
      ((IsLocalRing.ResidueField.map Ψ).comp
        (TauCeti.StrictHenselization.residueFieldEquiv A
          (SeparableClosure (IsLocalRing.ResidueField A))).symm.toRingHom) with hφΨdef
  have hφΨ_target : φΨ.comp (TauCeti.StrictHenselization.toTarget A
        (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom =
      (TauCeti.StrictHenselization.toTarget B
        (SeparableClosure (IsLocalRing.ResidueField B))).toRingHom.comp Ψ := by
    ext x
    simp [hφΨdef, IsLocalRing.ResidueField.map_residue]
  have hφΨ_A : φΨ.comp (algebraMap A (SeparableClosure (IsLocalRing.ResidueField A))) =
      (algebraMap B (SeparableClosure (IsLocalRing.ResidueField B))).comp ψ := by
    ext a
    simp only [RingHom.comp_apply]
    have h1 : φΨ (algebraMap A (SeparableClosure (IsLocalRing.ResidueField A)) a) =
        (TauCeti.StrictHenselization.toTarget B
          (SeparableClosure (IsLocalRing.ResidueField B))).toRingHom
          (Ψ (algebraMap A ↥(TauCeti.StrictHenselization.algebra A
            (SeparableClosure (IsLocalRing.ResidueField A))) a)) := by
      have h := DFunLike.congr_fun hφΨ_target
        (algebraMap A ↥(TauCeti.StrictHenselization.algebra A
          (SeparableClosure (IsLocalRing.ResidueField A))) a)
      simp only [RingHom.comp_apply] at h
      have e : (TauCeti.StrictHenselization.toTarget A
          (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom
          (algebraMap A ↥(TauCeti.StrictHenselization.algebra A
            (SeparableClosure (IsLocalRing.ResidueField A))) a) =
          algebraMap A (SeparableClosure (IsLocalRing.ResidueField A)) a := by
        simpa using (TauCeti.StrictHenselization.toTarget A
          (SeparableClosure (IsLocalRing.ResidueField A))).commutes a
      rw [e] at h
      exact h
    rw [h1]
    have h2 := DFunLike.congr_fun hΨbase a
    simp only [RingHom.comp_apply] at h2
    rw [h2]
    simpa using (TauCeti.StrictHenselization.toTarget B
      (SeparableClosure (IsLocalRing.ResidueField B))).commutes (ψ a)
  -- Both points are embeddings over `ResidueField A`.
  letI : Algebra (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) :=
    (IsLocalRing.ResidueField.map ψ).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField A)
      (SeparableClosure (IsLocalRing.ResidueField B)) :=
    ((algebraMap (IsLocalRing.ResidueField B)
      (SeparableClosure (IsLocalRing.ResidueField B))).comp
        (IsLocalRing.ResidueField.map ψ)).toAlgebra
  letI : IsScalarTower (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)
      (SeparableClosure (IsLocalRing.ResidueField B)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have halgΩ : ∀ a : A, algebraMap (IsLocalRing.ResidueField A)
        (SeparableClosure (IsLocalRing.ResidueField A)) (IsLocalRing.residue A a) =
      algebraMap A (SeparableClosure (IsLocalRing.ResidueField A)) a :=
    fun a => IsScalarTower.algebraMap_apply A (IsLocalRing.ResidueField A)
      (SeparableClosure (IsLocalRing.ResidueField A)) a
  have halgΩB : ∀ b : B, algebraMap (IsLocalRing.ResidueField B)
        (SeparableClosure (IsLocalRing.ResidueField B)) (IsLocalRing.residue B b) =
      algebraMap B (SeparableClosure (IsLocalRing.ResidueField B)) b :=
    fun b => IsScalarTower.algebraMap_apply B (IsLocalRing.ResidueField B)
      (SeparableClosure (IsLocalRing.ResidueField B)) b
  have key : ∀ (φ : SeparableClosure (IsLocalRing.ResidueField A) →+*
        SeparableClosure (IsLocalRing.ResidueField B)),
      φ.comp (algebraMap A (SeparableClosure (IsLocalRing.ResidueField A))) =
        (algebraMap B (SeparableClosure (IsLocalRing.ResidueField B))).comp ψ →
      ∀ z : IsLocalRing.ResidueField A,
        φ (algebraMap (IsLocalRing.ResidueField A)
          (SeparableClosure (IsLocalRing.ResidueField A)) z) =
          algebraMap (IsLocalRing.ResidueField A)
            (SeparableClosure (IsLocalRing.ResidueField B)) z := by
    intro φ hφ z
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    rw [halgΩ a]
    have h1 : φ (algebraMap A (SeparableClosure (IsLocalRing.ResidueField A)) a) =
        algebraMap B (SeparableClosure (IsLocalRing.ResidueField B)) (ψ a) := by
      have h := DFunLike.congr_fun hφ a
      simpa using h
    rw [h1, ← halgΩB (ψ a)]
    have h2 : algebraMap (IsLocalRing.ResidueField A)
          (SeparableClosure (IsLocalRing.ResidueField B)) (IsLocalRing.residue A a) =
        algebraMap (IsLocalRing.ResidueField B)
          (SeparableClosure (IsLocalRing.ResidueField B))
            (IsLocalRing.ResidueField.map ψ (IsLocalRing.residue A a)) := rfl
    rw [h2, IsLocalRing.ResidueField.map_residue]
  let fr : SeparableClosure (IsLocalRing.ResidueField A) →ₐ[IsLocalRing.ResidueField A]
      SeparableClosure (IsLocalRing.ResidueField B) :=
    { φr with commutes' := key φr hφr }
  let fΨ : SeparableClosure (IsLocalRing.ResidueField A) →ₐ[IsLocalRing.ResidueField A]
      SeparableClosure (IsLocalRing.ResidueField B) :=
    { φΨ with commutes' := key φΨ hφΨ_A }
  have hRange : fr.fieldRange = fΨ.fieldRange := by
    rw [← IntermediateField.normalClosure_eq_fieldRange fr,
      IntermediateField.normalClosure_eq_fieldRange fΨ]
  -- The automorphism comparing the two embeddings (same image, by normality).
  let er : SeparableClosure (IsLocalRing.ResidueField A) ≃ₐ[IsLocalRing.ResidueField A]
      ↥fr.fieldRange :=
    IntermediateField.algHomFieldRangeEquiv fr.fieldRange ⟨fr, rfl⟩
  let eΨ : SeparableClosure (IsLocalRing.ResidueField A) ≃ₐ[IsLocalRing.ResidueField A]
      ↥fr.fieldRange :=
    IntermediateField.algHomFieldRangeEquiv fr.fieldRange ⟨fΨ, hRange.symm⟩
  let σ : SeparableClosure (IsLocalRing.ResidueField A) ≃ₐ[IsLocalRing.ResidueField A]
      SeparableClosure (IsLocalRing.ResidueField A) := eΨ.trans er.symm
  have hσ : ∀ z, φr (σ z) = φΨ z := by
    intro z
    have h3 : er (σ z) = eΨ z := by simp [σ]
    have h1 : (er (σ z) : SeparableClosure (IsLocalRing.ResidueField B)) = φr (σ z) :=
      IntermediateField.coe_algHomFieldRangeEquiv_apply _ _ _
    have h2 : (eΨ z : SeparableClosure (IsLocalRing.ResidueField B)) = φΨ z :=
      IntermediateField.coe_algHomFieldRangeEquiv_apply _ _ _
    rw [← h1, ← h2, h3]
  have hσA : σ.toRingHom.comp (algebraMap A (SeparableClosure (IsLocalRing.ResidueField A))) =
      (algebraMap A (SeparableClosure (IsLocalRing.ResidueField A))).comp (RingHom.id A) := by
    ext a
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [← halgΩ a]
    simpa using σ.commutes (IsLocalRing.residue A a)
  have hσsymmA : σ.symm.toRingHom.comp
        (algebraMap A (SeparableClosure (IsLocalRing.ResidueField A))) =
      (algebraMap A (SeparableClosure (IsLocalRing.ResidueField A))).comp (RingHom.id A) := by
    ext a
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [← halgΩ a]
    simpa using σ.symm.commutes (IsLocalRing.residue A a)
  -- Lift `σ` to an automorphism of the strict henselization of `A`.
  set α : ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))) →+*
      ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))) :=
    TauCeti.StrictHenselization.map (RingHom.id A) σ.toRingHom hσA with hαdef
  set αinv : ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))) →+*
      ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))) :=
    TauCeti.StrictHenselization.map (RingHom.id A) σ.symm.toRingHom hσsymmA with hαinvdef
  have hα_alg : ∀ a : A, α (algebraMap A ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))) a) =
      algebraMap A ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))) a := by
    intro a
    rw [hαdef]
    simp
  have hαinv_alg : ∀ a : A, αinv (algebraMap A ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))) a) =
      algebraMap A ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))) a := by
    intro a
    rw [hαinvdef]
    simp
  have hα_target : ∀ x, (TauCeti.StrictHenselization.toTarget A
        (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom (α x) =
      σ.toRingHom ((TauCeti.StrictHenselization.toTarget A
        (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom x) := by
    intro x
    rw [hαdef]
    simpa using TauCeti.StrictHenselization.toTarget_map (RingHom.id A) σ.toRingHom hσA x
  have hαinv_target : ∀ x, (TauCeti.StrictHenselization.toTarget A
        (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom (αinv x) =
      σ.symm.toRingHom ((TauCeti.StrictHenselization.toTarget A
        (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom x) := by
    intro x
    rw [hαinvdef]
    simpa using TauCeti.StrictHenselization.toTarget_map (RingHom.id A) σ.symm.toRingHom hσsymmA x
  have hα_left_comp : αinv.comp α = RingHom.id
      ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))) := by
    have huniq := TauCeti.StrictHenselization.map_unique (RingHom.id A)
      (RingHom.id (SeparableClosure (IsLocalRing.ResidueField A))) (by simp)
      (αinv.comp α)
      (by
        ext a
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [hα_alg a, hαinv_alg a])
      (by
        ext x
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [hαinv_target (α x), hα_target x]
        simpa using AlgEquiv.symm_apply_apply σ
          ((TauCeti.StrictHenselization.toTarget A
            (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom x))
    rw [huniq]
    exact TauCeti.StrictHenselization.map_id
  have hα_right_comp : α.comp αinv = RingHom.id
      ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))) := by
    have huniq := TauCeti.StrictHenselization.map_unique (RingHom.id A)
      (RingHom.id (SeparableClosure (IsLocalRing.ResidueField A))) (by simp)
      (α.comp αinv)
      (by
        ext a
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [hαinv_alg a, hα_alg a])
      (by
        ext x
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [hα_target (αinv x), hαinv_target x]
        simpa using AlgEquiv.apply_symm_apply σ
          ((TauCeti.StrictHenselization.toTarget A
            (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom x))
    rw [huniq]
    exact TauCeti.StrictHenselization.map_id
  have hαinv_left : ∀ x, αinv (α x) = x :=
    fun x => DFunLike.congr_fun hα_left_comp x
  have hαinv_right : ∀ x, α (αinv x) = x :=
    fun x => DFunLike.congr_fun hα_right_comp x
  let αe : ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))) ≃+*
      ↥(TauCeti.StrictHenselization.algebra A
        (SeparableClosure (IsLocalRing.ResidueField A))) :=
    { toFun := α
      invFun := αinv
      left_inv := hαinv_left
      right_inv := hαinv_right
      map_mul' := α.map_mul
      map_add' := α.map_add }
  have hαe : ∀ x, αe x = α x := fun x => rfl
  have hαe_symm : ∀ x, αe.symm.toRingHom x = αinv x := fun x => rfl
  -- The adjusted identification and point map.
  let i₁' : S ≃+* ↥(TauCeti.StrictHenselization.algebra A
      (SeparableClosure (IsLocalRing.ResidueField A))) := i₁.trans αe
  let lamA : S →+* SeparableClosure (IsLocalRing.ResidueField A) :=
    (TauCeti.StrictHenselization.toTarget A
      (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom.comp i₁'.toRingHom
  -- Point compatibility of the transported map after adjustment, pointwise.
  have hΨ'point_all : ∀ x, (TauCeti.StrictHenselization.toTarget B
        (SeparableClosure (IsLocalRing.ResidueField B))).toRingHom
        (Ψ (αe.symm.toRingHom x)) =
      φr ((TauCeti.StrictHenselization.toTarget A
        (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom x) := by
    intro x
    have h1 := DFunLike.congr_fun hφΨ_target (αe.symm.toRingHom x)
    simp only [RingHom.comp_apply] at h1
    have h2 : (TauCeti.StrictHenselization.toTarget A
          (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom
          (αe.symm.toRingHom x) =
        σ.symm.toRingHom ((TauCeti.StrictHenselization.toTarget A
          (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom x) := by
      rw [hαe_symm]
      simpa using hαinv_target x
    rw [h2] at h1
    have h4 : φΨ (σ.symm.toRingHom ((TauCeti.StrictHenselization.toTarget A
          (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom x)) =
        φr ((TauCeti.StrictHenselization.toTarget A
          (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom x) := by
      have h := hσ (σ.symm.toRingHom ((TauCeti.StrictHenselization.toTarget A
        (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom x))
      simpa using h.symm
    rw [h4] at h1
    exact h1.symm
  have hsymm' : ∀ a : A, i₁'.symm.toRingHom (algebraMap A
        ↥(TauCeti.StrictHenselization.algebra A
          (SeparableClosure (IsLocalRing.ResidueField A))) a) = ιA a := by
    intro a
    have e2 : i₁'.symm.toRingHom (algebraMap A
          ↥(TauCeti.StrictHenselization.algebra A
            (SeparableClosure (IsLocalRing.ResidueField A))) a) =
        i₁.symm.toRingHom (αe.symm.toRingHom (algebraMap A
          ↥(TauCeti.StrictHenselization.algebra A
            (SeparableClosure (IsLocalRing.ResidueField A))) a)) := rfl
    rw [e2, hαe_symm, hαinv_alg a]
    simpa using hsymmcoe a
  have hΨ'base : (i₂.toRingHom.comp (θ.comp i₁'.symm.toRingHom)).comp
        (algebraMap A ↥(TauCeti.StrictHenselization.algebra A
          (SeparableClosure (IsLocalRing.ResidueField A)))) =
      (algebraMap B ↥(TauCeti.StrictHenselization.algebra B
        (SeparableClosure (IsLocalRing.ResidueField B)))).comp ψ := by
    ext a
    simp only [RingHom.comp_apply]
    rw [hsymm' a, hθ' a, hι₂' (ψ a)]
  have hΨ'point : (TauCeti.StrictHenselization.toTarget B
        (SeparableClosure (IsLocalRing.ResidueField B))).toRingHom.comp
          (i₂.toRingHom.comp (θ.comp i₁'.symm.toRingHom)) =
      φr.comp (TauCeti.StrictHenselization.toTarget A
        (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom := by
    ext x
    simp only [RingHom.comp_apply]
    have e2 : i₂.toRingHom (θ (i₁'.symm.toRingHom x)) =
        Ψ (αe.symm.toRingHom x) := by
      have e1 : i₁'.symm.toRingHom x =
          i₁.symm.toRingHom (αe.symm.toRingHom x) := rfl
      rw [e1, hΨdef]
      simp
    rw [e2]
    simpa using hΨ'point_all x
  have huniq := TauCeti.StrictHenselization.map_unique ψ φr hφr
    (i₂.toRingHom.comp (θ.comp i₁'.symm.toRingHom)) hΨ'base hΨ'point
  refine ⟨i₁', lamA, ?_, ?_, rfl, hθ, ?_, ?_⟩
  · ext a
    simp only [RingHom.comp_apply]
    have e1 : i₁'.toRingHom (ιA a) =
        αe (i₁.toRingHom (ιA a)) := rfl
    rw [e1, hι₁' a, hαe, hα_alg]
  · ext a
    simp only [RingHom.comp_apply]
    have e1 : lamA (ιA a) =
        (TauCeti.StrictHenselization.toTarget A
          (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom (i₁'.toRingHom (ιA a)) :=
      rfl
    rw [e1]
    have e2 : i₁'.toRingHom (ιA a) =
        algebraMap A ↥(TauCeti.StrictHenselization.algebra A
          (SeparableClosure (IsLocalRing.ResidueField A))) a := by
      have e3 : i₁'.toRingHom (ιA a) = αe (i₁.toRingHom (ιA a)) := rfl
      rw [e3, hι₁' a, hαe, hα_alg]
    rw [e2]
    simpa using (TauCeti.StrictHenselization.toTarget A
      (SeparableClosure (IsLocalRing.ResidueField A))).commutes a
  · ext s
    simp only [RingHom.comp_apply]
    have e1 : lamB (θ s) =
        (TauCeti.StrictHenselization.toTarget B
          (SeparableClosure (IsLocalRing.ResidueField B))).toRingHom
            (i₂.toRingHom (θ s)) := by
      have h := DFunLike.congr_fun hpt₂ (θ s)
      simpa using h.symm
    have e2 : i₂.toRingHom (θ s) = Ψ (i₁.toRingHom s) := by
      rw [hΨdef]
      simp
    have e3 : lamA s =
        (TauCeti.StrictHenselization.toTarget A
          (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom (i₁'.toRingHom s) := rfl
    have e4 : i₁.toRingHom s = αe.symm.toRingHom (i₁'.toRingHom s) := by
      simp [i₁']
    rw [e1, e2, e4, hΨ'point_all, e3]
  · ext s
    simp only [RingHom.comp_apply]
    have e1 : (TauCeti.StrictHenselization.map ψ φr hφr) (i₁'.toRingHom s) =
        i₂.toRingHom (θ s) := by
      rw [← huniq]
      simp
    exact e1

end HodgeAtoms
