module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import Hironaka.Scheme.IdealSheaf.StalkIdeal
public import Hironaka.Scheme.Smooth.EtaleCoordinates
import Mathlib.RingTheory.Etale.Kaehler

public section

open CategoryTheory AlgebraicGeometry KaehlerDifferential

/-- A differential frame on the localization at a principal open gives the
same frame over the section algebra of that basic open. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.local_conditions_survive_shrinking.specified_differential_frame_neighborhood.localized_frame_basis_on_basic_open"]
theorem localized_frame_basis_on_basic_open
    {R : Type*} [CommRing R] (X : Scheme) (f : X ⟶ Spec (.of R))
    (A : X.affineOpens) (s : Γ(X, A.1))
    {ι : Type*} (F : ι → Γ(X, A.1))
    (hF : letI := f.hironaka_sectionsAlgebra A.1
      ∃ b : Module.Basis ι (Localization (.powers s))
          (LocalizedModule.Away s Ω[Γ(X, A.1)⁄R]),
        ∀ j, b j = LocalizedModule.mk
          (D R Γ(X, A.1) (F j)) 1) :
    let P := X.basicOpen s
    letI := f.hironaka_sectionsAlgebra P
    ∃ b : Module.Basis ι Γ(X, P) Ω[Γ(X, P)⁄R],
      ∀ j, b j = D R Γ(X, P)
        (X.presheaf.map (homOfLE (X.basicOpen_le s)).op (F j)) := by
  classical
  intro P
  let _ : Algebra R Γ(X, A.1) := f.hironaka_sectionsAlgebra A.1
  let _ : Algebra R Γ(X, P) := f.hironaka_sectionsAlgebra P
  let _ : Algebra Γ(X, A.1) Γ(X, P) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
  have : IsScalarTower R Γ(X, A.1) Γ(X, P) := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    have e := Scheme.Hom.appLE_map f (U := ⊤) (V := A.1) (V' := P) le_top
      (homOfLE (X.basicOpen_le s)).op
    change ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ P le_top).hom =
      (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.comp
        ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ A.1 le_top).hom
    rw [← CommRingCat.hom_comp, Category.assoc, e]
  have hloc : IsLocalization.Away s Γ(X, P) := A.2.isLocalization_basicOpen s
  obtain ⟨b, hb⟩ := hF
  let eR : Localization (.powers s) ≃ₐ[Γ(X, A.1)] Γ(X, P) :=
    IsLocalization.algEquiv (.powers s) (Localization (.powers s)) Γ(X, P)
  have : IsLocalizedModule (.powers s) (KaehlerDifferential.map R R Γ(X, A.1) Γ(X, P)) :=
    KaehlerDifferential.isLocalizedModule_map R Γ(X, A.1) Γ(X, P) (.powers s)
  let φ : LocalizedModule (.powers s) Ω[Γ(X, A.1)⁄R] ≃ₗ[Γ(X, A.1)] Ω[Γ(X, P)⁄R] :=
    IsLocalizedModule.iso (.powers s) (KaehlerDifferential.map R R Γ(X, A.1) Γ(X, P))
  have hφ_smul : ∀ (r : Localization (.powers s)) (m : LocalizedModule (.powers s) Ω[Γ(X, A.1)⁄R]),
      φ (r • m) = eR r • φ m := by
    intro r m
    obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq (.powers s) r
    have hu : IsUnit (algebraMap Γ(X, A.1) Γ(X, P) t.1) := IsLocalization.map_units Γ(X, P) t
    have hmul : algebraMap Γ(X, A.1) Γ(X, P) t.1 • φ (IsLocalization.mk' (Localization (.powers s)) a t • m) =
        algebraMap Γ(X, A.1) Γ(X, P) t.1 • (eR (IsLocalization.mk' (Localization (.powers s)) a t) • φ m) := by
      have h1 : algebraMap Γ(X, A.1) Γ(X, P) t.1 •
            φ (IsLocalization.mk' (Localization (.powers s)) a t • m) =
          φ (t.1 • (IsLocalization.mk' (Localization (.powers s)) a t • m)) := by
        rw [algebraMap_smul, ← map_smul]
      have h2 : t.1 • (IsLocalization.mk' (Localization (.powers s)) a t • m) = a • m := by
        rw [← smul_assoc, Algebra.smul_def, IsLocalization.mk'_spec' (Localization (.powers s)) a t,
          algebraMap_smul]
      have h3 : algebraMap Γ(X, A.1) Γ(X, P) t.1 *
            eR (IsLocalization.mk' (Localization (.powers s)) a t) =
          algebraMap Γ(X, A.1) Γ(X, P) a := by
        rw [← eR.commutes, ← map_mul, IsLocalization.mk'_spec' (Localization (.powers s)) a t,
          eR.commutes]
      rw [h1, h2, map_smul, smul_smul, h3, algebraMap_smul]
    obtain ⟨u, hu_eq⟩ := hu
    have h4 := congrArg (fun z : Ω[Γ(X, P)⁄R] => (u⁻¹ : Γ(X, P)ˣ) • z) hmul
    simp only [← hu_eq, Units.smul_def, smul_smul, ← mul_assoc, Units.inv_mul, one_mul, one_smul] at h4
    exact h4
  have hφ_symm_smul : ∀ (c : Γ(X, P)) (x : Ω[Γ(X, P)⁄R]),
      φ.symm (c • x) = eR.symm c • φ.symm x := by
    intro c x
    apply φ.injective
    rw [φ.apply_symm_apply, hφ_smul, eR.apply_symm_apply, φ.apply_symm_apply]
  let repr : Ω[Γ(X, P)⁄R] ≃ₗ[Γ(X, P)] (ι →₀ Γ(X, P)) :=
    { toFun := fun x => (b.repr (φ.symm x)).mapRange eR (map_zero eR)
      invFun := fun v => φ (b.repr.symm (v.mapRange eR.symm (map_zero eR.symm)))
      left_inv := fun x => by
        dsimp only
        have h : ((b.repr (φ.symm x)).mapRange eR (map_zero eR)).mapRange eR.symm
            (map_zero eR.symm) = b.repr (φ.symm x) := by
          ext j; simp
        rw [h, b.repr.symm_apply_apply, φ.apply_symm_apply]
      right_inv := fun v => by
        ext j
        simp [Finsupp.mapRange_apply]
      map_add' := fun x y => by
        ext j
        simp [Finsupp.mapRange_apply]
      map_smul' := fun c x => by
        ext j
        simp [Finsupp.mapRange_apply, hφ_symm_smul, map_smul, RingHom.id_apply] }
  refine ⟨Module.Basis.ofRepr repr, fun j => ?_⟩
  change repr.symm (Finsupp.single j 1) = _
  have hsing : (Finsupp.single j (1 : Γ(X, P))).mapRange eR.symm (map_zero eR.symm) =
      Finsupp.single j (1 : Localization (.powers s)) := by
    ext k
    by_cases hk : k = j <;> simp [hk]
  change φ (b.repr.symm ((Finsupp.single j (1 : Γ(X, P))).mapRange eR.symm (map_zero eR.symm))) = _
  rw [hsing, b.repr_symm_single_one, hb j]
  have hmk : φ (LocalizedModule.mk (D R Γ(X, A.1) (F j)) 1) =
      KaehlerDifferential.map R R Γ(X, A.1) Γ(X, P) (D R Γ(X, A.1) (F j)) :=
    IsLocalizedModule.iso_mk_one (.powers s) (KaehlerDifferential.map R R Γ(X, A.1) Γ(X, P)) _
  rw [hmk, KaehlerDifferential.map_D]
  rfl
