module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.affine_quasicoherent_sections.basic_open_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_section_extension.affine_basic_open_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.affine_quasicoherent_sections.stalk_localization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

open CategoryTheory AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.affine_quasicoherent_sections"]
theorem affine_quasicoherent_sections
    {X : Scheme} (U : X.Opens) (hU : IsAffineOpen U)
    (F : X.Modules) [F.IsQuasicoherent] :
    (∀ f : Γ(X, U),
      let D := X.basicOpen f
      (∀ (y : X) (hy : y ∈ U),
        y ∈ D ↔ IsUnit ((X.presheaf.germ U y hy).hom f)) ∧
      ∃ eR : Localization.Away f ≃+* Γ(X, D),
        ∃ hf : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f),
          (∀ a : Γ(X, U),
            eR (algebraMap (Γ(X, U)) (Localization.Away f) a) =
              X.presheaf.map (homOfLE (X.basicOpen_le f)).op a) ∧
          (∀ (a : Γ(X, U)) (k : ℕ),
            eR (IsLocalization.mk' (Localization.Away f) a
              (⟨f ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers f)) =
                (↑(hf.unit⁻¹) : Γ(X, D)) ^ k *
                  X.presheaf.map (homOfLE (X.basicOpen_le f)).op a) ∧
          letI : Module (Localization.Away f) (Γ(F, D)) :=
            Module.compHom _ eR.toRingHom
          letI : Module (Localization.Away f)
              (LocalizedModule (Submonoid.powers f) (Γ(F, U))) :=
            LocalizedModule.moduleOfIsLocalization
          ∃ eM : LocalizedModule (Submonoid.powers f) (Γ(F, U)) ≃ₗ[Localization.Away f]
              Γ(F, D),
            ∀ (m : Γ(F, U)) (k : ℕ),
              eM (LocalizedModule.mk m
                (⟨f ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers f)) =
                  (↑(hf.unit⁻¹) : Γ(X, D)) ^ k •
                    F.presheaf.map (homOfLE (X.basicOpen_le f)).op m) ∧
    (∀ x : U,
      let p := hU.primeIdealOf x
      ∃ eR : Localization.AtPrime p.asIdeal ≃+* ↑(X.presheaf.stalk (x : X)),
        letI : Module (↑(X.presheaf.stalk (x : X))) (F.presheaf.stalk (x : X)) :=
          PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
            (R := X.presheaf) F.val (x : X)
        Ideal.under _
            (IsLocalRing.maximalIdeal (↑(X.presheaf.stalk (x : X)))) = p.asIdeal ∧
        (∀ (a : Γ(X, U)) (s : p.asIdeal.primeCompl),
          eR (IsLocalization.mk' (Localization.AtPrime p.asIdeal) a s) =
            eR (IsLocalization.mk' (Localization.AtPrime p.asIdeal) (1 : Γ(X, U)) s) *
              X.presheaf.germ U (x : X) x.2 a) ∧
        letI : Module (Localization.AtPrime p.asIdeal)
            (F.presheaf.stalk (x : X)) := Module.compHom _ eR.toRingHom
        letI : Module (Localization.AtPrime p.asIdeal)
            (LocalizedModule p.asIdeal.primeCompl (Γ(F, U))) :=
          LocalizedModule.moduleOfIsLocalization
        ∃ eM : LocalizedModule p.asIdeal.primeCompl (Γ(F, U)) ≃ₗ[
            Localization.AtPrime p.asIdeal] F.presheaf.stalk (x : X),
          (∀ m : Γ(F, U),
            eM (LocalizedModule.mk m (1 : p.asIdeal.primeCompl)) =
              F.presheaf.germ U (x : X) x.2 m) ∧
          ∀ (m : Γ(F, U)) (s : p.asIdeal.primeCompl),
            eM (LocalizedModule.mk m s) =
              eR (IsLocalization.mk' (Localization.AtPrime p.asIdeal)
                (1 : Γ(X, U)) s) • F.presheaf.germ U (x : X) x.2 m)   := by
  constructor
  · intro f
    constructor
    · intro y hy
      exact X.mem_basicOpen f y hy
    · let R := Γ(X, U)
      let D := X.basicOpen f
      have hBasic := basicOpenSections_localize U hU F
      have hAffine := affine_basic_open_sections (Spec R) (F.restrict hU.fromSpec)
        ((Scheme.ΓSpecIso R).inv f)
      have hBasicLocalizing := hBasic.2
      let : IsLocalization.Away f Γ(X, D) := hBasic.1 f
      let eR : Localization.Away f ≃+* Γ(X, D) :=
        (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f)
          Γ(X, D)).toRingEquiv
      have hf : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) :=
        RingedSpace.isUnit_res_basicOpen X.toRingedSpace f
      have hAlg (a : R) :
          eR (algebraMap R (Localization.Away f) a) =
            X.presheaf.map (homOfLE (X.basicOpen_le f)).op a := by
        have hmk : IsLocalization.mk' (Localization.Away f) a
            (1 : Submonoid.powers f) = algebraMap R (Localization.Away f) a :=
          IsLocalization.mk'_one (M := Submonoid.powers f)
            (S := Localization.Away f) a
        change (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f)
          Γ(X, D)) (algebraMap R (Localization.Away f) a) = _
        rw [← hmk, IsLocalization.algEquiv_mk']
        exact IsLocalization.mk'_one (M := Submonoid.powers f)
          (S := Γ(X, D)) a
      have hDenom (k : ℕ) :
          IsLocalization.mk' (Γ(X, D)) (1 : R)
              (⟨f ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers f) =
            (↑(hf.unit⁻¹) : Γ(X, D)) ^ k := by
        apply IsLocalization.mk'_eq_iff_eq_mul.mpr
        simp only [map_one, map_pow]
        have hpow : (↑hf.unit : Γ(X, D)) ^ k =
            ((algebraMap R (Γ(X, D)) f) ^ k) :=
          congrArg (fun z : Γ(X, D) => z ^ k) hf.unit_spec
        rw [← hpow, ← mul_pow]
        simp
      have hFraction (a : R) (k : ℕ) :
          eR (IsLocalization.mk' (Localization.Away f) a
            (⟨f ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers f)) =
            (↑(hf.unit⁻¹) : Γ(X, D)) ^ k *
              X.presheaf.map (homOfLE (X.basicOpen_le f)).op a := by
        calc
          eR (IsLocalization.mk' (Localization.Away f) a
              (⟨f ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers f)) =
              eR (IsLocalization.mk' (Localization.Away f) (1 : R)
                (⟨f ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers f)) *
              eR (IsLocalization.mk' (Localization.Away f) a
                (1 : Submonoid.powers f)) := by
            rw [← map_mul]
            rw [IsLocalization.mk'_eq_mul_mk'_one]
            simp only [IsLocalization.mk'_one, mul_comm]
          _ = (↑(hf.unit⁻¹) : Γ(X, D)) ^ k *
                X.presheaf.map (homOfLE (X.basicOpen_le f)).op a := by
            rw [show eR (IsLocalization.mk' (Localization.Away f) (1 : R)
              (⟨f ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers f)) =
                IsLocalization.mk' (Γ(X, D)) (1 : R)
                  (⟨f ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers f) from by
                change (IsLocalization.algEquiv (Submonoid.powers f)
                  (Localization.Away f) Γ(X, D)) _ = _
                rw [IsLocalization.algEquiv_mk'],
              show eR (IsLocalization.mk' (Localization.Away f) a
                (1 : Submonoid.powers f)) =
                  X.presheaf.map (homOfLE (X.basicOpen_le f)).op a from by
                simpa only [IsLocalization.mk'_one] using hAlg a,
              hDenom]
      refine ⟨eR, hf, hAlg, hFraction, ?_⟩
      let : Module R Γ(F, D) :=
        Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
      have : IsLocalizedModule (Submonoid.powers f) (F.resₗ (X.basicOpen_le f)) :=
        F.isLocalizedModule_resₗ_basicOpen hU f
      let eM0 := IsLocalizedModule.iso (Submonoid.powers f) (F.resₗ (X.basicOpen_le f))
      let : Module (Localization.Away f) Γ(F, D) :=
        Module.compHom _ eR.toRingHom
      let : Module (Localization.Away f)
          (LocalizedModule (Submonoid.powers f) (Γ(F, U))) :=
        LocalizedModule.moduleOfIsLocalization
      let : IsScalarTower R (Localization.Away f)
          (LocalizedModule (Submonoid.powers f) (Γ(F, U))) :=
        IsScalarTower.of_algebraMap_smul fun a z => by
          induction z using LocalizedModule.induction_on with
          | h m s =>
              have hmk : Localization.mk a (1 : Submonoid.powers f) =
                  algebraMap R (Localization.Away f) a := by
                change Localization.mk (algebraMap R R a) 1 = _
                exact Localization.mk_algebraMap a
              change algebraMap R (Localization.Away f) a •
                  LocalizedModule.mk m s = a • LocalizedModule.mk m s
              rw [← hmk, LocalizedModule.mk_smul_mk a m 1 s,
                LocalizedModule.smul'_mk a m s]
              simp
      let : IsScalarTower R (Localization.Away f) Γ(F, D) :=
        IsScalarTower.of_algebraMap_smul fun a m => by
          change eR (algebraMap R (Localization.Away f) a) • m =
            (X.presheaf.map (homOfLE (X.basicOpen_le f)).op a) • m
          rw [hAlg]
      let eM : LocalizedModule (Submonoid.powers f) (Γ(F, U)) ≃ₗ[
          Localization.Away f] Γ(F, D) :=
        eM0.extendScalarsOfIsLocalization (Submonoid.powers f) (Localization.Away f)
      refine ⟨eM, ?_⟩
      intro m k
      let s : Submonoid.powers f := ⟨f ^ k, ⟨k, rfl⟩⟩
      let z : Localization.Away f := IsLocalization.mk' (Localization.Away f) (1 : R) s
      have hmk0 := (LocalizedModule.mk'_smul_mk (Localization.Away f) (1 : R) m s
        (1 : Submonoid.powers f)).symm
      calc
        eM (LocalizedModule.mk m s) =
            eM (LocalizedModule.mk (1 • m) (s * 1)) := by simp
        _ = eM (@SMul.smul (Localization.Away f)
          (LocalizedModule (Submonoid.powers f) (Γ(F, U)))
          (LocalizedModule.smulOfIsLocalization (Localization.Away f)) z
            (LocalizedModule.mk m 1)) := congrArg eM hmk0
        _ = z • eM (LocalizedModule.mk m 1) := by
          with_reducible_and_instances
            exact eM.map_smul z _
        _ = z • F.resₗ (X.basicOpen_le f) m := by
          rw [show eM (LocalizedModule.mk m 1) = eM0 (LocalizedModule.mk m 1) from by
            change (eM0.extendScalarsOfIsLocalization (Submonoid.powers f)
              (Localization.Away f)) (LocalizedModule.mk m 1) = _
            rw [LinearEquiv.extendScalarsOfIsLocalization_apply],
            IsLocalizedModule.iso_mk_one]
        _ = (↑(hf.unit⁻¹) : Γ(X, D)) ^ k •
              F.presheaf.map (homOfLE (X.basicOpen_le f)).op m := by
          have hD (a : Localization.Away f) (v : Γ(F, D)) :
              a • v = eR a • v := by
            rfl
          have hz : eR z =
            IsLocalization.mk' (Γ(X, D)) (1 : R) s := by
              change (IsLocalization.algEquiv (Submonoid.powers f)
                (Localization.Away f) Γ(X, D))
                (IsLocalization.mk' (Localization.Away f) (1 : R) s) = _
              rw [IsLocalization.algEquiv_mk']
          rw [hD z, hz, hDenom]
          rfl
  · intro x
    let p := hU.primeIdealOf x
    let : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (x : X)) :=
      hU.isLocalization_stalk x
    let : Module (↑(X.presheaf.stalk (x : X))) (F.presheaf.stalk (x : X)) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val (x : X)
    let : Module (Γ(X, U)) (F.presheaf.stalk (x : X)) :=
      Module.compHom _ (X.presheaf.germ U (x : X) x.2).hom
    obtain ⟨eR, hp, he, g, hg, _, E0, hE0one, hE0s, hCompat⟩ :=
      stalk_localization hU F x
    have hring (a : Γ(X, U)) (s : p.asIdeal.primeCompl) :
        eR (IsLocalization.mk' (Localization.AtPrime p.asIdeal) a s) =
          eR (IsLocalization.mk' (Localization.AtPrime p.asIdeal) (1 : Γ(X, U)) s) *
            X.presheaf.germ U (x : X) x.2 a := by
      calc
        eR (IsLocalization.mk' (Localization.AtPrime p.asIdeal) a s) =
            IsLocalization.mk' (X.presheaf.stalk (x : X)) a s := he a s
        _ = eR (IsLocalization.mk' (Localization.AtPrime p.asIdeal) (1 : Γ(X, U)) s) *
              X.presheaf.germ U (x : X) x.2 a := by
          rw [IsLocalization.mk'_eq_mul_mk'_one, ← he 1 s]
          change algebraMap (Γ(X, U)) (X.presheaf.stalk (x : X)) a * _ = _ * _
          rw [show algebraMap (Γ(X, U)) (X.presheaf.stalk (x : X)) a =
            X.presheaf.germ U (x : X) x.2 a from rfl]
          ring
    refine ⟨eR, hp, hring, ?_⟩
    let : Module (Localization.AtPrime p.asIdeal)
        (F.presheaf.stalk (x : X)) :=
      Module.compHom _ eR.toRingHom
    let : Module (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl (Γ(F, U))) :=
      LocalizedModule.moduleOfIsLocalization
    let : IsScalarTower (Γ(X, U)) (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl (Γ(F, U))) :=
      IsScalarTower.of_algebraMap_smul fun a z => by
        induction z using LocalizedModule.induction_on with
        | h m s =>
            have hmk : Localization.mk a (1 : p.asIdeal.primeCompl) =
                algebraMap (Γ(X, U)) (Localization.AtPrime p.asIdeal) a := by
              change Localization.mk
                  (algebraMap (Γ(X, U)) (Γ(X, U)) a) 1 = _
              exact Localization.mk_algebraMap a
            change algebraMap (Γ(X, U)) (Localization.AtPrime p.asIdeal) a •
                LocalizedModule.mk m s = a • LocalizedModule.mk m s
            rw [← hmk, LocalizedModule.mk_smul_mk a m 1 s,
              LocalizedModule.smul'_mk a m s]
            simp
    let hAlg (a : Γ(X, U)) :
        eR (algebraMap (Γ(X, U)) (Localization.AtPrime p.asIdeal) a) =
          algebraMap (Γ(X, U)) (X.presheaf.stalk (x : X)) a := by
      simpa only [IsLocalization.mk'_one] using he a 1
    let : IsScalarTower (Γ(X, U)) (Localization.AtPrime p.asIdeal)
        (F.presheaf.stalk (x : X)) :=
      IsScalarTower.of_algebraMap_smul fun a m => by
        change eR (algebraMap (Γ(X, U)) (Localization.AtPrime p.asIdeal) a) • m =
          (X.presheaf.germ U (x : X) x.2 a) • m
        rw [hAlg]
        rfl
    let eM : LocalizedModule p.asIdeal.primeCompl (Γ(F, U)) ≃ₗ[
        Localization.AtPrime p.asIdeal] F.presheaf.stalk (x : X) :=
      LinearEquiv.ofBijective
        (E0.toLinearMap.extendScalarsOfIsLocalization p.asIdeal.primeCompl
          (Localization.AtPrime p.asIdeal))
        E0.bijective
    refine ⟨eM, ?_, ?_⟩
    · intro m
      change E0 (LocalizedModule.mk m 1) = _
      rw [hE0one, hg]
    · intro m s
      change E0 (LocalizedModule.mk m s) = _
      exact hE0s m s

end
