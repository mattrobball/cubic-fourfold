module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_value
import Mathlib.Analysis.Complex.Norm
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
open MonoidalCategory Opposite

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
  (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
local notation "cochr" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
  (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)

/-- No nonzero integer power of a nonzero integer power of the complex
number `2` is `1`. -/
theorem bigJFixed_two_zpow_zpow_ne_one (k j : ℤ) (hk : k ≠ 0) (hj : j ≠ 0) :
    ((2 : ℂ) ^ k) ^ j ≠ 1 := by
  intro h
  have h1 : ((2 : ℝ) ^ k) ^ j = 1 := by
    have h0 := congrArg norm h
    rwa [norm_zpow, norm_zpow, Complex.norm_ofNat, norm_one] at h0
  rw [← zpow_mul] at h1
  have h2 : k * j = 0 :=
    (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hk h3
  · exact hj h3

/-- The split torus over the complex point has a complex point at which
every nontrivial monomial differs from one by a unit, and whose image
under every change of torus given by a nonzero character separates all
nonzero weights of the rank one torus. -/
theorem bigJFixed_lifted_separating_point :
    ∃ t : 𝟙_ (Over SpecC) ⟶ (splitTorusOver SpecC (ULift.{0} (Fin 1))).X,
      (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
        IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial SpecC χ) - 1)) ∧
      ∀ (b : Torus ⟶ Torus) (χ : ULift.{0} (Fin 1) →₀ ℤ), χ ≠ 0 →
        b ≫ chr = TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
        ∀ j : ℤ, j ≠ 0 →
          (ClosedPointAction.pointsEquiv
            ((t ≫ (Iso₀).hom.hom.hom) ≫ b.hom.hom ≫ (chr).hom.hom ≫ (cochr).hom.hom)).val ^ j ≠ 1 := by
  let s : 𝟙_ (Over SpecC) ⟶ (Torus).X := ClosedPointAction.baseIso.inv ≫
    (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))).symm
      (fun _ => Units.mk0 (2 : ℂ) (by norm_num))
  have hs : (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
      (ClosedPointAction.baseIso.hom ≫ s) ⟨0⟩).val = 2 := by
    rw [show ClosedPointAction.baseIso.hom ≫ s = _ from
      Iso.hom_inv_id_assoc ClosedPointAction.baseIso _, MulEquiv.apply_symm_apply]
    rfl
  have hio : (Iso₀).inv.hom.hom ≫ (Iso₀).hom.hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom.hom) (Iso₀).inv_hom_id
  have hts : (s ≫ (Iso₀).inv.hom.hom) ≫ (Iso₀).hom.hom.hom = s := by
    rw [Category.assoc, hio, Category.comp_id]
  refine ⟨s ≫ (Iso₀).inv.hom.hom, ?_, ?_⟩
  · intro χ hχ
    have hv := bigJFixed_point_value s hs (Multiplicative.toAdd χ)
    have h0 : (Multiplicative.toAdd χ) 0 ≠ 0 := by
      intro h
      apply hχ
      refine Multiplicative.toAdd.injective (Finsupp.ext fun i => ?_)
      rw [Subsingleton.elim i 0]
      exact h
    have hu : IsUnit ((2 : ℂ) ^ ((Multiplicative.toAdd χ) 0) - 1) := by
      refine IsUnit.mk0 _ (sub_ne_zero.mpr fun h => ?_)
      exact bigJFixed_two_zpow_zpow_ne_one _ 1 h0 one_ne_zero (by rw [zpow_one]; exact h)
    have hm := hu.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    rw [map_sub, map_one] at hm
    erw [← hv] at hm
    exact hm
  · intro b χ hχ hb j hj
    have hval : (ClosedPointAction.pointsEquiv
        (s ≫ b.hom.hom ≫ (chr).hom.hom ≫ (cochr).hom.hom)).val =
        (2 : ℂ) ^ (χ (ULift.up (0 : Fin 1))) := bigJFixed_isogeny_value s hs b χ hb
    have hχ0 : χ (ULift.up (0 : Fin 1)) ≠ 0 := by
      intro h
      apply hχ
      refine Finsupp.ext fun i => ?_
      rw [Subsingleton.elim i (ULift.up 0)]
      exact h
    rw [hts, hval]
    exact bigJFixed_two_zpow_zpow_ne_one _ j hχ0 hj

/-- The same point for the standard lift of the rank one torus action. -/
theorem bigJFixed_lifted_separating_point_standard :
    ∃ t : 𝟙_ (Over SpecC) ⟶ (splitTorusOver SpecC (ULift.{0} (Fin 1))).X,
      (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
        IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial SpecC χ) - 1)) ∧
      ∀ j : ℤ, j ≠ 0 →
        (ClosedPointAction.pointsEquiv
          ((t ≫ (Iso₀).hom.hom.hom) ≫ (chr ≫ cochr).hom.hom)).val ^ j ≠ 1 := by
  obtain ⟨t, h1, h2⟩ := bigJFixed_lifted_separating_point
  refine ⟨t, h1, fun j hj => ?_⟩
  have h := h2 (𝟙 _) (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
    (Finsupp.single_ne_zero.mpr one_ne_zero) (Category.id_comp _) j hj
  have e : (𝟙 Torus : Torus ⟶ Torus).hom.hom ≫ (chr).hom.hom ≫ (cochr).hom.hom =
      (chr ≫ cochr).hom.hom := Category.id_comp _
  rw [e] at h
  exact h

end HodgeAtoms
