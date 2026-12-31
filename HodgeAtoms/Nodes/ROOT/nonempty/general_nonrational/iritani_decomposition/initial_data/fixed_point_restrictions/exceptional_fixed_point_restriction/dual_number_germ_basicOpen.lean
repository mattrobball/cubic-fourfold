module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.DualNumber
import TauCeti.Algebra.DualNumber.Basic

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped DualNumber

/-- If `u * e` pulls back to `ε` along a map from `Spec k[ε]` and the pullback
of `e` has zero constant term, the closed point lands in the basic open of `u`. -/
@[blueprint "dual_number_germ_basicOpen"]
theorem dualNumberGerm_mem_basicOpen
    {k : Type u} [Field k] {X : Scheme.{u}}
    (φ : Spec (CommRingCat.of (DualNumber k)) ⟶ X)
    {U : X.Opens}
    (hU : (⊤ : (Spec (CommRingCat.of (DualNumber k))).Opens) ≤ φ ⁻¹ᵁ U)
    (u e : Γ(X, U))
    (hprod :
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
        ((φ.appLE U ⊤ hU).hom (u * e)) = (ε : DualNumber k))
    (he :
      ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
        ((φ.appLE U ⊤ hU).hom e)).fst = 0) :
    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ φ).base
        (default : Spec (CommRingCat.of k)) ∈ X.basicOpen u := by
  let Rε : CommRingCat := CommRingCat.of (DualNumber k)
  let Rk : CommRingCat := CommRingCat.of k
  let ρ : Rε ⟶ Rk := CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom
  let ψ : Spec Rk ⟶ X := Spec.map ρ ≫ φ
  let pulled (f : Γ(X, U)) : DualNumber k :=
    (Scheme.ΓSpecIso Rε).hom.hom ((φ.appLE U ⊤ hU).hom f)
  have hmul (f g : Γ(X, U)) : pulled (f * g) = pulled f * pulled g := by
    simp only [pulled, map_mul]
  have hfst_u : (pulled u).fst ≠ 0 := by
    intro hzero
    have hdiv_u : ε ∣ pulled u := DualNumber.fst_eq_zero_iff_eps_dvd.mp hzero
    have hdiv_e : ε ∣ pulled e := DualNumber.fst_eq_zero_iff_eps_dvd.mp he
    obtain ⟨u₁, hu₁⟩ := hdiv_u
    obtain ⟨e₁, he₁⟩ := hdiv_e
    have hzero_prod : pulled u * pulled e = 0 := by
      calc
        pulled u * pulled e = (ε * u₁) * (ε * e₁) := by rw [hu₁, he₁]
        _ = ε * (u₁ * (ε * e₁)) := mul_assoc _ _ _
        _ = ε * ((u₁ * ε) * e₁) := by rw [← mul_assoc u₁ ε e₁]
        _ = ε * ((ε * u₁) * e₁) := by rw [(DualNumber.commute_eps_right u₁).eq]
        _ = (ε * (ε * u₁)) * e₁ := (mul_assoc _ _ _).symm
        _ = ((ε * ε) * u₁) * e₁ := by rw [← mul_assoc ε ε u₁]
        _ = (ε * ε) * (u₁ * e₁) := mul_assoc _ _ _
        _ = 0 * (u₁ * e₁) := by rw [DualNumber.eps_mul_eps]
        _ = 0 := zero_mul _
    exact DualNumber.eps_ne_zero ((hmul u e).symm.trans hprod ▸ hzero_prod)
  let hψU : (⊤ : (Spec Rk).Opens) ≤ ψ ⁻¹ᵁ U :=
    (le_rfl : (⊤ : (Spec Rk).Opens) ≤ (Spec.map ρ) ⁻¹ᵁ ⊤).trans
      ((TopologicalSpace.Opens.map (Spec.map ρ).base).map (homOfLE hU)).le
  have happ (f : Γ(X, U)) :
      (ψ.appLE U ⊤ hψU).hom f =
        (Spec.map ρ).appTop.hom ((φ.appLE U ⊤ hU).hom f) := by
    have hcomp :=
      Scheme.Hom.appLE_comp_appLE (Spec.map ρ) φ U ⊤ ⊤ hU
        (le_rfl : (⊤ : (Spec Rk).Opens) ≤ (Spec.map ρ) ⁻¹ᵁ ⊤)
    have happTop :
        (Spec.map ρ).appLE ⊤ ⊤ (le_rfl : (⊤ : (Spec Rk).Opens) ≤ (Spec.map ρ) ⁻¹ᵁ ⊤) =
          (Spec.map ρ).appTop :=
      Scheme.Hom.appLE_eq_app (Spec.map ρ)
    have hmorph :
        ψ.appLE U ⊤ hψU = φ.appLE U ⊤ hU ≫ (Spec.map ρ).appTop := by
      rw [← happTop]
      exact hcomp.symm
    have happly := congr_arg (fun (m : Γ(X, U) ⟶ Γ(Spec Rk, ⊤)) => m.hom f) hmorph
    rwa [ConcreteCategory.comp_apply] at happly
  have hread (f : Γ(X, U)) :
      (Scheme.ΓSpecIso Rk).hom.hom ((ψ.appLE U ⊤ hψU).hom f) =
        ρ.hom ((Scheme.ΓSpecIso Rε).hom.hom ((φ.appLE U ⊤ hU).hom f)) := by
    have hnat := Scheme.ΓSpecIso_naturality ρ
    have hs := congr_arg
      (fun (m : Γ(Spec Rε, ⊤) ⟶ Rk) => m.hom ((φ.appLE U ⊤ hU).hom f)) hnat
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ← happ f] at hs
  set α : Γ(Spec Rk, ⊤) := (ψ.appLE U ⊤ hψU).hom u
  have hα_ne : (Scheme.ΓSpecIso Rk).hom.hom α ≠ 0 := by
    rw [hread u]
    have hfst :
        ρ.hom ((Scheme.ΓSpecIso Rε).hom.hom ((φ.appLE U ⊤ hU).hom u)) = (pulled u).fst := by
      simp only [ρ, pulled, ConcreteCategory.hom_ofHom, AlgHom.toRingHom_eq_coe]
      exact TrivSqZeroExt.fstHom_apply (S := k) (R := k) (M := k) _
    rw [hfst]
    exact hfst_u
  have hα : IsUnit α := by
    have hval : IsUnit ((Scheme.ΓSpecIso Rk).hom.hom α) := isUnit_iff_ne_zero.mpr hα_ne
    have hback :
        IsUnit ((Scheme.ΓSpecIso Rk).inv.hom ((Scheme.ΓSpecIso Rk).hom.hom α)) :=
      hval.map (Scheme.ΓSpecIso Rk).inv.hom
    have hid :
        (Scheme.ΓSpecIso Rk).inv.hom ((Scheme.ΓSpecIso Rk).hom.hom α) = α := by
      have h := congr_arg (fun (m : Γ(Spec Rk, ⊤) ⟶ Γ(Spec Rk, ⊤)) => m.hom α)
        (Scheme.ΓSpecIso Rk).hom_inv_id
      rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
    exact hid ▸ hback
  have hbasic : (Spec Rk).basicOpen α = ⊤ := (Spec Rk).basicOpen_of_isUnit hα
  have happ_basic := Scheme.basicOpen_appLE ψ ⊤ U hψU u
  have hpre : ψ ⁻¹ᵁ X.basicOpen u = ⊤ := by
    have hEq : (Spec Rk).basicOpen α = ⊤ ⊓ ψ ⁻¹ᵁ X.basicOpen u := happ_basic
    rw [hbasic, top_inf_eq] at hEq
    exact hEq.symm
  have hmem : (default : Spec Rk) ∈ ψ ⁻¹ᵁ X.basicOpen u := by
    rw [hpre]
    trivial
  exact (ψ.mem_preimage).mp hmem

end HodgeAtoms
