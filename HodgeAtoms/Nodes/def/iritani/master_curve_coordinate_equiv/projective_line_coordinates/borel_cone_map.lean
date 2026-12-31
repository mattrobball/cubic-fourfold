module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation
public import Mathlib.Topology.Algebra.Projectivization
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability

public section

namespace HodgeAtoms

/-- If `e` and `v` are nonzero vectors then so is `(v₀ e, v₁)`. -/
theorem scaledCons_ne_zero {e : Fin 3 → ℂ} {v : Fin 2 → ℂ} (he : e ≠ 0) (hv : v ≠ 0) :
    (![v 0 * e 0, v 0 * e 1, v 0 * e 2, v 1] : Fin 4 → ℂ) ≠ 0 := by
  intro h
  have h1 : v 1 = 0 := congrFun h 3
  have h0 : v 0 ≠ 0 := by
    intro h0
    refine hv (funext fun j => ?_)
    match j with
    | 0 => exact h0
    | 1 => exact h1
  refine he (funext fun j => ?_)
  match j with
  | 0 => exact (mul_eq_zero.mp (congrFun h 0)).resolve_left h0
  | 1 => exact (mul_eq_zero.mp (congrFun h 1)).resolve_left h0
  | 2 => exact (mul_eq_zero.mp (congrFun h 2)).resolve_left h0

/-- Let `ℂˣ` act on a space `Y` homeomorphic to the projective line so that
`t • [v₀ : v₁] = [v₀ : t v₁]`. Then `[e, [v₀ : v₁]] ↦ [v₀ e : v₁]` is a well-defined continuous map
from the second finite Borel model of `Y` to projective three-space. -/
theorem exists_borelLine_to_projectiveThreeSpace {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (h : Projectivization ℂ (Fin 2 → ℂ) ≃ₜ Y)
    (hact : ∀ (t : ℂˣ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
      (hv' : (![v 0, t * v 1] : Fin 2 → ℂ) ≠ 0),
      t • h (Projectivization.mk ℂ v hv) = h (Projectivization.mk ℂ ![v 0, t * v 1] hv')) :
    ∃ Φ : C(borelApproximation Y 2, Projectivization ℂ (Fin 4 → ℂ)),
      ∀ (e : Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) (v : Fin 2 → ℂ) (hv : v ≠ 0),
        Φ (TauCeti.BalancedProduct.mk ℂˣ e (h (Projectivization.mk ℂ v hv))) =
          Projectivization.mk ℂ ![v 0 * e.1 0, v 0 * e.1 1, v 0 * e.1 2, v 1]
            (scaledCons_ne_zero e.2 hv) := by
  let E := Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)
  let V := {v : Fin 2 → ℂ // v ≠ 0}
  have hline : IsOpenQuotientMap (fun v : V => h (Projectivization.mk' ℂ v)) :=
    h.isOpenQuotientMap.comp Projectivization.isOpenQuotientMap_mk'
  have hq : IsOpenQuotientMap (fun x : E × V =>
      (TauCeti.BalancedProduct.mk ℂˣ x.1 (h (Projectivization.mk' ℂ x.2)) :
        TauCeti.BalancedProduct ℂˣ E Y)) :=
    (isOpenQuotientMap_balancedProductMk (G := ℂˣ) (E := E) (A := Y)).comp
      (IsOpenQuotientMap.id.prodMap hline)
  let p : C(E × V, borelApproximation Y 2) := ⟨_, hq.continuous⟩
  have hp : Topology.IsQuotientMap p := hq.isQuotientMap
  have hcont : Continuous (fun x : E × V =>
      (⟨![x.2.1 0 * x.1.1 0, x.2.1 0 * x.1.1 1, x.2.1 0 * x.1.1 2, x.2.1 1],
        scaledCons_ne_zero x.1.2 x.2.2⟩ : {w : Fin 4 → ℂ // w ≠ 0})) := by
    have hE : ∀ i, Continuous fun x : E × V => x.1.1 i := fun i =>
      (continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)
    have hV : ∀ i, Continuous fun x : E × V => x.2.1 i := fun i =>
      (continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    match j with
    | 0 => exact (hV 0).mul (hE 0)
    | 1 => exact (hV 0).mul (hE 1)
    | 2 => exact (hV 0).mul (hE 2)
    | 3 => exact hV 1
  let f : C(E × V, Projectivization ℂ (Fin 4 → ℂ)) :=
    ⟨_, Projectivization.isOpenQuotientMap_mk'.continuous.comp hcont⟩
  have hf : Function.FactorsThrough f p := by
    rintro ⟨e, v⟩ ⟨e', v'⟩ hab
    obtain ⟨g, hg1, hg2⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp hab
    have hv'' : (![v'.1 0, g * v'.1 1] : Fin 2 → ℂ) ≠ 0 := by
      intro h0
      refine v'.2 (funext fun j => ?_)
      match j with
      | 0 => exact congrFun h0 0
      | 1 => exact (mul_eq_zero.mp (congrFun h0 1)).resolve_left g.ne_zero
    have h1 : Projectivization.mk ℂ (![v'.1 0, g * v'.1 1] : Fin 2 → ℂ) hv'' =
        Projectivization.mk ℂ v.1 v.2 :=
      h.injective ((hact g v'.1 v'.2 hv'').symm.trans hg2)
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ hv'' v.2).mp h1
    have ha0 : (a : ℂ) * v.1 0 = v'.1 0 := congrFun ha 0
    have ha1 : (a : ℂ) * v.1 1 = g * v'.1 1 := congrFun ha 1
    have he : ∀ i, e.1 i = g * e'.1 i := fun i =>
      (congrFun (congrArg Subtype.val hg1) i).symm
    refine (Projectivization.mk_eq_mk_iff ℂ _ _ (scaledCons_ne_zero e.2 v.2)
      (scaledCons_ne_zero e'.2 v'.2)).mpr ⟨a⁻¹ * g, funext fun j => ?_⟩
    have hv0 : v.1 0 = (a : ℂ)⁻¹ * v'.1 0 := by rw [← ha0, inv_mul_cancel_left₀ a.ne_zero]
    have hv1 : v.1 1 = (a : ℂ)⁻¹ * (g * v'.1 1) := by rw [← ha1, inv_mul_cancel_left₀ a.ne_zero]
    have hb : ((a⁻¹ * g : ℂˣ) : ℂ) = (a : ℂ)⁻¹ * g := by simp
    match j with
    | 0 =>
      show ((a⁻¹ * g : ℂˣ) : ℂ) * (v'.1 0 * e'.1 0) = v.1 0 * e.1 0
      rw [hb, hv0, he]; ring
    | 1 =>
      show ((a⁻¹ * g : ℂˣ) : ℂ) * (v'.1 0 * e'.1 1) = v.1 0 * e.1 1
      rw [hb, hv0, he]; ring
    | 2 =>
      show ((a⁻¹ * g : ℂˣ) : ℂ) * (v'.1 0 * e'.1 2) = v.1 0 * e.1 2
      rw [hb, hv0, he]; ring
    | 3 =>
      show ((a⁻¹ * g : ℂˣ) : ℂ) * v'.1 1 = v.1 1
      rw [hb, hv1]; ring
  refine ⟨hp.lift f hf, fun e v hv => ?_⟩
  exact DFunLike.congr_fun (hp.lift_comp f hf) (e, (⟨v, hv⟩ : V))

end HodgeAtoms
