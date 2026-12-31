module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import Mathlib.Topology.LocalAtTarget

public section

open CategoryTheory Topology

namespace HodgeAtoms

/-- The standard inclusion identifies the original space with a fibre of the
finite Borel projection, including the subspace topology. -/
@[blueprint "borel_fibre_inclusion_homeomorph"]
theorem borelFibreInclusionHomeomorph (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (k : ℕ) :
    let p := borelApproximationMap (ContinuousMap.const Y PUnit.unit)
      (fun _ _ => Subsingleton.elim _ _) k
    ∃ (b : borelApproximation PUnit.{1} k) (e : Y ≃ₜ p.fiber b),
      ∀ y, (e y).val = borelFibreInclusion Y k y := by
  intro p
  let V := (Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ) : Type)
  let v : V := ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩
  let b : borelApproximation PUnit.{1} k := TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit
  let q : V × Y → borelApproximation Y k := fun r => TauCeti.BalancedProduct.mk ℂˣ r.1 r.2
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_balancedProductMk
  have proj (u : V) (y : Y) : p (q (u, y)) = TauCeti.BalancedProduct.mk ℂˣ u PUnit.unit :=
    borelApproximationMap_mk _ _ _ u y
  have hval (t : ℂˣ) : (t • v).val 0 = (t : ℂ) := by
    change (t : ℂ) * (Pi.single 0 (1 : ℂ) : Fin (k + 1) → ℂ) 0 = _
    simp
  let i : Y → p.fiber b := fun y => ⟨q (v, y), Set.mem_singleton_iff.mpr (proj v y)⟩
  have hi : Function.Injective i := by
    intro y z h
    have he : TauCeti.BalancedProduct.mk ℂˣ v y = TauCeti.BalancedProduct.mk ℂˣ v z :=
      congrArg Subtype.val h
    obtain ⟨t, ht, hy⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp he
    have ht1 : t = 1 := by
      apply Units.ext
      rw [← hval, ht]
      change (Pi.single 0 (1 : ℂ) : Fin (k + 1) → ℂ) 0 = 1
      simp
    simpa [ht1] using hy.symm
  let S : Set (borelApproximation Y k) := p ⁻¹' {b}
  have lift (r : q ⁻¹' S) : ∃ t : ℂˣ, t • v = r.val.1 := by
    have hb : p (q r.val) = b := r.property
    rw [show q r.val = q (r.val.1, r.val.2) from rfl, proj] at hb
    obtain ⟨t, ht, _⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp hb
    exact ⟨t, ht⟩
  let c : q ⁻¹' S → ℂ := fun r => r.val.1.val 0
  have hc (r : q ⁻¹' S) : c r ≠ 0 := by
    obtain ⟨t, ht⟩ := lift r
    change r.val.1.val 0 ≠ 0
    rw [← ht, hval]
    exact t.ne_zero
  let j : q ⁻¹' S → Y := fun r => (borelUnit (c r))⁻¹ • r.val.2
  have hj (r : q ⁻¹' S) : i (j r) = S.restrictPreimage q r := by
    obtain ⟨t, ht⟩ := lift r
    have hu : borelUnit (c r) = t := by
      apply Units.ext
      rw [borelUnit_val (hc r)]
      change r.val.1.val 0 = (t : ℂ)
      rw [← ht, hval]
    apply Subtype.ext
    symm
    exact TauCeti.BalancedProduct.mk_eq_mk_iff.mpr ⟨t, ht, by
      change t • (borelUnit (c r))⁻¹ • r.val.2 = r.val.2
      rw [hu, smul_inv_smul]⟩
  have hs := hq.restrictPreimage S
  have he : Function.Surjective i := by
    intro x
    obtain ⟨r, rfl⟩ := hs.surjective x
    exact ⟨j r, hj r⟩
  let e := Equiv.ofBijective i ⟨hi, he⟩
  have hec : Continuous e := (hq.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  have hic : Continuous e.symm := by
    apply hs.isQuotientMap.continuous_iff.mpr
    have hc' : Continuous c := (continuous_apply _).comp
      (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))
    have hjc : Continuous j :=
      (continuousOn_borelUnit.comp_continuous hc' hc).inv.smul
        (continuous_snd.comp continuous_subtypeVal)
    exact hjc.congr (fun r => by
      apply e.injective
      exact (hj r).trans (e.apply_symm_apply _).symm)
  refine ⟨b, ⟨e, hec, hic⟩, fun y => ?_⟩
  exact (borelFibreInclusion_apply k y).symm

end HodgeAtoms
