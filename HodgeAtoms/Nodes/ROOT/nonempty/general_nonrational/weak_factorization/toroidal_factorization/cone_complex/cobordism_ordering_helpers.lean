module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsProjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_minimal_cell_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_order_public.IsCellFace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_pi_circuit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.circuit_iff
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shared helpers for the circuit ordering of a cobordism

Relative-interior points of finitely generated cones, faces containing them, and
the passage of being a circuit along a face restriction of cell cones. Used by
`cobordism_ordering` and by the ordering step refinement.
-/

public section

namespace HodgeAtoms

universe u

open Filter Topology TauCeti.Toric

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} (B : K.Cobordism)

/-- A point of a finitely generated cone lying in no proper face: the sum of generators. -/
lemma exists_isRelInt_of_fg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} (hσ : σ.FG) :
    ∃ p ∈ σ, ∀ τ : PointedCone ℝ V, τ.IsFaceOf σ → τ ≠ σ → p ∉ τ := by
  classical
  rcases hσ with ⟨s, hs⟩
  refine ⟨∑ v ∈ s, v, Submodule.sum_mem _ fun v hv => hs ▸ Submodule.subset_span hv, ?_⟩
  intro F hF hne hpF
  apply hne
  apply le_antisymm hF.le
  rw [← hs, Submodule.span_le]
  intro v hv
  have hsum : (1 : ℝ) • v + ∑ w ∈ s.erase v, w = ∑ w ∈ s, w := by
    rw [one_smul]
    exact Finset.add_sum_erase s (fun w => w) (Finset.mem_coe.mp hv)
  exact hF.mem_of_smul_add_mem (hs ▸ Submodule.subset_span hv)
    (Submodule.sum_mem _ fun w hw => hs ▸ Submodule.subset_span (Finset.mem_of_mem_erase hw))
    zero_lt_one (hsum ▸ hpF)

/-- The smallest face of a cone containing a point carries it in its relative interior. -/
lemma exists_face_isRelInt {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} {p : V} (hp : p ∈ σ) :
    ∃ τ : PointedCone ℝ V, τ.IsFaceOf σ ∧ p ∈ τ ∧
      ∀ ρ : PointedCone ℝ V, ρ.IsFaceOf τ → ρ ≠ τ → p ∉ ρ := by
  let S : Set (PointedCone ℝ V) := {F | F.IsFaceOf σ ∧ p ∈ F}
  have hS : (σ ⊓ sInf S).IsFaceOf σ := PointedCone.IsFaceOf.sInf S fun _ h => h.1
  refine ⟨σ ⊓ sInf S, hS, ⟨hp, Submodule.mem_sInf.mpr fun _ h => h.2⟩, ?_⟩
  intro G hG hne hpG
  exact hne (le_antisymm hG.le (le_trans inf_le_right (sInf_le ⟨hG.trans hS, hpG⟩)))

/-- Two cones of a fan, one meeting the other in a relative interior point, contain it as a face. -/
lemma isFaceOf_of_isRelInt_mem {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {Φ : Fan i} {σ τ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hτ : τ ∈ Φ.cones) {p : V} (hpσ : p ∈ σ)
    (hrel : ∀ ρ : PointedCone ℝ V, ρ.IsFaceOf σ → ρ ≠ σ → p ∉ ρ) (hpτ : p ∈ τ) :
    σ.IsFaceOf τ := by
  have hinf : (σ ⊓ τ).IsFaceOf σ := Φ.inf_isFaceOf_left hσ hτ
  have heq : σ ⊓ τ = σ := by
    by_contra hne
    exact hrel _ hinf hne ⟨hpσ, hpτ⟩
  have hinf' : (τ ⊓ σ).IsFaceOf τ := Φ.inf_isFaceOf_left hτ hσ
  rwa [inf_comm, heq] at hinf'

/-- Being a circuit passes along a face restriction of cell cones. -/
lemma isCircuit_iff_of_isFaceRestriction {B : K.Cobordism} {x y : B.CellCone}
    (hxy : x.IsFaceRestriction y) :
    IsCircuit B x.cell x.cone ↔ IsCircuit B y.cell y.cone := by
  classical
  obtain ⟨hf, hsub, hvan, heq⟩ := CellCone.isFaceRestriction_iff.1 hxy
  let rTot : (K.rays x.cell → ℝ) × ℝ →ₗ[ℝ] (K.rays y.cell → ℝ) × ℝ :=
    (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)).prodMap LinearMap.id
  let eBase : (K.rays y.cell → ℝ) →ₗ[ℝ] (K.rays x.cell → ℝ) :=
    { toFun := fun u r => if hr : r.1 ∈ K.rays y.cell then u ⟨r.1, hr⟩ else 0
      map_add' := fun u v => by ext r; split_ifs with hr <;> simp [hr]
      map_smul' := fun a u => by ext r; split_ifs with hr <;> simp [hr] }
  let eTot : (K.rays y.cell → ℝ) × ℝ →ₗ[ℝ] (K.rays x.cell → ℝ) × ℝ :=
    eBase.prodMap LinearMap.id
  have hre : ∀ w, rTot (eTot w) = w := fun w => by
    ext r
    · simp [rTot, eTot, eBase, r.2]
    · simp [rTot, eTot]
  have her : ∀ v, (∀ r : K.rays x.cell, r.1 ∉ K.rays y.cell → v.1 r = 0) → eTot (rTot v) = v := by
    intro v hv
    ext r
    · by_cases hr : r.1 ∈ K.rays y.cell
      · simp [rTot, eTot, eBase, hr]
      · simp [rTot, eTot, eBase, hr, hv r hr]
    · simp [rTot, eTot]
  have hmap_re : ∀ ρ : PointedCone ℝ ((K.rays y.cell → ℝ) × ℝ), (ρ.map eTot).map rTot = ρ := by
    intro ρ; ext w; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa [hre u] using hu
    · intro hw; exact ⟨eTot w, ⟨w, hw, rfl⟩, hre w⟩
  have hmap_er : ∀ τ : PointedCone ℝ ((K.rays x.cell → ℝ) × ℝ),
      (∀ v ∈ τ, ∀ r : K.rays x.cell, r.1 ∉ K.rays y.cell → v.1 r = 0) →
      (τ.map rTot).map eTot = τ := by
    intro τ hτ; ext v; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa [her u (hτ u hu)] using hu
    · intro hv; exact ⟨rTot v, ⟨v, hv, rfl⟩, her v (hτ v hv)⟩
  have he_van : ∀ (ρ : PointedCone ℝ ((K.rays y.cell → ℝ) × ℝ)),
      ∀ v ∈ ρ.map eTot, ∀ r : K.rays x.cell, r.1 ∉ K.rays y.cell → v.1 r = 0 := by
    rintro ρ _ ⟨w, -, rfl⟩ r hr
    simp [eTot, eBase, hr]
  have hdep_iff : ∀ τ : PointedCone ℝ ((K.rays x.cell → ℝ) × ℝ),
      (∀ v ∈ τ, ∀ r : K.rays x.cell, r.1 ∉ K.rays y.cell → v.1 r = 0) →
      (IsPiDependent τ ↔ IsPiDependent (τ.map rTot)) := by
    intro τ hτ
    rw [isPiDependent_iff, isPiDependent_iff, not_iff_not]
    constructor
    · rintro hinj _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h1
      have huv1 : u.1 = v.1 := by
        ext r
        by_cases hr : r.1 ∈ K.rays y.cell
        · simpa [rTot] using congrFun h1 ⟨r.1, hr⟩
        · rw [hτ u hu r hr, hτ v hv r hr]
      rw [hinj hu hv huv1]
    · intro hinj u hu v hv h1
      have h2 := hinj ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (by ext r; exact congrFun h1 ⟨r.1, hsub r.2⟩)
      change rTot u = rTot v at h2
      have := congrArg eTot h2
      rwa [her u (hτ u hu), her v (hτ v hv)] at this
  have hmem_of_map : ∀ ρ : PointedCone ℝ ((K.rays y.cell → ℝ) × ℝ),
      ρ ∈ (B.fan y.cell).cones → ρ.map eTot ∈ (B.fan x.cell).cones := by
    intro ρ hρ
    rw [B.face_compat x.cell y.cell hsub hf] at hρ
    obtain ⟨σ, ⟨hσ, hσv⟩, rfl⟩ := hρ
    rwa [hmap_er σ hσv]
  have hx_eq : y.cone.map eTot = x.cone := by rw [heq, hmap_er x.cone hvan]
  rw [isCircuit_iff, isCircuit_iff]
  constructor
  · rintro ⟨⟨_, hxd⟩, hmin⟩
    refine ⟨⟨y.mem, (hdep_iff x.cone hvan).1 hxd |> fun h => heq ▸ h⟩, ?_⟩
    rintro ρ ⟨hρm, hρd⟩ hρle
    have hρv := he_van ρ
    have hρed : IsPiDependent (ρ.map eTot) := by
      rw [hdep_iff _ hρv, hmap_re]
      exact hρd
    have hle' : ρ.map eTot ≤ x.cone := hx_eq ▸ Submodule.map_mono hρle
    have hxle := hmin ⟨hmem_of_map ρ hρm, hρed⟩ hle'
    have : x.cone.map rTot ≤ (ρ.map eTot).map rTot := Submodule.map_mono hxle
    rwa [hmap_re, ← heq] at this
  · rintro ⟨⟨_, hyd⟩, hmin⟩
    refine ⟨⟨x.mem, (hdep_iff x.cone hvan).2 (heq ▸ hyd)⟩, ?_⟩
    rintro τ ⟨hτm, hτd⟩ hτle
    have hτv : ∀ v ∈ τ, ∀ r : K.rays x.cell, r.1 ∉ K.rays y.cell → v.1 r = 0 :=
      fun v hv => hvan v (hτle hv)
    have hτrm : τ.map rTot ∈ (B.fan y.cell).cones := by
      rw [B.face_compat x.cell y.cell hsub hf]
      exact ⟨τ, ⟨hτm, hτv⟩, rfl⟩
    have hyle := hmin ⟨hτrm, (hdep_iff τ hτv).1 hτd⟩ (heq ▸ Submodule.map_mono hτle)
    have : y.cone.map eTot ≤ (τ.map rTot).map eTot := Submodule.map_mono hyle
    rwa [hx_eq, hmap_er τ hτv] at this

end ConeComplex.Cobordism

end HodgeAtoms
