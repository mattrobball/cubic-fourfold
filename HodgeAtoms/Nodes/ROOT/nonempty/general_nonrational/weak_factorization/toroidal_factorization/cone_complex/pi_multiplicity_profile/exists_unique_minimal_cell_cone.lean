module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api

/-!
# The minimal supporting cell of a global cone

Every global cone of a cobordism over a regular cone complex has exactly one representative all of
whose ray coordinates are nonzero somewhere. Every representative restricts to it.
-/

public section

namespace HodgeAtoms

universe u

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism}

namespace CellCone

/-- A cone over a cell is its own restriction to that cell. -/
theorem IsFaceRestriction.refl (x : B.CellCone) : x.IsFaceRestriction x := by
  refine isFaceRestriction_iff.2 ⟨(PreConeComplex.isRegular_iff.1 K.isRegular).2.2.1 _,
    subset_rfl, fun v _ r hr => (hr r.2).elim, ?_⟩
  exact (PointedCone.map_id x.cone).symm

/-- Restriction to a face is transitive. -/
theorem IsFaceRestriction.trans {x y z : B.CellCone} (hxy : x.IsFaceRestriction y)
    (hyz : y.IsFaceRestriction z) : x.IsFaceRestriction z := by
  obtain ⟨f₁, h₁, v₁, e₁⟩ := isFaceRestriction_iff.1 hxy
  obtain ⟨f₂, h₂, v₂, e₂⟩ := isFaceRestriction_iff.1 hyz
  refine isFaceRestriction_iff.2
    ⟨(PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.1 _ _ _ f₂ f₁, h₂.trans h₁,
      fun v hv r hr => ?_, ?_⟩
  · by_cases hry : r.1 ∈ K.rays y.cell
    · refine v₂ (((LinearMap.funLeft ℝ ℝ (Set.inclusion h₁)).prodMap LinearMap.id) v) ?_
        ⟨r.1, hry⟩ hr
      rw [e₁]
      exact ⟨v, hv, rfl⟩
    · exact v₁ v hv r hry
  · rw [e₂, e₁, PointedCone.map_map]
    rfl

/-- Every cone over a cell has exactly one fully supported restriction to a face. -/
theorem existsUnique_isFaceRestriction_isFullySupported (x : B.CellCone) :
    ∃! y : B.CellCone, x.IsFaceRestriction y ∧ y.IsFullySupported := by
  obtain ⟨-, -, -, -, -, -, hface, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  let S : Set K.Ray := {r | ∃ hr : r ∈ K.rays x.cell, ∃ v ∈ x.cone, v.1 ⟨r, hr⟩ ≠ 0}
  have hS : S ⊆ K.rays x.cell := fun r hr => hr.1
  obtain ⟨d, ⟨hdx, hdS⟩, hd⟩ := hface x.cell S hS
  have hsub : K.rays d ⊆ K.rays x.cell := hdS ▸ hS
  have hvan : ∀ v ∈ x.cone, ∀ r : K.rays x.cell, r.1 ∉ K.rays d → v.1 r = 0 := by
    intro v hv r hr
    by_contra h0
    exact hr (hdS ▸ ⟨r.2, v, hv, h0⟩)
  let y : B.CellCone :=
    ⟨d, x.cone.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)).prodMap LinearMap.id), by
      rw [B.face_compat x.cell d hsub hdx]
      exact ⟨x.cone, ⟨x.mem, hvan⟩, rfl⟩⟩
  refine ⟨y, ⟨isFaceRestriction_iff.2 ⟨hdx, hsub, hvan, rfl⟩,
    isFullySupported_iff.2 fun r => ?_⟩, ?_⟩
  · have hr : r.1 ∈ S := hdS ▸ r.2
    obtain ⟨hr', v, hv, hv0⟩ := hr
    exact ⟨_, ⟨v, hv, rfl⟩, hv0⟩
  · rintro ⟨d', τ, hτ⟩ ⟨hres, hfull⟩
    obtain ⟨hf, hsub₀, hvan', he₀⟩ := isFaceRestriction_iff.1 hres
    have hsub' : K.rays d' ⊆ K.rays x.cell := hsub₀
    have he : τ = x.cone.map
        ((LinearMap.funLeft ℝ ℝ (Set.inclusion hsub')).prodMap LinearMap.id) := he₀
    clear he₀
    subst he
    have hfull' := isFullySupported_iff.1 hfull
    have hd' : d' = d := by
      refine hd d' ⟨hf, Set.Subset.antisymm (fun r hr => ?_) fun r hr => ?_⟩
      · obtain ⟨_, ⟨v, hv, rfl⟩, hv0⟩ := hfull' ⟨r, hr⟩
        exact ⟨hsub' hr, v, hv, hv0⟩
      · obtain ⟨hr', v, hv, hv0⟩ := hr
        by_contra hrd
        exact hv0 (hvan' v hv ⟨r, hr'⟩ hrd)
    subst hd'
    rfl

end CellCone

/-- Every global cone has exactly one fully supported representative. -/
@[blueprint "exists_unique_minimal_cell_cone"]
theorem existsUnique_minimalCellCone (g : B.GlobalCone) :
    ∃! x : B.CellCone, x.toGlobal = g ∧ x.IsFullySupported := by
  have key : ∀ x y : B.CellCone, Relation.EqvGen CellCone.IsFaceRestriction x y →
      ∀ z, (x.IsFaceRestriction z ∧ z.IsFullySupported) ↔
        (y.IsFaceRestriction z ∧ z.IsFullySupported) := by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      intro z
      refine ⟨fun hz => ?_, fun hz => ⟨h.trans hz.1, hz.2⟩⟩
      obtain ⟨w, hw, -⟩ := y.existsUnique_isFaceRestriction_isFullySupported
      exact (x.existsUnique_isFaceRestriction_isFullySupported.unique hz
        ⟨h.trans hw.1, hw.2⟩) ▸ hw
    | refl x => exact fun _ => Iff.rfl
    | symm x y _ ih => exact fun z => (ih z).symm
    | trans x y z _ _ ih₁ ih₂ => exact fun w => (ih₁ w).trans (ih₂ w)
  obtain ⟨x, rfl⟩ := CellCone.toGlobal_surjective g
  obtain ⟨y, hy, -⟩ := x.existsUnique_isFaceRestriction_isFullySupported
  refine ⟨y, ⟨?_, hy.2⟩, fun z hz => ?_⟩
  · exact CellCone.toGlobal_eq_toGlobal_iff.2 (.symm _ _ (.rel _ _ hy.1))
  · refine x.existsUnique_isFaceRestriction_isFullySupported.unique ?_ hy
    exact (key z x (CellCone.toGlobal_eq_toGlobal_iff.1 hz.1) z).1 ⟨.refl z, hz.2⟩

end ConeComplex.Cobordism

end HodgeAtoms
