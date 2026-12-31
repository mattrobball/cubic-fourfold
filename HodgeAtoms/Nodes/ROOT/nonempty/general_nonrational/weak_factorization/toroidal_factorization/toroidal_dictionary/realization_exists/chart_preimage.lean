module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Toric.Algebraic.Fan.Scheme
import TauCeti.Geometry.Toric.Algebraic.Fan.SubfanScheme

/-!
# Affine toric charts under an injective morphism of fans
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Toric

namespace HodgeAtoms

/-- Charts of smaller cones of a fan are contained in charts of larger cones. -/
theorem range_affineToricChartι_mono {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (Φ : TauCeti.Toric.Fan i) {ρ σ : Φ.cones} (h : ρ.1 ≤ σ.1) :
    Set.range (Φ.affineToricChartι ρ) ⊆ Set.range (Φ.affineToricChartι σ) := by
  rw [← TauCeti.Toric.Fan.faceAffineToricSchemeMap_comp_affineToricChartι
    (Φ.isFaceOf_of_le σ.2 ρ.2 h)]
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Hom.comp_apply]
  exact ⟨_, rfl⟩

/-- Let `f` be a morphism of fans whose real linear map is injective and which carries the cone `σ`
onto a cone `σ'`. A point of the source lies in the chart of `σ` exactly when its image lies in the
chart of `σ'`. -/
theorem algebraicMap_mem_range_affineToricChartι_iff {N V N' V' : Type} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V'] {i : N →+ V}
    {i' : N' →+ V'} {Φ : TauCeti.Toric.Fan i} {Ψ : TauCeti.Toric.Fan i'} (f : FanHom Φ Ψ)
    (hf : Function.Injective f.realMap) (σ : Φ.cones) (σ' : Ψ.cones)
    (h : σ'.1 = σ.1.map f.realMap) (y : Φ.algebraicRealization) :
    f.algebraicMap y ∈ Set.range (Ψ.affineToricChartι σ') ↔
      y ∈ Set.range (Φ.affineToricChartι σ) := by
  let S : Set (PointedCone ℝ V') := {ρ | ρ.IsFaceOf σ'.1}
  have hS : S ⊆ Ψ.cones := fun ρ hρ => Ψ.mem_of_isFaceOf σ'.2 hρ
  have hface : ∀ ⦃ρ υ⦄, ρ ∈ S → υ.IsFaceOf ρ → υ ∈ S := fun ρ υ h1 h2 => h2.trans h1
  have key := f.range_preimageSubfanAlgebraicMap S hS hface
  rw [TauCeti.Toric.Fan.range_subfanInclusion_algebraicMap,
    TauCeti.Toric.Fan.range_subfanInclusion_algebraicMap] at key
  constructor
  · intro hy
    have h1 : y ∈ f.algebraicMap ⁻¹' ⋃ ρ : (Ψ.subfan S hS hface).cones, Set.range
        (Ψ.affineToricChartι ⟨ρ.val, hS (by simpa only [TauCeti.Toric.Fan.subfan_cones] using ρ.property)⟩) :=
      Set.mem_iUnion.2 ⟨⟨σ'.1, by
        rw [TauCeti.Toric.Fan.subfan_cones]; exact PointedCone.IsFaceOf.refl _⟩, hy⟩
    rw [← key] at h1
    obtain ⟨ρ, hρ⟩ := Set.mem_iUnion.1 h1
    have hρS : ρ.1 ∈ f.preimageCones S := by
      simpa only [TauCeti.Toric.Fan.subfan_cones] using ρ.2
    have hρΦ := f.preimageCones_subset S hρS
    have h2 : (f.leastCone hρΦ).IsFaceOf σ'.1 := (f.mem_preimageCones_iff S hρΦ).1 hρS
    refine range_affineToricChartι_mono Φ (ρ := ⟨ρ.1, hρΦ⟩) (fun v hv => ?_) hρ
    have h3 : f.realMap v ∈ σ'.1 := h2.le (f.map_le_leastCone hρΦ ⟨v, hv, rfl⟩)
    rw [h] at h3
    obtain ⟨w, hw, hwv⟩ := h3
    exact hf hwv ▸ hw
  · intro hy
    have h1 : f.leastCone σ.2 ≤ σ'.1 := f.leastCone_le σ.2 σ'.2 h.ge
    have h2 : σ.1 ∈ f.preimageCones S :=
      (f.mem_preimageCones_iff S σ.2).2 (Ψ.isFaceOf_of_le σ'.2 (f.leastCone_mem σ.2) h1)
    have h3 : y ∈ f.algebraicMap ⁻¹' ⋃ ρ : (Ψ.subfan S hS hface).cones, Set.range
        (Ψ.affineToricChartι ⟨ρ.val, hS (by simpa only [TauCeti.Toric.Fan.subfan_cones] using ρ.property)⟩) := by
      rw [← key]
      exact Set.mem_iUnion.2 ⟨⟨σ.1, by rw [TauCeti.Toric.Fan.subfan_cones]; exact h2⟩, hy⟩
    obtain ⟨ρ, hρ⟩ := Set.mem_iUnion.1 h3
    have h4 : ρ.1 ∈ S := by simpa only [TauCeti.Toric.Fan.subfan_cones] using ρ.2
    exact range_affineToricChartι_mono Ψ (ρ := ⟨ρ.1, hS h4⟩) (PointedCone.IsFaceOf.le h4) hρ

end HodgeAtoms
