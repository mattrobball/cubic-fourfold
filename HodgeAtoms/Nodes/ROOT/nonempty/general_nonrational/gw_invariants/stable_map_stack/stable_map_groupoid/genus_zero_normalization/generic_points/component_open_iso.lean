module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Restrict

public section

universe u

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- An isomorphism of noetherian schemes carries the open part of an irreducible component lying
on no other component to the corresponding open part. -/
@[blueprint "irreducible_component_open_iso"]
theorem exists_irreducibleComponentOpen_iso {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (φ : X ≅ Y) {Z : Set Y} (hZ : Z ∈ irreducibleComponents Y) :
    φ.hom ⁻¹' Z ∈ irreducibleComponents X ∧
      ∃ a : (X.irreducibleComponentOpen (φ.hom ⁻¹' Z)).toScheme ≅
          (Y.irreducibleComponentOpen Z).toScheme,
        a.hom ≫ (Y.irreducibleComponentOpen Z).ι =
          (X.irreducibleComponentOpen (φ.hom ⁻¹' Z)).ι ≫ φ.hom := by
  let h : X ≃ₜ Y := Scheme.homeoOfIso φ
  have hpre {S T : Type u} [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T) {W : Set T}
      (hW : W ∈ irreducibleComponents T) : e ⁻¹' W ∈ irreducibleComponents S := by
    have himg (A : Set T) (hA : IsIrreducible A) : IsIrreducible (e ⁻¹' A) := by
      have hA' := hA.image e.symm e.symm.continuous.continuousOn
      have hEq : e.symm '' A = e ⁻¹' A := by
        ext s
        constructor
        · rintro ⟨a, ha, rfl⟩
          simpa using ha
        · exact fun hs => ⟨e s, hs, e.symm_apply_apply s⟩
      rwa [hEq] at hA'
    refine ⟨himg W hW.1, fun A hA hWA s hs => ?_⟩
    have hA' : IsIrreducible (e '' A) := hA.image e e.continuous.continuousOn
    exact hW.2 hA' (fun w hw => ⟨e.symm w, hWA (by simpa using hw), by simp⟩) ⟨s, hs, rfl⟩
  have hmem (x : X) : x ∈ X.irreducibleComponentOpen (φ.hom ⁻¹' Z) ↔
      φ.hom x ∈ Y.irreducibleComponentOpen Z := by
    change x ∉ ⋃₀ (irreducibleComponents X \ {h ⁻¹' Z}) ↔
      h x ∉ ⋃₀ (irreducibleComponents Y \ {Z})
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨W, ⟨hW, hWZ⟩, hxW⟩
      refine ⟨h.symm ⁻¹' W, ⟨hpre h.symm hW, fun hEq => hWZ ?_⟩, by simpa using hxW⟩
      rw [Set.mem_singleton_iff] at hEq ⊢
      rw [← hEq]
      ext w
      simp
    · rintro ⟨W, ⟨hW, hWZ⟩, hxW⟩
      exact ⟨h ⁻¹' W, ⟨hpre h hW, fun hEq => hWZ (h.surjective.preimage_injective hEq)⟩, hxW⟩
  have hr : Set.range ((X.irreducibleComponentOpen (φ.hom ⁻¹' Z)).ι ≫ φ.hom) =
      Set.range (Y.irreducibleComponentOpen Z).ι := by
    rw [Scheme.Opens.range_ι, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Scheme.Opens.range_ι]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).mp hx
    · intro hy
      have hxy : φ.hom (φ.inv y) = y := by
        rw [← Scheme.Hom.comp_apply, φ.inv_hom_id]
        rfl
      exact ⟨φ.inv y, (hmem _).mpr (hxy.symm ▸ hy), hxy⟩
  exact ⟨hpre h hZ, IsOpenImmersion.isoOfRangeEq _ _ hr,
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩

end HodgeAtoms
