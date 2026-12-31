module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.AffineScheme

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- For a class of affine open immersions into a scheme that is stable under passing to smaller affine
opens, the intersection of two images is the union of the images it contains. -/
theorem inf_eq_sSup_of_affine_charts {P : Scheme.{u}}
    (G : ∀ {A : CommRingCat.{u}}, (Spec A ⟶ P) → Prop)
    (hG : ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P), G a → IsOpenImmersion a)
    (hres : ∀ {A A' : CommRingCat.{u}} (a : Spec A ⟶ P) (j : Spec A' ⟶ Spec A) [IsOpenImmersion j],
      G a → G (j ≫ a))
    (B : Set P.Opens) (hB : ∀ U, U ∈ B ↔ ∃ (A : CommRingCat.{u}) (a : Spec A ⟶ P),
      G a ∧ Set.range a = U) (U : P.Opens) (hU : U ∈ B) (V : P.Opens) :
    U ⊓ V = sSup {W | W ∈ B ∧ W ≤ U ⊓ V} := by
  refine le_antisymm (fun p hp => ?_) (sSup_le fun W hW => hW.2)
  obtain ⟨hpU, hpV⟩ := hp
  obtain ⟨A, a, ha, hr⟩ := (hB U).mp hU
  have ho := hG a ha
  obtain ⟨z, rfl⟩ : p ∈ Set.range a := hr ▸ hpU
  obtain ⟨_, ⟨W, hW, rfl⟩, hzW, hWV⟩ := (Spec A).isBasis_affineOpens.exists_subset_of_mem_open
    (show z ∈ ((a ⁻¹ᵁ V : (Spec A).Opens) : Set (Spec A)) from hpV) (a ⁻¹ᵁ V).isOpen
  replace hW : IsAffineOpen W := hW
  have hWr : Set.range hW.fromSpec = W := hW.range_fromSpec
  have hr' : Set.range (hW.fromSpec ≫ a) = a '' W := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hWr]
  have ho' : IsOpenImmersion (hW.fromSpec ≫ a) := inferInstance
  have hopen : IsOpen (a '' (W : Set (Spec A))) := hr' ▸ ho'.base_open.isOpen_range
  refine TopologicalSpace.Opens.mem_sSup.mpr ⟨⟨a '' W, hopen⟩, ⟨(hB _).mpr
    ⟨_, hW.fromSpec ≫ a, hres a hW.fromSpec ha, hr'⟩, ?_⟩, ⟨z, hzW, rfl⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨hr ▸ ⟨w, rfl⟩, hWV hw⟩

/-- The images of a covering class of affine charts cover. -/
theorem sSup_eq_top_of_affine_charts {P : Scheme.{u}}
    (G : ∀ {A : CommRingCat.{u}}, (Spec A ⟶ P) → Prop)
    (hcov : ∀ p : P, ∃ (A : CommRingCat.{u}) (a : Spec A ⟶ P) (z : Spec A), G a ∧ a z = p)
    (B : Set P.Opens) (hB : ∀ U, U ∈ B ↔ ∃ (A : CommRingCat.{u}) (a : Spec A ⟶ P),
      G a ∧ Set.range a = U)
    (hG : ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P), G a → IsOpenImmersion a) : sSup B = ⊤ := by
  refine top_le_iff.mp fun p _ => ?_
  obtain ⟨A, a, z, ha, rfl⟩ := hcov p
  have ho := hG a ha
  exact TopologicalSpace.Opens.mem_sSup.mpr ⟨a.opensRange, (hB _).mpr ⟨A, a, ha, rfl⟩, ⟨z, rfl⟩⟩

end HodgeAtoms
