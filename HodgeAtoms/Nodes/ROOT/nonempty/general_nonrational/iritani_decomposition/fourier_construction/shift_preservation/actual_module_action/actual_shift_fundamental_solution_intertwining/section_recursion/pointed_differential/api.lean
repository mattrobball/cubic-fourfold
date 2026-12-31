module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.pointed_cotangent_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.pointed_differential
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.pointed_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.cotangent_comparison

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open Scheme.Modules Stacks.AlgebraicGeometry.Scheme.Hom

namespace HodgeAtoms
variable {R : Type} [CommRing R] (X : Scheme.{0}) [X.Over (Spec (.of R))]
local notation "S" => Spec (CommRingCat.of R)

/-- The comparison over an affine base intertwines the maps on every
generalized cotangent fibre fixed by an endomorphism over the base. -/
theorem pointedRelativeDifferential_compare :
    ∃ e : relativeDifferentials (X ↘ S) ≅ X.relativeDifferentials R,
    ∀ (f : X ⟶ X) [f.IsOver S] (hf : f ≫ (X ↘ S) = (X ↘ S) ≫ 𝟙 S)
      {T : Scheme.{0}} (x : T ⟶ X) (hx : x ≫ f = x),
    let Ω := X.relativeDifferentials R
    pointedRelativeDifferential x x f (X ↘ S) (X ↘ S) (𝟙 S) hf hx ≫ (pullback x).map e.hom =
      (pullback x).map e.hom ≫ (pullbackCongr hx.symm).hom.app Ω ≫
      (pullbackComp x f).inv.app Ω ≫ (pullback x).map (cotangentMap R f) := by
  obtain ⟨e, he⟩ := seidelCotangentComparison_naturality (R := R) X
  refine ⟨e, ?_⟩
  intro f _ hf T x hx Ω
  unfold pointedRelativeDifferential
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, he f hf, Functor.map_comp]
  have h : (pullbackCongr hx.symm).hom.app Ω = (pullbackCongr hx).inv.app Ω := by
    simp [pullbackCongr]
  rw [h, (pullbackCongr hx).inv.naturality_assoc, (pullbackComp x f).inv.naturality_assoc]
  rfl


section
local notation "Pt" => Spec (CommRingCat.of ℂ)
variable {A B T Z : Scheme.{0}} [A.Over Pt] [B.Over Pt]

/-- Compare absolute cotangent maps in the two models at any compatible points. -/
theorem pointedCotangentMap_compare (x : T ⟶ A) (y : T ⟶ B)
    (f : A ⟶ B) [f.IsOver Pt] (hf : f ≫ (B ↘ Pt) = (A ↘ Pt) ≫ 𝟙 Pt) (hx : x ≫ f = y) :
    let a := (seidelCotangentComparisonOverSpec (R := ℂ) A).choose
    let b := (seidelCotangentComparisonOverSpec (R := ℂ) B).choose
    pointedRelativeDifferential x y f (A ↘ Pt) (B ↘ Pt) (𝟙 Pt) hf hx ≫ (pullback x).map a.hom =
      (pullback y).map b.hom ≫ pointedCotangentMap x y f hx := by
  intro a b
  have he : relativeDifferentialsMap f (B ↘ Pt) (A ↘ Pt) (𝟙 Pt) hf ≫ a.hom =
      (pullback f).map b.hom ≫ cotangentMap ℂ f := seidelCotangentComparisonMap A B f hf
  unfold pointedRelativeDifferential
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, he, Functor.map_comp,
    pointedCotangentMap_eq]
  have h : (pullbackCongr hx.symm).hom.app (B.relativeDifferentials ℂ) =
      (pullbackCongr hx).inv.app _ := by simp [pullbackCongr]
  rw [h, (pullbackCongr hx).inv.naturality_assoc, (pullbackComp x f).inv.naturality_assoc]
  rfl

/-- Passing from absolute to relative differentials before restricting
to a fibre gives the ordinary differential of the fibre inclusion. -/
theorem pointedRelativeDifferential_changeBase (p : B ⟶ Z) (g : Z ⟶ Pt)
    (hp : 𝟙 B ≫ (B ↘ Pt) = p ≫ g) :
    let b := (seidelCotangentComparisonOverSpec (R := ℂ) B).choose
    let q := b.inv ≫ (pullbackId B).inv.app (relativeDifferentials (B ↘ Pt)) ≫
      relativeDifferentialsMap (𝟙 B) (B ↘ Pt) p g hp
    ∀ (x : T ⟶ A) (y : T ⟶ B)
      (f : A ⟶ B) [f.IsOver Pt] (i : Pt ⟶ Z) (hf : f ≫ p = (A ↘ Pt) ≫ i) (hx : x ≫ f = y),
    let a := (seidelCotangentComparisonOverSpec (R := ℂ) A).choose
    (pullback y).map q ≫ pointedRelativeDifferential x y f (A ↘ Pt) p i hf hx =
      pointedCotangentMap x y f hx ≫ (pullback x).map a.inv := by
  intro b q x y f inst i hf hx a
  have ho : f ≫ (B ↘ Pt) = (A ↘ Pt) ≫ 𝟙 Pt := inst.comp_over.trans (Category.comp_id _).symm
  let L := relativeDifferentials (B ↘ Pt)
  have hy : (pullbackComp y (𝟙 B)).inv.app L ≫ (pullback y).map ((pullbackId B).hom.app L) =
      (pullbackCongr (Category.comp_id y)).hom.app L := by
    have pg := NatTrans.congr_app (Scheme.Modules.pseudofunctor_left_unitality y) L
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app] at pg
    simp only [Functor.comp_obj, eqToHom_app] at pg
    simpa [Scheme.Modules.pullbackCongr] using pg
  have hq : (pullback y).map q = (pullback y).map b.inv ≫
      pointedRelativeDifferential y y (𝟙 B) p (B ↘ Pt) g hp (Category.comp_id y) := by
    have hv : (pullback y).map ((pullbackId B).inv.app L) =
        (pullbackCongr (Category.comp_id y)).inv.app L ≫ (pullbackComp y (𝟙 B)).inv.app L := by
      rw [← cancel_mono ((pullback y).map ((pullbackId B).hom.app L)), Category.assoc,
        hy, Iso.inv_hom_id_app, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
      rfl
    unfold q pointedRelativeDifferential
    rw [Functor.map_comp, Functor.map_comp, hv, Category.assoc]
  have he := pointedRelativeDifferential_comp x y y f (𝟙 B) f (A ↘ Pt) p (B ↘ Pt)
    i g (𝟙 Pt) hf hp ho hx (Category.comp_id y) hx (Category.comp_id _)
  have ht := pointedCotangentMap_compare x y f ho hx
  change _ ≫ (pullback x).map a.hom = (pullback y).map b.hom ≫ _ at ht
  rw [hq, Category.assoc, he, ← cancel_mono ((pullback x).map a.hom), Category.assoc,
    ht, ← Category.assoc, ← Functor.map_comp, b.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.assoc, ← Functor.map_comp, a.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end
end HodgeAtoms
