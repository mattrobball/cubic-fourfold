module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

@[blueprint "dominant_graph_resolution.lift_to_birational_model"]
theorem dominantGraphClosureLiftToBirationalModel
    {X Y Z : Scheme} [PreirreducibleSpace X] [Nonempty X]
    (f : X ⟶ Z) [IsDominant f] (r : Y ⟶ Z)
    (hr : Scheme.BirationalOver r (𝟙 Z)) :
    ∃ (U : X.Opens), Dense (U : Set X) ∧
      ∃ (g : U.toScheme ⟶ Y), g ≫ r = U.ι ≫ f ∧ IsDominant g := by
  classical
  obtain ⟨e, he⟩ := hr
  let U : X.Opens := f ⁻¹ᵁ e.target
  haveI : Nonempty Z := ⟨f.base (Classical.choice (inferInstance : Nonempty X))⟩
  haveI : Nonempty e.target :=
    TopologicalSpace.Opens.nonempty_coeSort.mpr e.dense_target.nonempty
  have hUne : (U : Set X).Nonempty :=
    TopologicalSpace.Opens.nonempty_coeSort.mp
      (Scheme.Hom.nonempty_preimage_of_isDominant f e.target)
  have hU : Dense (U : Set X) :=
    (preirreducibleSpace_iff_open_dense X).mp inferInstance U.2 hUne
  let g : U.toScheme ⟶ Y := (f ∣_ e.target) ≫ e.iso.inv ≫ e.source.ι
  have he' : e.iso.hom ≫ e.target.ι = e.source.ι ≫ r := by
    simpa [Scheme.PartialIso.IsOver] using he
  have hinv : e.iso.inv ≫ e.source.ι ≫ r = e.target.ι := by
    calc
      e.iso.inv ≫ e.source.ι ≫ r = e.iso.inv ≫ (e.iso.hom ≫ e.target.ι) := by
        rw [← he']
      _ = (e.iso.inv ≫ e.iso.hom) ≫ e.target.ι := by simp [Category.assoc]
      _ = e.target.ι := by simp
  have hRestrict : IsDominant (f ∣_ e.target) := by
    haveI : IsDominant U.ι := Opens.isDominant_ι hU
    have hcomp : IsDominant ((f ∣_ e.target) ≫ e.target.ι) := by
      rw [morphismRestrict_ι]
      infer_instance
    letI : IsDominant ((f ∣_ e.target) ≫ e.target.ι) := hcomp
    exact IsDominant.of_comp_of_isOpenImmersion (f ∣_ e.target) e.target.ι
  have hInv : IsDominant e.iso.inv := by infer_instance
  have hSource : IsDominant e.source.ι := Opens.isDominant_ι e.dense_source
  letI : IsDominant (f ∣_ e.target) := hRestrict
  letI : IsDominant e.iso.inv := hInv
  letI : IsDominant e.source.ι := hSource
  have hgDom : IsDominant g := by
    dsimp [g]
    infer_instance
  refine ⟨U, hU, g, ?_, hgDom⟩
  dsimp [g]
  calc
    (f ∣_ e.target) ≫ e.iso.inv ≫ e.source.ι ≫ r =
        (f ∣_ e.target) ≫ (e.iso.inv ≫ e.source.ι ≫ r) := by
      simp only [Category.assoc]
    _ = (f ∣_ e.target) ≫ e.target.ι := by rw [hinv]
    _ = U.ι ≫ f := by simpa [U] using (morphismRestrict_ι f e.target)

end HodgeAtoms
