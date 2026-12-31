module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.Additive
import StacksFrontier.Homology.DerivedCategory.InverseSystem.DoubleResolution

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- A functor applied termwise to a complex supported in degrees zero and one gives the
two-term complex of any map isomorphic to the image of its differential. -/
@[blueprint "map_complex_iso_double_of_support"]
theorem nonempty_mapComplex_iso_double_of_support
    {A B : Type*} [Category* A] [Category* B] [HasZeroMorphisms A] [HasZeroMorphisms B]
    [HasZeroObject B] (F : A ⥤ B) [F.PreservesZeroMorphisms]
    (K : CochainComplex A ℤ) (hz : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero (K.X i))
    {A₀ A₁ : A} (φ : A₀ ⟶ A₁) (e₀ : A₀ ≅ K.X 0) (e₁ : A₁ ≅ K.X 1)
    (hd : φ = e₀.hom ≫ K.d 0 1 ≫ e₁.inv)
    {Y₀ Y₁ : B} (g : Y₀ ⟶ Y₁) (a₀ : F.obj A₀ ≅ Y₀) (a₁ : F.obj A₁ ≅ Y₁)
    (hn : F.map φ ≫ a₁.hom = a₀.hom ≫ g) :
    Nonempty ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅
      HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) g (by decide)) := by
  refine ⟨Stacks.DoubleResolution.isoDoubleOfSupport _ g (F.mapIso e₀.symm ≪≫ a₀)
    (F.mapIso e₁.symm ≪≫ a₁) (fun i h0 h1 => F.map_isZero (hz i h0 h1)) ?_⟩
  have h : K.d 0 1 = e₀.inv ≫ φ ≫ e₁.hom := by simp [hd]
  change (a₀.inv ≫ F.map e₀.hom) ≫ F.map (K.d 0 1) ≫ (F.map e₁.inv ≫ a₁.hom) = g
  simp only [h, F.map_comp, Category.assoc, Iso.map_hom_inv_id_assoc, hn,
    Iso.inv_hom_id_assoc]

end HodgeAtoms
