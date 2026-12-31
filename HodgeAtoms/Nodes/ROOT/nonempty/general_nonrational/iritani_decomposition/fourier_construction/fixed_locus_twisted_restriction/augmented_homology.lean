module
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import StacksCore.Algebra.Homology.ExactSequence

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ComposableArrows DerivedCategory DerivedCategory.HomologySequence
namespace HodgeAtoms

/-- A comparison over the same shifted domain complex transfers the two obstruction
conditions to the relative arrow. No vanishing in degree one of the unshifted
domain complex is required. -/
theorem bigJFixed_augmented_homology {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {T U : Triangle (DerivedCategory C)} (ht : T ∈ distTriang _) (hu : U ∈ distTriang _)
    (f : T ⟶ U) (h : IsIso f.hom₃)
    (e : Epi ((homologyFunctor C (-1)).map f.hom₁))
    (i : IsIso ((homologyFunctor C 0).map f.hom₁))
    (m : Mono ((homologyFunctor C 1).map f.hom₁)) :
    IsIso ((homologyFunctor C 0).map f.hom₂) ∧ Epi ((homologyFunctor C (-1)).map f.hom₂) := by
  let H := homologyFunctor C
  have a (n : ℤ) : (H n).map T.mor₁ ≫ (H n).map f.hom₂ =
      (H n).map f.hom₁ ≫ (H n).map U.mor₁ := by
    rw [← Functor.map_comp, ← Functor.map_comp, f.comm₁]
  have b (n : ℤ) : (H n).map T.mor₂ ≫ (H n).map f.hom₃ =
      (H n).map f.hom₂ ≫ (H n).map U.mor₂ := by
    rw [← Functor.map_comp, ← Functor.map_comp, f.comm₂]
  have c (n k : ℤ) (p : n + 1 = k) :
      δ T n k p ≫ (H k).map f.hom₁ = (H n).map f.hom₃ ≫ δ U n k p :=
    ((H 0).homologySequenceδ_naturality f n k p).symm
  have z (V : Triangle (DerivedCategory C)) (hv : V ∈ distTriang _) (n : ℤ) :
      (H n).map V.mor₁ ≫ (H n).map V.mor₂ = 0 := by
    rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hv, Functor.map_zero]
  have ep (n k : ℤ) (p : n + 1 = k) (en : Epi ((H n).map f.hom₁))
      (mk : Mono ((H k).map f.hom₁)) : Epi ((H n).map f.hom₂) := by
    let R := fun V : Triangle (DerivedCategory C) =>
      mk₃ ((H n).map V.mor₁) ((H n).map V.mor₂) (δ V n k p)
    have hx (V) (hv : V ∈ distTriang _) : (R V).Exact :=
      (Stacks.CategoryTheory.ComposableArrows.exact_mk₃_iff _ _ _ (z V hv n)
        (comp_δ V hv n k p)).mpr ⟨exact₂ V hv n, exact₃ V hv n k p⟩
    let g : R T ⟶ R U := homMk₃ ((H n).map f.hom₁) ((H n).map f.hom₂)
      ((H n).map f.hom₃) ((H k).map f.hom₁) (a n) (b n) (c n k p)
    exact Abelian.epi_of_epi_of_epi_of_mono g (hx T ht) (hx U hu) en
      (show Epi ((H n).map f.hom₃) by infer_instance) mk
  have mi : Mono ((H 0).map f.hom₂) := by
    let R := fun V : Triangle (DerivedCategory C) =>
      mk₃ (δ V (-1) 0) ((H 0).map V.mor₁) ((H 0).map V.mor₂)
    have hx (V) (hv : V ∈ distTriang _) : (R V).Exact :=
      (Stacks.CategoryTheory.ComposableArrows.exact_mk₃_iff _ _ _ (δ_comp V hv (-1) 0)
        (z V hv 0)).mpr ⟨exact₁ V hv (-1) 0, exact₂ V hv 0⟩
    let g : R T ⟶ R U := homMk₃ ((H (-1)).map f.hom₃) ((H 0).map f.hom₁)
      ((H 0).map f.hom₂) ((H 0).map f.hom₃) (c (-1) 0 rfl) (a 0) (b 0)
    exact Abelian.mono_of_epi_of_mono_of_mono g (hx T ht) (hx U hu)
      (show Epi ((H (-1)).map f.hom₃) by infer_instance)
      (show Mono ((homologyFunctor C 0).map f.hom₁) by infer_instance)
      (show Mono ((H 0).map f.hom₃) by infer_instance)
  have he := ep 0 1 rfl (show Epi ((homologyFunctor C 0).map f.hom₁) by infer_instance) m
  exact ⟨@isIso_of_mono_of_epi _ _ _ _ _ _ mi he, ep (-1) 0 rfl e
    (show Mono ((homologyFunctor C 0).map f.hom₁) by infer_instance)⟩

end HodgeAtoms
