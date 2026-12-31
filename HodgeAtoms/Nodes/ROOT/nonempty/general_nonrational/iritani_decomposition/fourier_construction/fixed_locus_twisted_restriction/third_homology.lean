module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import StacksCore.Algebra.Homology.ExactSequence

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ComposableArrows DerivedCategory DerivedCategory.HomologySequence

namespace HodgeAtoms

/-- A map of distinguished triangles whose first two components are isomorphisms on homology in
degree zero, the second also epi in degree minus one, has third component with the same two
properties, when the first objects have no homology in degree one. -/
theorem bigJFixed_third_homology {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {T U : Triangle (DerivedCategory C)} (ht : T ∈ distTriang _) (hu : U ∈ distTriang _)
    (f : T ⟶ U)
    (a₀ : IsIso ((homologyFunctor C 0).map f.hom₁))
    (b₀ : IsIso ((homologyFunctor C 0).map f.hom₂))
    (b₁ : Epi ((homologyFunctor C (-1)).map f.hom₂))
    (za : IsZero ((homologyFunctor C 1).obj T.obj₁))
    (zb : IsZero ((homologyFunctor C 1).obj U.obj₁)) :
    IsIso ((homologyFunctor C 0).map f.hom₃) ∧ Epi ((homologyFunctor C (-1)).map f.hom₃) := by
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
  have ep : Epi ((H (-1)).map f.hom₃) := by
    let R := fun V : Triangle (DerivedCategory C) =>
      mk₃ ((H (-1)).map V.mor₂) (δ V (-1) 0) ((H 0).map V.mor₁)
    have hx (V) (hv : V ∈ distTriang _) : (R V).Exact :=
      (Stacks.CategoryTheory.ComposableArrows.exact_mk₃_iff _ _ _ (comp_δ V hv (-1) 0)
        (δ_comp V hv (-1) 0)).mpr ⟨exact₃ V hv (-1) 0, exact₁ V hv (-1) 0⟩
    let g : R T ⟶ R U := homMk₃ ((H (-1)).map f.hom₂) ((H (-1)).map f.hom₃)
      ((H 0).map f.hom₁) ((H 0).map f.hom₂) (b (-1)) (c (-1) 0 rfl) (a 0)
    exact Abelian.epi_of_epi_of_epi_of_mono g (hx T ht) (hx U hu) b₁
      (show Epi ((homologyFunctor C 0).map f.hom₁) by infer_instance)
      (show Mono ((homologyFunctor C 0).map f.hom₂) by infer_instance)
  have mi : Mono ((H 0).map f.hom₃) := by
    let R := fun V : Triangle (DerivedCategory C) =>
      mk₃ ((H 0).map V.mor₁) ((H 0).map V.mor₂) (δ V 0 1)
    have hx (V) (hv : V ∈ distTriang _) : (R V).Exact :=
      (Stacks.CategoryTheory.ComposableArrows.exact_mk₃_iff _ _ _ (z V hv 0)
        (comp_δ V hv 0 1)).mpr ⟨exact₂ V hv 0, exact₃ V hv 0 1⟩
    let g : R T ⟶ R U := homMk₃ ((H 0).map f.hom₁) ((H 0).map f.hom₂)
      ((H 0).map f.hom₃) ((H 1).map f.hom₁) (a 0) (b 0) (c 0 1 rfl)
    exact Abelian.mono_of_epi_of_mono_of_mono g (hx T ht) (hx U hu)
      (show Epi ((homologyFunctor C 0).map f.hom₁) by infer_instance)
      (show Mono ((homologyFunctor C 0).map f.hom₂) by infer_instance)
      ⟨fun _ _ _ => za.eq_of_tgt _ _⟩
  have e₀ : Epi ((H 0).map f.hom₃) := by
    have hU : Epi ((homologyFunctor C 0).map U.mor₂) :=
      (epi_homologyMap_mor₂_iff U hu 0 1).mpr (zb.eq_of_tgt _ _)
    have hc : Epi ((homologyFunctor C 0).map f.hom₂ ≫ (homologyFunctor C 0).map U.mor₂) :=
      inferInstance
    exact epi_of_epi_fac (b 0 : _ = (homologyFunctor C 0).map f.hom₂ ≫ _)
  exact ⟨@isIso_of_mono_of_epi _ _ _ _ _ _ mi e₀, ep⟩

end HodgeAtoms
