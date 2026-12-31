module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public section
namespace HodgeAtoms
open CategoryTheory Limits Pretriangulated DerivedCategory
attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

/-- Low-degree comparison for two maps into the middle term of a triangle.
The first factors through the left term, and the second covers the right term. -/
theorem bigJFixed_low_triangle
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (T : Triangle (DerivedCategory C)) (ht : T ∈ distTriang _)
    {X Y : DerivedCategory C} (i : X ⟶ T.obj₁) (v : Y ⟶ T.obj₂)
    (hi : IsIso ((homologyFunctor C 0).map i))
    (hv : IsIso ((homologyFunctor C 0).map (v ≫ T.mor₂)))
    (ei : Epi ((homologyFunctor C (-1)).map i))
    (ev : Epi ((homologyFunctor C (-1)).map (v ≫ T.mor₂))) :
    IsIso ((homologyFunctor C 0).map (biprod.desc (i ≫ T.mor₁) v)) ∧
    Epi ((homologyFunctor C (-1)).map (biprod.desc (i ≫ T.mor₁) v)) := by
  rw [Functor.map_comp] at hv ev
  let H := homologyFunctor C 0
  have epiPair (n : ℤ)
      (e : Epi ((homologyFunctor C n).map i)) (e' : Epi ((homologyFunctor C n).map v ≫ (homologyFunctor C n).map T.mor₂)) :
      Epi ((homologyFunctor C n).map (biprod.desc (i ≫ T.mor₁) v)) := by
    rw [← biprod.mapBiprod_hom_desc, Functor.map_comp]
    suffices Epi (biprod.desc ((homologyFunctor C n).map i ≫ (homologyFunctor C n).map T.mor₁) ((homologyFunctor C n).map v)) by infer_instance
    have eb := epi_of_epi ((homologyFunctor C n).map v) ((homologyFunctor C n).map T.mor₂)
    have h : (ShortComplex.mk ((homologyFunctor C n).map T.mor₁)
        ((homologyFunctor C n).map T.mor₂) (H.homologySequence_comp T ht n)).Exact :=
      H.homologySequence_exact₂ T ht n
    rw [Preadditive.epi_iff_cancel_zero]
    intro P g hg
    have h₁ : (homologyFunctor C n).map T.mor₁ ≫ g = 0 := by
      apply (cancel_epi ((homologyFunctor C n).map i)).mp
      rw [comp_zero, ← Category.assoc, ← biprod.inl_desc ((homologyFunctor C n).map i ≫ (homologyFunctor C n).map T.mor₁)
        ((homologyFunctor C n).map v), Category.assoc, hg, comp_zero]
    have h₂ : (homologyFunctor C n).map v ≫ g = 0 := by
      rw [← biprod.inr_desc ((homologyFunctor C n).map i ≫ (homologyFunctor C n).map T.mor₁) ((homologyFunctor C n).map v), Category.assoc, hg, comp_zero]
    let d := h.desc g h₁
    have hd : (homologyFunctor C n).map T.mor₂ ≫ d = g := h.g_desc g h₁
    have hz : d = 0 := by
      apply (cancel_epi ((homologyFunctor C n).map v ≫ (homologyFunctor C n).map T.mor₂)).mp
      rw [Category.assoc, hd, h₂, comp_zero]
    rw [← hd, hz, comp_zero]
  refine ⟨?_, epiPair (-1) ei ev⟩
  have ep := epiPair 0 (by infer_instance) (by infer_instance)
  have ma : Mono (H.map T.mor₁) := by
    apply (H.homologySequence_mono_shift_map_mor₁_iff T ht (-1) 0 (by decide)).mpr
    apply (H.homologySequence_epi_shift_map_mor₂_iff T ht (-1) 0 (by decide)).mp
    exact epi_of_epi ((homologyFunctor C (-1)).map v) ((homologyFunctor C (-1)).map T.mor₂)
  refine @isIso_of_mono_of_epi _ _ _ _ _ _ ?_ ep
  rw [← biprod.mapBiprod_hom_desc, Functor.map_comp]
  let a := H.map i ≫ H.map T.mor₁
  let b := H.map T.mor₂
  let w := H.map v
  have mw : Mono (w ≫ b) := by change Mono ((homologyFunctor C 0).map v ≫ (homologyFunctor C 0).map T.mor₂); infer_instance
  have mai : Mono a := by
    unfold a
    have : Mono (H.map i) := by unfold H; infer_instance
    infer_instance
  suffices Mono (biprod.desc a w) by
    change Mono (((homologyFunctor C 0).mapBiprod X Y).hom ≫ biprod.desc a w)
    infer_instance
  have z : a ≫ b = 0 := by
    dsimp only [a,b]
    rw [Category.assoc, ← H.map_comp, comp_distTriang_mor_zero₁₂ _ ht, H.map_zero, comp_zero]
  have eq : biprod.desc a w ≫ b = biprod.snd ≫ (w ≫ b) := by
    ext <;> simp [z]
  rw [Preadditive.mono_iff_cancel_zero]
  intro P g hg
  have hs : g ≫ biprod.snd = 0 := by
    apply (cancel_mono (w ≫ b)).mp
    rw [Category.assoc, ← eq, ← Category.assoc, hg, zero_comp, zero_comp]
  have fac : (g ≫ biprod.fst) ≫ biprod.inl = g := by ext <;> simp [hs]
  have hf : g ≫ biprod.fst = 0 := by
    apply (cancel_mono a).mp
    rw [← biprod.inl_desc a w, ← Category.assoc, fac, hg, zero_comp]
  rw [← fac, hf, zero_comp]

end HodgeAtoms
