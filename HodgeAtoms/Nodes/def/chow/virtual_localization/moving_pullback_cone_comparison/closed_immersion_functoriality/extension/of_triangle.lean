module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_two_term

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms

set_option autoImplicit false

/-- Let `B` be a complex in degrees `-1` and `0` and let `E` be the cone, in the derived category, of a
map from an object `P` in degree `0` to `B`. Then `E` is represented by a complex in degrees `-1`
and `0` with the degree `0` term of `B`, whose degree `-1` term is an extension of `P` by that of
`B`. -/
theorem exists_twoTerm_of_triangle {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {B : CochainComplex C ℤ} {P : C} {A E : DerivedCategory C}
    (hBge : B.IsStrictlyGE (-1)) (hBle : B.IsStrictlyLE 0)
    (cmp : A ≅ DerivedCategory.Q.obj B)
    (δ : (DerivedCategory.singleFunctor C 0).obj P ⟶ A) (j : A ⟶ E)
    (d : E ⟶ ((DerivedCategory.singleFunctor C 0).obj P)⟦(1 : ℤ)⟧)
    (triangle : Triangle.mk δ j d ∈ distTriang _) :
    ∃ (T : CochainComplex C ℤ) (θ : DerivedCategory.Q.obj T ≅ E) (f : B ⟶ T)
      (g : T.X (-1) ⟶ P) (zero : f.f (-1) ≫ g = 0),
      T.IsStrictlyGE (-1) ∧ T.IsStrictlyLE 0 ∧
        j ≫ θ.inv = cmp.hom ≫ DerivedCategory.Q.map f ∧
        IsIso (f.f 0) ∧ (ShortComplex.mk (f.f (-1)) g zero).ShortExact := by
  let S := (CochainComplex.singleFunctor C 0).obj P
  have hS0 : S.IsStrictlyGE 0 := inferInstanceAs
    (CochainComplex.IsStrictlyGE ((CochainComplex.singleFunctor C 0).obj P) 0)
  have hSge : S.IsStrictlyGE (-1) := S.isStrictlyGE_of_ge (-1) 0 (by norm_num)
  have hSle : S.IsStrictlyLE 0 := inferInstanceAs
    (CochainComplex.IsStrictlyLE ((CochainComplex.singleFunctor C 0).obj P) 0)
  obtain ⟨F, hFge, hFle, s, hs, φ, hφ⟩ :=
    DerivedCategory.right_fac_of_isStrictlyLE_of_isStrictlyGE (X := S) (Y := B) (-1) 0
      (δ ≫ cmp.hom)
  have hq : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := s)).mp hs
  obtain ⟨T, ψ, hψ, f, g, zero, hses, h0, hTge, hTle, -, hf⟩ :=
    exists_twoTerm_of_cone hBge hBle hFge hFle s φ
  have hψ' : IsIso (DerivedCategory.Q.map ψ) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := ψ)).mpr hψ
  have hδ : DerivedCategory.Q.map s ≫ δ ≫ cmp.hom = DerivedCategory.Q.map φ := by
    refine (congrArg (fun z => DerivedCategory.Q.map s ≫ z) hφ).trans ?_
    exact IsIso.hom_inv_id_assoc _ _
  have hcomm : DerivedCategory.Q.map φ ≫ cmp.inv = DerivedCategory.Q.map s ≫ δ := by
    rw [← hδ, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let t := isoTriangleOfIso₁₂ _ _ (DerivedCategory.mappingCone_triangle_distinguished φ) triangle
    (asIso (DerivedCategory.Q.map s)) cmp.symm hcomm
  have ht : j ≫ t.inv.hom₃ = cmp.hom ≫ DerivedCategory.Q.map (CochainComplex.mappingCone.inr φ) := by
    have h2 : t.inv.hom₂ = cmp.hom := by
      have h := congrArg (fun z => z.hom₂) t.inv_hom_id
      have h' : t.hom.hom₂ = cmp.inv := isoTriangleOfIso₁₂_hom_hom₂ _ _ _ _ _ _ _
      have h'' : t.inv.hom₂ ≫ cmp.inv = 𝟙 _ := by rw [← h']; exact h
      exact (cancel_mono cmp.inv).mp (h''.trans cmp.hom_inv_id.symm)
    exact t.inv.comm₂.trans (congrArg (fun z => z ≫ _) h2)
  refine ⟨T, (asIso (DerivedCategory.Q.map ψ)).symm ≪≫ Triangle.π₃.mapIso t, f, g, zero, hTge, hTle,
    ?_, h0, hses⟩
  have h3 : DerivedCategory.Q.map f =
      DerivedCategory.Q.map (CochainComplex.mappingCone.inr φ) ≫ DerivedCategory.Q.map ψ := by
    rw [← Functor.map_comp]
    exact congrArg _ hf
  rw [h3, ← Category.assoc, ← ht, Category.assoc]
  rfl

end HodgeAtoms
