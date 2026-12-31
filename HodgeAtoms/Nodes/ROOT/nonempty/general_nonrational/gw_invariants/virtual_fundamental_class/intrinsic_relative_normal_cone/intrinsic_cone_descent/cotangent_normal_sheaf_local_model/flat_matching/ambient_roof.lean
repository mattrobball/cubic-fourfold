module
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.Single

public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack
universe w

/-- For the cone of the pair of maps with opposite signs, the degree zero
inclusion into the double gives the ambient square of the comparison roof. -/
theorem conormalRoof_ambient {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory.{w} E]
    {M G : E} (d : M ⟶ G) {X Y L : CochainComplex E ℤ}
    (u : X ⟶ Y) (p : X ⟶ (CochainComplex.singleFunctor E 0).obj G)
    (c : DerivedCategory.Q.obj Y ⟶ DerivedCategory.Q.obj
      (double d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl))) :
    let G₀ := (CochainComplex.singleFunctor E 0).obj G
    let K := double d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)
    let φ : X ⟶ G₀ ⊞ Y := biprod.lift p (-u)
    let r := CochainComplex.mappingCone.inr φ
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    ∀ (π : CochainComplex.mappingCone φ ⟶ L) (j : K ⟶ L) (ι : G₀ ⟶ K),
      IsIso (DerivedCategory.Q.map j) →
      ι.f 0 = (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom ≫
        (doubleXIso₁ d h (by decide)).inv →
      (doubleXIso₁ d h (by decide)).inv ≫ j.f 0 =
        (singleObjXSelf (ComplexShape.up ℤ) 0 G).inv ≫
          (biprod.inl : G₀ ⟶ G₀ ⊞ Y).f 0 ≫ r.f 0 ≫ π.f 0 →
      c ≫ DerivedCategory.Q.map j =
        DerivedCategory.Q.map (biprod.inr ≫ r) ≫ DerivedCategory.Q.map π →
      DerivedCategory.Q.map u ≫ c = DerivedCategory.Q.map p ≫ DerivedCategory.Q.map ι := by
  intro G₀ K φ r h π j ι hj hι hg hc
  have hjg : ι ≫ j = biprod.inl ≫ r ≫ π := by
    apply from_single_hom_ext
    simp only [comp_f, hι, Category.assoc, hg, Iso.hom_inv_id_assoc]
  have hz : DerivedCategory.Q.map φ ≫ DerivedCategory.Q.map r = 0 :=
    Pretriangulated.comp_distTriang_mor_zero₁₂ _ (DerivedCategory.mappingCone_triangle_distinguished φ)
  have eq : φ = p ≫ biprod.inl - u ≫ biprod.inr := by
    rw [sub_eq_add_neg, ← Preadditive.neg_comp]; exact biprod.lift_eq
  have hm : DerivedCategory.Q.map (p ≫ biprod.inl - u ≫ biprod.inr) ≫ DerivedCategory.Q.map r = 0 := by
    rw [← eq]; exact hz
  rw [Functor.map_sub, Preadditive.sub_comp, sub_eq_zero] at hm
  rw [cancel_mono (DerivedCategory.Q.map j) |>.symm, Category.assoc, hc,
    Category.assoc, ← DerivedCategory.Q.map_comp ι j, hjg]
  simp only [Functor.map_comp, Category.assoc] at hm ⊢
  simpa only [Category.assoc] using congrArg (fun a => a ≫ DerivedCategory.Q.map π) hm.symm

end HodgeAtoms.Stack
