module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- A roof in the derived category can be chosen so that its image under an exact functor
is again a roof in the derived category after transporting the objects through arbitrary
representative isomorphisms. -/
theorem derivedPicardRoof_naturality
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (W : A ⥤ B) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    {X Y : DerivedCategory A} (f : X ⟶ Y)
    {K L : CochainComplex A ℤ}
    (e : DerivedCategory.Q.obj K ≅ X) (d : DerivedCategory.Q.obj L ≅ Y) :
    let Wc := W.mapHomologicalComplex (ComplexShape.up ℤ)
    let D := W.mapDerivedCategory
    let jK := W.mapDerivedCategoryFactors.inv.app K ≫ D.map e.hom
    let jL := W.mapDerivedCategoryFactors.inv.app L ≫ D.map d.hom
    ∃ (P : CochainComplex A ℤ) (s : P ⟶ K) (r : P ⟶ L),
      IsIso (DerivedCategory.Q.map s) ∧
      DerivedCategory.Q.map s ≫ e.hom ≫ f = DerivedCategory.Q.map r ≫ d.hom ∧
      IsIso (DerivedCategory.Q.map (Wc.map s)) ∧
      DerivedCategory.Q.map (Wc.map s) ≫ jK ≫ D.map f =
        DerivedCategory.Q.map (Wc.map r) ≫ jL := by
  intro Wc D jK jL
  obtain ⟨P, s, hs, r, hsr⟩ :=
    DerivedCategory.right_fac (e.hom ≫ f ≫ d.inv)
  haveI : IsIso (DerivedCategory.Q.map s) := hs
  have hfirst : DerivedCategory.Q.map s ≫ e.hom ≫ f =
      DerivedCategory.Q.map r ≫ d.hom := by
    have h2 : e.hom ≫ f =
        inv (DerivedCategory.Q.map s) ≫ DerivedCategory.Q.map r ≫ d.hom := by
      calc e.hom ≫ f
          = (e.hom ≫ f ≫ d.inv) ≫ d.hom := by
            simp only [Category.assoc, d.inv_hom_id, Category.comp_id]
        _ = (inv (DerivedCategory.Q.map s) ≫ DerivedCategory.Q.map r) ≫ d.hom := by
            rw [hsr]
        _ = inv (DerivedCategory.Q.map s) ≫ DerivedCategory.Q.map r ≫ d.hom := by
            rw [Category.assoc]
    calc DerivedCategory.Q.map s ≫ e.hom ≫ f
        = DerivedCategory.Q.map s ≫
            (inv (DerivedCategory.Q.map s) ≫ DerivedCategory.Q.map r ≫ d.hom) := by
          rw [h2]
      _ = DerivedCategory.Q.map r ≫ d.hom := by
          rw [IsIso.hom_inv_id_assoc]
  refine ⟨P, s, r, hs, hfirst, ?_, ?_⟩
  · have hnatS : DerivedCategory.Q.map (Wc.map s) ≫
        W.mapDerivedCategoryFactors.inv.app K =
        W.mapDerivedCategoryFactors.inv.app P ≫
          D.map (DerivedCategory.Q.map s) := by
      have h := W.mapDerivedCategoryFactors.inv.naturality s
      simpa only [Functor.comp_map] using h
    have hnatHom : D.map (DerivedCategory.Q.map s) ≫
        W.mapDerivedCategoryFactors.hom.app K =
        W.mapDerivedCategoryFactors.hom.app P ≫
          DerivedCategory.Q.map (Wc.map s) := by
      have h := W.mapDerivedCategoryFactors.hom.naturality s
      simpa only [Functor.comp_map] using h
    have hfac : DerivedCategory.Q.map (Wc.map s) =
        W.mapDerivedCategoryFactors.inv.app P ≫
          D.map (DerivedCategory.Q.map s) ≫
          W.mapDerivedCategoryFactors.hom.app K := by
      calc DerivedCategory.Q.map (Wc.map s)
          = W.mapDerivedCategoryFactors.inv.app P ≫
              W.mapDerivedCategoryFactors.hom.app P ≫
                DerivedCategory.Q.map (Wc.map s) := by
            rw [Iso.inv_hom_id_app_assoc]
        _ = W.mapDerivedCategoryFactors.inv.app P ≫
              (D.map (DerivedCategory.Q.map s) ≫
                W.mapDerivedCategoryFactors.hom.app K) := by
            rw [← hnatHom]
    rw [hfac]
    infer_instance
  · have hDmap : D.map (DerivedCategory.Q.map s) ≫ D.map e.hom ≫ D.map f =
        D.map (DerivedCategory.Q.map r) ≫ D.map d.hom := by
      have hmap := congrArg
        (fun g : DerivedCategory.Q.obj P ⟶ Y => D.map g) hfirst
      simpa only [Functor.map_comp] using hmap
    have hnatS : DerivedCategory.Q.map (Wc.map s) ≫
        W.mapDerivedCategoryFactors.inv.app K =
        W.mapDerivedCategoryFactors.inv.app P ≫
          D.map (DerivedCategory.Q.map s) := by
      have h := W.mapDerivedCategoryFactors.inv.naturality s
      simpa only [Functor.comp_map] using h
    have hnatR : DerivedCategory.Q.map (Wc.map r) ≫
        W.mapDerivedCategoryFactors.inv.app L =
        W.mapDerivedCategoryFactors.inv.app P ≫
          D.map (DerivedCategory.Q.map r) := by
      have h := W.mapDerivedCategoryFactors.inv.naturality r
      simpa only [Functor.comp_map] using h
    calc DerivedCategory.Q.map (Wc.map s) ≫ jK ≫ D.map f
        = (DerivedCategory.Q.map (Wc.map s) ≫
            W.mapDerivedCategoryFactors.inv.app K) ≫
            D.map e.hom ≫ D.map f := by
          dsimp only [jK]
          simp only [Category.assoc]
      _ = (W.mapDerivedCategoryFactors.inv.app P ≫
            D.map (DerivedCategory.Q.map s)) ≫
            D.map e.hom ≫ D.map f := by
          rw [hnatS]
      _ = W.mapDerivedCategoryFactors.inv.app P ≫
            (D.map (DerivedCategory.Q.map s) ≫ D.map e.hom ≫ D.map f) := by
          simp only [Category.assoc]
      _ = W.mapDerivedCategoryFactors.inv.app P ≫
            (D.map (DerivedCategory.Q.map r) ≫ D.map d.hom) := by
          rw [hDmap]
      _ = (W.mapDerivedCategoryFactors.inv.app P ≫
            D.map (DerivedCategory.Q.map r)) ≫ D.map d.hom := by
          simp only [Category.assoc]
      _ = (DerivedCategory.Q.map (Wc.map r) ≫
            W.mapDerivedCategoryFactors.inv.app L) ≫ D.map d.hom := by
          rw [← hnatR]
      _ = DerivedCategory.Q.map (Wc.map r) ≫ jL := by
          dsimp only [jL]
          simp only [Category.assoc]

end HodgeAtoms.Stack
