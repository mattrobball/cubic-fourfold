module
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory MonoidalClosed
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Remove the identity pullbacks in a pair of inverse dual maps. -/
theorem bigJFixed_point_dual {D : Scheme.{0}} (C : FiniteLocallyFreeSheaf D)
    (A : (FiniteLocallyFreeSheaf.pullback (𝟙 D)).obj C ⟶ C) [IsIso A]
    (N : (FiniteLocallyFreeSheaf.pullback (𝟙 D)).obj C.dual ⟶ C.dual)
    (a : (Scheme.Modules.pullback (𝟙 D)).obj C.obj ⟶ C.obj)
    (n : (Scheme.Modules.pullback (𝟙 D)).obj C.dual.obj ⟶ C.dual.obj)
    (h : N = (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 D) C).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map (inv A).op)
    (ha : (Scheme.Modules.isFiniteLocallyFree D).ι.map A =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 D) C) ≫ a)
    (hn : (Scheme.Modules.isFiniteLocallyFree D).ι.map N =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 D) C.dual) ≫ n) :
    ∃ T : C.obj ⟶ C.obj,
      (T ≫ (Scheme.Modules.pullbackId D).inv.app C.obj ≫ a = 𝟙 _) ∧
      (pre T).app (𝟙_ D.Modules) = (Scheme.Modules.pullbackId D).inv.app C.dual.obj ≫ n := by
  set t : C ⟶ C := inv A ≫ (FiniteLocallyFreeSheaf.pullbackId D).hom.app C with ht_def
  have htA : t ≫ (FiniteLocallyFreeSheaf.pullbackId D).inv.app C ≫ A = 𝟙 C := by
    simp [ht_def, Category.assoc]
  have hdual : (FiniteLocallyFreeSheaf.pullbackId D).inv.app C.dual ≫ N =
      FiniteLocallyFreeSheaf.dualFunctor.map t.op := by
    have hid := FiniteLocallyFreeSheaf.pullbackDualIso_hom_id (X := D) C
    have hcomp : FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackId D).inv.app C).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackId D).hom.app C).op = 𝟙 _ := by
      rw [← Functor.map_comp, ← CategoryTheory.op_comp, Iso.hom_inv_id_app]
      simp
    have key : (FiniteLocallyFreeSheaf.pullbackId D).hom.app C.dual ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackId D).hom.app C).op =
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 D) C).hom := by
      calc (FiniteLocallyFreeSheaf.pullbackId D).hom.app C.dual ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              ((FiniteLocallyFreeSheaf.pullbackId D).hom.app C).op
          = ((FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 D) C).hom ≫
              FiniteLocallyFreeSheaf.dualFunctor.map
                ((FiniteLocallyFreeSheaf.pullbackId D).inv.app C).op) ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              ((FiniteLocallyFreeSheaf.pullbackId D).hom.app C).op := by
            rw [← hid]
        _ = (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 D) C).hom ≫
              (FiniteLocallyFreeSheaf.dualFunctor.map
                  ((FiniteLocallyFreeSheaf.pullbackId D).inv.app C).op ≫
                FiniteLocallyFreeSheaf.dualFunctor.map
                  ((FiniteLocallyFreeSheaf.pullbackId D).hom.app C).op) :=
            Category.assoc _ _ _
        _ = (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 D) C).hom := by
            rw [hcomp]
            exact Category.comp_id _
    refine (cancel_epi ((FiniteLocallyFreeSheaf.pullbackId D).hom.app C.dual)).mp ?_
    calc (FiniteLocallyFreeSheaf.pullbackId D).hom.app C.dual ≫
          ((FiniteLocallyFreeSheaf.pullbackId D).inv.app C.dual ≫ N)
        = N := by
          rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
      _ = (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 D) C).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map (inv A).op := h
      _ = (FiniteLocallyFreeSheaf.pullbackId D).hom.app C.dual ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              ((FiniteLocallyFreeSheaf.pullbackId D).hom.app C).op ≫
            FiniteLocallyFreeSheaf.dualFunctor.map (inv A).op := by
          rw [← key]
          simp only [Category.assoc]
      _ = (FiniteLocallyFreeSheaf.pullbackId D).hom.app C.dual ≫
            FiniteLocallyFreeSheaf.dualFunctor.map t.op := by
          rw [ht_def, CategoryTheory.op_comp, Functor.map_comp]
  refine ⟨t.hom, ?_, ?_⟩
  · have h1 := congrArg (Scheme.Modules.isFiniteLocallyFree D).ι.map htA
    simp only [Functor.map_comp, ha, ObjectProperty.ι_obj] at h1
    simpa [Category.assoc] using h1
  · have h2 := congrArg (Scheme.Modules.isFiniteLocallyFree D).ι.map hdual
    simp only [Functor.map_comp, hn] at h2
    simpa [Category.assoc] using h2.symm

end HodgeAtoms
