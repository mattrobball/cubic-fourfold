module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import StacksFrontier.LinearAlgebra.ExteriorPower.SemilinearDerivedLongExact

public section
open CategoryTheory Limits

namespace HodgeAtoms

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (P A : C ⥤ D) [P.Additive] [A.Additive] [P.PreservesHomology] [A.PreservesHomology]
  (J : CochainComplex C ℤ)
  (m : (P.mapHomologicalComplex (ComplexShape.up ℤ)).obj J ⟶
    (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)
  (n : ℤ) {H : C} (e : H ≅ J.homology n) (l : P.obj H ⟶ A.obj H)

/-- Where every element of a complex is a cycle, the projection to homology intertwines a map
between two exact images with the map it induces on homology. -/
theorem homologyProjection_square [IsIso (J.iCycles n)]
    (h : l ≫ A.map e.hom ≫ ((J.sc n).mapHomologyIso A).inv =
      P.map e.hom ≫ ((J.sc n).mapHomologyIso P).inv ≫ HomologicalComplex.homologyMap m n) :
    P.map (inv (J.iCycles n) ≫ J.homologyπ n ≫ e.inv) ≫ l =
      m.f n ≫ A.map (inv (J.iCycles n) ≫ J.homologyπ n ≫ e.inv) := by
  have hP : P.map (J.homologyπ n) ≫ ((J.sc n).mapHomologyIso P).inv =
      ((J.sc n).mapCyclesIso P).inv ≫
        ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homologyπ n :=
    (J.sc n).map_homologyπ_comp_mapHomologyIso_inv P
  have hA : A.map (J.homologyπ n) ≫ ((J.sc n).mapHomologyIso A).inv =
      ((J.sc n).mapCyclesIso A).inv ≫
        ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homologyπ n :=
    (J.sc n).map_homologyπ_comp_mapHomologyIso_inv A
  have hc : ((J.sc n).mapCyclesIso P).inv ≫ HomologicalComplex.cyclesMap m n =
      P.map (J.iCycles n) ≫ m.f n ≫ A.map (inv (J.iCycles n)) ≫
        ((J.sc n).mapCyclesIso A).inv := by
    rw [← cancel_mono (((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).iCycles n)]
    simp only [Category.assoc]
    rw [HomologicalComplex.cyclesMap_i, Functor.mapCyclesIso_inv_comp_iCycles,
      Functor.mapCyclesIso_inv_comp_iCycles_assoc, ← A.map_comp, IsIso.inv_hom_id, A.map_id]
    exact congrArg (P.map (J.iCycles n) ≫ ·) (Category.comp_id (m.f n)).symm
  rw [← cancel_mono (A.map e.hom ≫ ((J.sc n).mapHomologyIso A).inv),
    ← cancel_epi (P.map (J.iCycles n))]
  calc
    _ = P.map (J.iCycles n ≫ inv (J.iCycles n) ≫ J.homologyπ n ≫ e.inv) ≫
          l ≫ A.map e.hom ≫ ((J.sc n).mapHomologyIso A).inv := by
        simp only [P.map_comp, Category.assoc]
    _ = P.map (J.homologyπ n) ≫ ((J.sc n).mapHomologyIso P).inv ≫
          HomologicalComplex.homologyMap m n := by
        have he : P.map e.inv ≫ P.map e.hom = 𝟙 _ := by
          rw [← P.map_comp, Iso.inv_hom_id, P.map_id]
        rw [h, IsIso.hom_inv_id_assoc, P.map_comp, Category.assoc, reassoc_of% he]
    _ = P.map (J.iCycles n) ≫ m.f n ≫ A.map (inv (J.iCycles n)) ≫
          A.map (J.homologyπ n) ≫ ((J.sc n).mapHomologyIso A).inv := by
        rw [reassoc_of% hP, HomologicalComplex.homologyπ_naturality, reassoc_of% hc, hA]
    _ = _ := by
        have he : A.map e.inv ≫ A.map e.hom = 𝟙 _ := by
          rw [← A.map_comp, Iso.inv_hom_id, A.map_id]
        simp only [A.map_comp, Category.assoc]
        rw [reassoc_of% he]

/-- Where a complex has no boundaries, the inclusion of homology intertwines a map between two
exact images with the map it induces on homology. -/
theorem homologyInclusion_square [IsIso (J.pOpcycles n)]
    (h : l ≫ A.map e.hom ≫ ((J.sc n).mapHomologyIso A).inv =
      P.map e.hom ≫ ((J.sc n).mapHomologyIso P).inv ≫ HomologicalComplex.homologyMap m n) :
    P.map (e.hom ≫ J.homologyι n ≫ inv (J.pOpcycles n)) ≫ m.f n =
      l ≫ A.map (e.hom ≫ J.homologyι n ≫ inv (J.pOpcycles n)) := by
  have hP : ((J.sc n).mapHomologyIso P).inv ≫
        ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homologyι n =
      P.map (J.homologyι n) ≫ ((J.sc n).mapOpcyclesIso P).inv :=
    Stacks.CategoryTheory.ShortComplex.mapHomologyIso_inv_comp_homologyι (J.sc n) P
  have hA : ((J.sc n).mapHomologyIso A).inv ≫
        ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homologyι n =
      A.map (J.homologyι n) ≫ ((J.sc n).mapOpcyclesIso A).inv :=
    Stacks.CategoryTheory.ShortComplex.mapHomologyIso_inv_comp_homologyι (J.sc n) A
  have oP : P.map (J.pOpcycles n) ≫ ((J.sc n).mapOpcyclesIso P).inv =
      ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).pOpcycles n :=
    Stacks.CategoryTheory.ShortComplex.map_pOpcycles_comp_mapOpcyclesIso_inv (J.sc n) P
  have oA : A.map (J.pOpcycles n) ≫ ((J.sc n).mapOpcyclesIso A).inv =
      ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).pOpcycles n :=
    Stacks.CategoryTheory.ShortComplex.map_pOpcycles_comp_mapOpcyclesIso_inv (J.sc n) A
  have hc : ((J.sc n).mapOpcyclesIso P).inv ≫ HomologicalComplex.opcyclesMap m n =
      P.map (inv (J.pOpcycles n)) ≫ m.f n ≫ A.map (J.pOpcycles n) ≫
        ((J.sc n).mapOpcyclesIso A).inv := by
    rw [← cancel_epi (P.map (J.pOpcycles n)), reassoc_of% oP, HomologicalComplex.p_opcyclesMap,
      ← P.map_comp_assoc, IsIso.hom_inv_id, P.map_id, Category.id_comp, oA]
  rw [← cancel_mono (A.map (J.pOpcycles n) ≫ ((J.sc n).mapOpcyclesIso A).inv)]
  calc
    _ = P.map e.hom ≫ P.map (J.homologyι n) ≫ P.map (inv (J.pOpcycles n)) ≫ m.f n ≫
          A.map (J.pOpcycles n) ≫ ((J.sc n).mapOpcyclesIso A).inv := by
        simp only [P.map_comp, Category.assoc]
    _ = (P.map e.hom ≫ ((J.sc n).mapHomologyIso P).inv ≫ HomologicalComplex.homologyMap m n) ≫
          ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homologyι n := by
        rw [← hc, Category.assoc, Category.assoc, HomologicalComplex.homologyι_naturality,
          reassoc_of% hP]
    _ = l ≫ A.map e.hom ≫ A.map (J.homologyι n) ≫ ((J.sc n).mapOpcyclesIso A).inv := by
        rw [← h, Category.assoc, Category.assoc, hA]
    _ = _ := by
        have hi : A.map (inv (J.pOpcycles n)) ≫ A.map (J.pOpcycles n) = 𝟙 _ := by
          rw [← A.map_comp, IsIso.inv_hom_id, A.map_id]
        simp only [A.map_comp, Category.assoc]
        rw [reassoc_of% hi]

end HodgeAtoms
