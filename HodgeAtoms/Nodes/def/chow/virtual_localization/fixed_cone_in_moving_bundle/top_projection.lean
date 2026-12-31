module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology

public section

open CategoryTheory

namespace HodgeAtoms

/-- For a presentation ending at the middle term, the projection onto
cohomology intertwines the middle map with the induced action. -/
theorem topProjection_equivariant {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (S : ShortComplex C)
    (F G : C ⥤ D) [F.Additive] [G.Additive]
    [F.PreservesHomology] [G.PreservesHomology]
    (u : S.X₂ ⟶ S.cycles) (hu : u ≫ S.iCycles = 𝟙 _)
    (f : S.map F ⟶ S.map G) {M : C} (e : M ≅ S.homology)
    (l : F.obj M ⟶ G.obj M)
    (hl : l ≫ G.map e.hom ≫ (S.mapHomologyIso G).inv =
      F.map e.hom ≫ (S.mapHomologyIso F).inv ≫ ShortComplex.homologyMap f) :
    let q := u ≫ S.homologyπ ≫ e.inv
    F.map q ≫ l = f.τ₂ ≫ G.map q := by
  intro q
  have hproj (T : C ⥤ D) [T.Additive] [T.PreservesHomology] :
      (T.map u ≫ (S.mapCyclesIso T).inv) ≫ (S.map T).iCycles = 𝟙 _ := by
    rw [Category.assoc, ShortComplex.mapCyclesIso_inv_comp_iCycles,
      ← Functor.map_comp, hu, CategoryTheory.Functor.map_id]
  have hsq : (F.map u ≫ (S.mapCyclesIso F).inv) ≫ ShortComplex.cyclesMap f =
      f.τ₂ ≫ (G.map u ≫ (S.mapCyclesIso G).inv) := by
    rw [← cancel_mono (S.map G).iCycles, Category.assoc, ShortComplex.cyclesMap_i,
      ← Category.assoc, hproj, Category.id_comp, Category.assoc, hproj]
    exact (Category.comp_id f.τ₂).symm
  have hq (T : C ⥤ D) [T.Additive] [T.PreservesHomology] :
      T.map q ≫ T.map e.hom ≫ (S.mapHomologyIso T).inv =
        (T.map u ≫ (S.mapCyclesIso T).inv) ≫ (S.map T).homologyπ := by
    rw [← Category.assoc, ← Functor.map_comp]
    unfold q
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Functor.map_comp, Category.assoc, ShortComplex.map_homologyπ_comp_mapHomologyIso_inv,
      Category.assoc]
  rw [← cancel_mono (G.map e.hom ≫ (S.mapHomologyIso G).inv), Category.assoc, hl,
    Category.assoc f.τ₂, hq G, ← Category.assoc (F.map e.hom), ← Category.assoc,
    hq F, Category.assoc, ShortComplex.homologyπ_naturality,
    ← Category.assoc, hsq, Category.assoc]

end HodgeAtoms
