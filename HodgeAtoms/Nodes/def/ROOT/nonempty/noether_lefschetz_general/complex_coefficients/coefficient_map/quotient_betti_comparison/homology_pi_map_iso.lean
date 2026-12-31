module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

@[expose] public section

open CategoryTheory CategoryTheory.Limits
namespace CategoryTheory.ShortComplex
variable {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- For a short complex `S` and a functor `F` preserving zero morphisms and the left homology
of `S`, the canonical comparison isomorphism of homology commutes with the quotient map from
cycles to homology: `(S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
(S.mapCyclesIso F).hom ≫ F.map S.homologyπ`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso"]
lemma homologyπ_mapHomologyIso_hom [S.HasHomology] [(S.map F).HasHomology]
    [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  set hl := S.homologyData.left
  have e1 := S.homologyData.left.mapHomologyIso_eq F
  have e2 := S.homologyData.left.mapCyclesIso_eq F
  rw [e1, e2]
  change (S.map F).homologyπ ≫ ((hl.map F).homologyIso.hom ≫ F.map hl.homologyIso.inv) =
    ((hl.map F).cyclesIso.hom ≫ F.map hl.cyclesIso.inv) ≫ F.map S.homologyπ
  have h1 : (S.map F).homologyπ ≫ (hl.map F).homologyIso.hom =
      (hl.map F).cyclesIso.hom ≫ (hl.map F).π :=
    LeftHomologyData.homologyπ_comp_homologyIso_hom _ _
  have h3 : F.map hl.π ≫ F.map hl.homologyIso.inv = F.map hl.cyclesIso.inv ≫ F.map S.homologyπ := by
    rw [← F.map_comp, ← F.map_comp, LeftHomologyData.π_comp_homologyIso_inv]
  erw [reassoc_of% h1]
  exact (congrArg ((hl.map F).cyclesIso.hom ≫ ·) h3).trans (Category.assoc _ _ _).symm
end CategoryTheory.ShortComplex
