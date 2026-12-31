module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Tactic.CategoryTheory.Reassoc

/-!
# Maps on homology induced by maps on the terms of a complex, through the cycles
-/

public section

open CategoryTheory Limits

namespace HodgeAtoms

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

/-- For a functor preserving homology, the comparison of homology is compatible with the projection
from the cycles. -/
theorem homologyπ_comp_mapHomologyIso_hom (S : ShortComplex A) (F : A ⥤ B)
    [F.PreservesZeroMorphisms] [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let h := S.leftHomologyData
  rw [h.mapHomologyIso_eq F, h.mapCyclesIso_eq F]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [(h.map F).homologyπ_comp_homologyIso_hom_assoc]
  exact congrArg ((h.map F).cyclesIso.hom ≫ ·) ((F.map_comp _ _).symm.trans
    ((congrArg F.map h.π_comp_homologyIso_inv).trans (F.map_comp _ _)))

/-- The map `χ` on homology is induced by the map `φ` on the terms: both restrict to the same map on
cycles. -/
def IsInducedOnHomology (F F' : A ⥤ B) (C C' : CochainComplex A ℤ) (n : ℤ)
    (φ : F.obj (C.X n) ⟶ F'.obj (C'.X n)) (χ : F.obj (C.homology n) ⟶ F'.obj (C'.homology n)) :
    Prop :=
  ∃ ζ : F.obj (C.cycles n) ⟶ F'.obj (C'.cycles n),
    ζ ≫ F'.map (C'.iCycles n) = F.map (C.iCycles n) ≫ φ ∧
      F.map (C.homologyπ n) ≫ χ = ζ ≫ F'.map (C'.homologyπ n)

theorem isInducedOnHomology_iff {F F' : A ⥤ B} {C C' : CochainComplex A ℤ} {n : ℤ}
    {φ : F.obj (C.X n) ⟶ F'.obj (C'.X n)} {χ : F.obj (C.homology n) ⟶ F'.obj (C'.homology n)} :
    IsInducedOnHomology F F' C C' n φ χ ↔ ∃ ζ : F.obj (C.cycles n) ⟶ F'.obj (C'.cycles n),
      ζ ≫ F'.map (C'.iCycles n) = F.map (C.iCycles n) ≫ φ ∧
        F.map (C.homologyπ n) ≫ χ = ζ ≫ F'.map (C'.homologyπ n) := by
  rw [IsInducedOnHomology]

/-- The map induced on homology is unique. -/
theorem IsInducedOnHomology.unique {F F' : A ⥤ B} [F.PreservesEpimorphisms]
    [F'.PreservesMonomorphisms] {C C' : CochainComplex A ℤ} {n : ℤ}
    {φ : F.obj (C.X n) ⟶ F'.obj (C'.X n)} {χ χ' : F.obj (C.homology n) ⟶ F'.obj (C'.homology n)}
    (h : IsInducedOnHomology F F' C C' n φ χ) (h' : IsInducedOnHomology F F' C C' n φ χ') :
    χ = χ' := by
  obtain ⟨ζ, h₁, h₂⟩ := isInducedOnHomology_iff.mp h
  obtain ⟨ζ', h₁', h₂'⟩ := isInducedOnHomology_iff.mp h'
  have : ζ = ζ' := by rw [← cancel_mono (F'.map (C'.iCycles n)), h₁, h₁']
  subst this
  rw [← cancel_epi (F.map (C.homologyπ n)), h₂, h₂']

/-- Induced maps compose. -/
theorem IsInducedOnHomology.comp {F F' F'' : A ⥤ B} {C C' C'' : CochainComplex A ℤ} {n : ℤ}
    {φ : F.obj (C.X n) ⟶ F'.obj (C'.X n)} {χ : F.obj (C.homology n) ⟶ F'.obj (C'.homology n)}
    {φ' : F'.obj (C'.X n) ⟶ F''.obj (C''.X n)}
    {χ' : F'.obj (C'.homology n) ⟶ F''.obj (C''.homology n)}
    (h : IsInducedOnHomology F F' C C' n φ χ) (h' : IsInducedOnHomology F' F'' C' C'' n φ' χ') :
    IsInducedOnHomology F F'' C C'' n (φ ≫ φ') (χ ≫ χ') := by
  obtain ⟨ζ, h₁, h₂⟩ := isInducedOnHomology_iff.mp h
  obtain ⟨ζ', h₁', h₂'⟩ := isInducedOnHomology_iff.mp h'
  refine isInducedOnHomology_iff.mpr ⟨ζ ≫ ζ', ?_, ?_⟩
  · rw [Category.assoc, h₁', reassoc_of% h₁]
  · rw [reassoc_of% h₂, h₂', Category.assoc]

/-- A map of the complexes obtained by applying two functors which preserve homology induces the
expected map on homology. -/
theorem isInducedOnHomology_of_hom (F F' : A ⥤ B) [F.Additive] [F'.Additive] [F.PreservesHomology]
    [F'.PreservesHomology] (C C' : CochainComplex A ℤ)
    (φ : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C ⟶
      (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj C') (n : ℤ) :
    IsInducedOnHomology F F' C C' n (φ.f n)
      (((C.sc n).mapHomologyIso F).inv ≫ HomologicalComplex.homologyMap φ n ≫
        ((C'.sc n).mapHomologyIso F').hom) := by
  refine isInducedOnHomology_iff.mpr ⟨((C.sc n).mapCyclesIso F).inv ≫
    HomologicalComplex.cyclesMap φ n ≫ ((C'.sc n).mapCyclesIso F').hom, ?_, ?_⟩
  · have h₁ := (C'.sc n).mapCyclesIso_hom_iCycles F'
    have h₂ := (C.sc n).mapCyclesIso_hom_iCycles F
    have h₃ := HomologicalComplex.cyclesMap_i φ n
    rw [← cancel_epi ((C.sc n).mapCyclesIso F).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    refine (congrArg (HomologicalComplex.cyclesMap φ n ≫ ·) h₁).trans (h₃.trans ?_)
    exact (congrArg (· ≫ φ.f n) h₂.symm).trans (Category.assoc _ _ _)
  · have h₁ := homologyπ_comp_mapHomologyIso_hom (C'.sc n) F'
    have h₂ := homologyπ_comp_mapHomologyIso_hom (C.sc n) F
    have h₃ := HomologicalComplex.homologyπ_naturality φ n
    have h₂' : F.map (C.homologyπ n) ≫ ((C.sc n).mapHomologyIso F).inv =
        ((C.sc n).mapCyclesIso F).inv ≫ ((C.sc n).map F).homologyπ := by
      rw [Iso.comp_inv_eq, Category.assoc, h₂, Iso.inv_hom_id_assoc]
      rfl
    rw [reassoc_of% h₂']
    simp only [Category.assoc]
    refine congrArg (((C.sc n).mapCyclesIso F).inv ≫ ·) ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ ((C'.sc n).mapHomologyIso F').hom) h₃).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (HomologicalComplex.cyclesMap φ n ≫ ·) h₁)

end HodgeAtoms
