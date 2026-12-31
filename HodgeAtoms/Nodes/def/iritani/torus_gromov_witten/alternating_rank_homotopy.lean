module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.Algebra.Homology.EulerCharacteristic.Fiber
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import StacksFrontier.Homology.Perfect.FiniteComplexEulerCharacteristic

public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeAtoms

/-- Homotopy equivalent bounded complexes of finite free modules over a nontrivial
commutative ring have equal alternating sums of term ranks. -/
theorem homotopyEquiv_altFinrank_eq {R : Type 1} [CommRing R] [Nontrivial R]
    {K L : CochainComplex (ModuleCat.{1} R) ℤ}
    (hKfree : ∀ i, Module.Free R (K.X i) ∧ Module.Finite R (K.X i))
    (hLfree : ∀ i, Module.Free R (L.X i) ∧ Module.Finite R (L.X i))
    {s t : Finset ℤ}
    (hs : ∀ i, i ∉ s → IsZero (K.X i)) (ht : ∀ i, i ∉ t → IsZero (L.X i))
    (e : HomotopyEquiv K L) :
    ∑ i ∈ s, (i.negOnePow : ℤ) * Module.finrank R (K.X i) =
    ∑ i ∈ t, (i.negOnePow : ℤ) * Module.finrank R (L.X i) := by
  classical
  obtain ⟨p⟩ := (PrimeSpectrum.nonempty_iff_nontrivial (R := R)).2 inferInstance
  let k := p.asIdeal.ResidueField
  let F : ModuleCat.{1} R ⥤ ModuleCat.{1} k :=
    ModuleCat.extendScalars (algebraMap R k)
  let K' : CochainComplex (ModuleCat.{1} k) ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let L' : CochainComplex (ModuleCat.{1} k) ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L
  have hK'fin : ∀ i, Module.Finite k (K'.X i) := by
    intro i
    haveI : Module.Finite R (K.X i) := (hKfree i).2
    change Module.Finite k (F.obj (K.X i))
    exact inferInstance
  have hL'fin : ∀ i, Module.Finite k (L'.X i) := by
    intro i
    haveI : Module.Finite R (L.X i) := (hLfree i).2
    change Module.Finite k (F.obj (L.X i))
    exact inferInstance
  have hK'zero : ∀ i, i ∉ s → IsZero (K'.X i) := by
    intro i hi
    exact F.map_isZero (hs i hi)
  have hL'zero : ∀ i, i ∉ t → IsZero (L'.X i) := by
    intro i hi
    exact F.map_isZero (ht i hi)
  have hfsK : {i : ℤ | ¬ IsZero (K'.X i)}.Finite :=
    (Finset.finite_toSet s).subset fun i hi => by
      by_contra h
      exact hi (hK'zero i h)
  have hfsL : {i : ℤ | ¬ IsZero (L'.X i)}.Finite :=
    (Finset.finite_toSet t).subset fun i hi => by
      by_contra h
      exact hi (hL'zero i h)
  have hK'term : HomologicalComplex.eulerChar K' =
      ∑ i ∈ s, (i.negOnePow : ℤ) * Module.finrank k (K'.X i) := by
    rw [HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset K' s
      (HomologicalComplex.finrankSupport_X_subset_of_isZero K' s hK'zero)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ComplexShape.χ, ComplexShape.eulerCharSignsUpInt_χ]
  have hL'term : HomologicalComplex.eulerChar L' =
      ∑ i ∈ t, (i.negOnePow : ℤ) * Module.finrank k (L'.X i) := by
    rw [HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset L' t
      (HomologicalComplex.finrankSupport_X_subset_of_isZero L' t hL'zero)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ComplexShape.χ, ComplexShape.eulerCharSignsUpInt_χ]
  have hK'finrank (i : ℤ) : Module.finrank k (K'.X i) = Module.finrank R (K.X i) := by
    haveI : Module.Free R (K.X i) := (hKfree i).1
    change Module.finrank k ((ModuleCat.extendScalars (algebraMap R k)).obj (K.X i)) =
      Module.finrank R (K.X i)
    rw [(ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := k) (K.X i)).toLinearEquiv.finrank_eq]
    exact Module.finrank_baseChange (R := k) (S := R) (M' := (K.X i : Type 1))
  have hL'finrank (i : ℤ) : Module.finrank k (L'.X i) = Module.finrank R (L.X i) := by
    haveI : Module.Free R (L.X i) := (hLfree i).1
    change Module.finrank k ((ModuleCat.extendScalars (algebraMap R k)).obj (L.X i)) =
      Module.finrank R (L.X i)
    rw [(ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := k) (L.X i)).toLinearEquiv.finrank_eq]
    exact Module.finrank_baseChange (R := k) (S := R) (M' := (L.X i : Type 1))
  have e' : HomotopyEquiv K' L' := F.mapHomotopyEquiv e
  have hhom : HomologicalComplex.homologyEulerChar K' =
      HomologicalComplex.homologyEulerChar L' := by
    simp only [HomologicalComplex.homologyEulerChar, GradedObject.eulerChar]
    apply finsum_congr
    intro i
    rw [(e'.toHomologyIso i).toLinearEquiv.finrank_eq]
  have hEuler : HomologicalComplex.eulerChar K' = HomologicalComplex.eulerChar L' := by
    calc
      HomologicalComplex.eulerChar K'
          = HomologicalComplex.homologyEulerChar K' := by
            symm
            exact Stacks.StacksDraft.Perfect.homologyEulerChar_eq_eulerChar K' hK'fin hfsK
      _ = HomologicalComplex.homologyEulerChar L' := hhom
      _ = HomologicalComplex.eulerChar L' :=
            Stacks.StacksDraft.Perfect.homologyEulerChar_eq_eulerChar L' hL'fin hfsL
  calc
    ∑ i ∈ s, (i.negOnePow : ℤ) * Module.finrank R (K.X i)
        = ∑ i ∈ s, (i.negOnePow : ℤ) * Module.finrank k (K'.X i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hK'finrank i]
    _ = HomologicalComplex.eulerChar K' := hK'term.symm
    _ = HomologicalComplex.eulerChar L' := hEuler
    _ = ∑ i ∈ t, (i.negOnePow : ℤ) * Module.finrank k (L'.X i) := hL'term
    _ = ∑ i ∈ t, (i.negOnePow : ℤ) * Module.finrank R (L.X i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hL'finrank i]

end HodgeAtoms
