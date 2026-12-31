module

public import HodgeAtoms.Nodes.Concepts.relative_obstruction_two_term_presentation
import all HodgeAtoms.Nodes.Concepts.relative_obstruction_two_term_presentation

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The degree `-1` term of the two-term presentation is the degree `-1` term of the
resolution. -/
theorem twoTermPresentation_neg
    {X B : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X B}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B}
    (E : RelativePerfectObstructionTheory f hX hB) :
    E.twoTermPresentation.neg = E.resolution.X (-1) := (rfl)

/-- The degree `0` term of the two-term presentation is the degree `0` term of the
resolution. -/
theorem twoTermPresentation_zero
    {X B : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X B}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B}
    (E : RelativePerfectObstructionTheory f hX hB) :
    E.twoTermPresentation.zero = E.resolution.X 0 := (rfl)

/-- The differential of the two-term presentation, read on the resolution terms via the
identifications of the two terms with the resolution. -/
theorem twoTermPresentation_differential
    {X B : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X B}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B}
    (E : RelativePerfectObstructionTheory f hX hB) :
    E.twoTermPresentation.differential =
      eqToHom (twoTermPresentation_neg E) ≫ E.resolution.d (-1) 0 ≫
        eqToHom (twoTermPresentation_zero E).symm := by
  unfold RelativePerfectObstructionTheory.twoTermPresentation
  simp only [twoTermPresentation_neg, twoTermPresentation_zero, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- The differential of the two-term presentation is heterogeneously the differential of the
resolution from degree `-1` to degree `0`. -/
theorem twoTermPresentation_differential_heq
    {X B : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X B}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B}
    (E : RelativePerfectObstructionTheory f hX hB) :
    HEq E.twoTermPresentation.differential (E.resolution.d (-1) 0) :=
  heq_of_eq (twoTermPresentation_differential E)

/-- The presentation isomorphism is induced by the canonical comparison of the two-term
double complex with the resolution, equal to the identity on the end terms. -/
theorem twoTermPresentation_iso
    {X B : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X B}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B}
    (E : RelativePerfectObstructionTheory f hX hB) :
    ∃ θ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
        E.twoTermPresentation.differential (by decide) ≅ E.resolution,
      E.twoTermPresentation.iso = DerivedCategory.Q.mapIso θ ∧
      θ.hom.f (-1) =
        (HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          E.twoTermPresentation.differential (by decide) ≪≫
          eqToIso (twoTermPresentation_neg E)).hom ∧
      θ.hom.f 0 =
        (HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          E.twoTermPresentation.differential (by decide) (by decide) ≪≫
          eqToIso (twoTermPresentation_zero E)).hom := by
  classical
  let K := E.resolution
  letI : K.IsStrictlyGE (-1) := E.boundedBelow
  letI : K.IsStrictlyLE 0 := E.boundedAbove
  let d := E.twoTermPresentation.differential
  let step : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  let distinct : (-1 : ℤ) ≠ 0 := by decide
  let D := HomologicalComplex.double d step
  let atDegree (i : ℤ) : D.X i ≅ K.X i := by
    by_cases hi : i = -1
    · subst hi
      exact HomologicalComplex.doubleXIso₀ d step ≪≫ eqToIso (twoTermPresentation_neg E)
    by_cases hz : i = 0
    · subst hz
      exact HomologicalComplex.doubleXIso₁ d step distinct ≪≫ eqToIso (twoTermPresentation_zero E)
    refine (HomologicalComplex.isZero_double_X d step i hi hz).iso ?_
    by_cases h : i < -1
    · exact K.isZero_of_isStrictlyGE (-1) i h
    · exact K.isZero_of_isStrictlyLE 0 i (by omega)
  have hterm_m1 : atDegree (-1) =
      HomologicalComplex.doubleXIso₀ d step ≪≫ eqToIso (twoTermPresentation_neg E) :=
    dif_pos rfl
  have hterm_0 : atDegree 0 =
      HomologicalComplex.doubleXIso₁ d step distinct ≪≫ eqToIso (twoTermPresentation_zero E) :=
    (dif_neg (by decide)).trans (dif_pos rfl)
  have hcomm : ∀ i j, (ComplexShape.up ℤ).Rel i j →
      (atDegree i).hom ≫ K.d i j = D.d i j ≫ (atDegree j).hom := by
    intro i j hij
    change i + 1 = j at hij
    by_cases hi : i = -1
    · subst hi
      have hj : j = 0 := by omega
      subst hj
      have hd := twoTermPresentation_differential E
      rw [hterm_m1, hterm_0]
      simp only [Iso.trans_hom]
      rw [← Category.assoc]
      rw [HomologicalComplex.double_d (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
        (i₁ := (0 : ℤ)) d (by decide)]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      change (HomologicalComplex.doubleXIso₀ d step).hom ≫
          (eqToIso (twoTermPresentation_neg E)).hom ≫ K.d (-1) 0 =
        (HomologicalComplex.doubleXIso₀ d step).hom ≫
          E.twoTermPresentation.differential ≫ (eqToIso (twoTermPresentation_zero E)).hom
      rw [twoTermPresentation_differential E]
      rw [show (eqToIso (twoTermPresentation_neg E)).hom =
          eqToHom (twoTermPresentation_neg E) from rfl,
        show (eqToIso (twoTermPresentation_zero E)).hom =
          eqToHom (twoTermPresentation_zero E) from rfl]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Category.comp_id, eqToHom_trans]
      all_goals first | rfl | decide | simp
    · rw [HomologicalComplex.double_d_eq_zero₀ (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
        (i₁ := (0 : ℤ)) d (by decide) i j hi, Limits.zero_comp]
      by_cases hz : i = 0
      · subst i
        have hj : j = 1 := by omega
        subst hj
        rw [hterm_0]
        have hzero : K.d 0 1 = 0 :=
          Limits.IsZero.eq_zero_of_tgt (f := K.d 0 1)
            (K.isZero_of_isStrictlyLE 0 1 (by omega))
        rw [hzero, Limits.comp_zero]
      · have hsrc : (atDegree i).hom = 0 :=
          Limits.IsZero.eq_zero_of_src (f := (atDegree i).hom)
            (HomologicalComplex.isZero_double_X d step i hi hz)
        rw [hsrc, Limits.zero_comp]
  let θ : D ≅ K := HomologicalComplex.Hom.isoOfComponents atDegree hcomm
  refine ⟨θ, ?_, ?_, ?_⟩
  · unfold RelativePerfectObstructionTheory.twoTermPresentation
    rfl
  · simp only [θ, HomologicalComplex.Hom.isoOfComponents_hom_f]
    change (atDegree (-1)).hom = _
    rw [hterm_m1]
  · simp only [θ, HomologicalComplex.Hom.isoOfComponents_hom_f]
    change (atDegree 0).hom = _
    rw [hterm_0]

end HodgeAtoms.Stack
