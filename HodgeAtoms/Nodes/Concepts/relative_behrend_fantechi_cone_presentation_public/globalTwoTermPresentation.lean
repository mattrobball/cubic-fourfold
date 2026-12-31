module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- The global two-term presentation of the resolution complex of a relative perfect
obstruction theory given by the resolution itself: its terms in degrees -1 and 0, its
differential, and the identity comparison of the resulting double complex with the
resolution in the derived category. -/
def globalTwoTermPresentationOfResolution {X B : StackOver S} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) :
    GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) where
  neg := E.resolution.X (-1)
  zero := E.resolution.X 0
  differential := E.resolution.d (-1) 0
  neg_locallyFree := E.finiteLocallyFreeMinusOne
  zero_locallyFree := E.finiteLocallyFreeZero
  iso := by
    haveI : E.resolution.IsStrictlyGE (-1) := E.boundedBelow
    haveI : E.resolution.IsStrictlyLE 0 := E.boundedAbove
    set termIso : ∀ i : ℤ,
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
          (i₁ := (0 : ℤ)) (E.resolution.d (-1) 0) (by decide)).X i ≅
          E.resolution.X i := fun i =>
      if hi1 : i = -1 then by
        subst hi1
        exact HomologicalComplex.doubleXIso₀ (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ))
          (c := ComplexShape.up ℤ) (E.resolution.d (-1) 0) (by decide)
      else if hi0 : i = 0 then by
        subst hi0
        exact HomologicalComplex.doubleXIso₁ (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ))
          (c := ComplexShape.up ℤ) (E.resolution.d (-1) 0) (by decide) (by norm_num)
      else Limits.IsZero.iso
        (HomologicalComplex.isZero_double_X _ _ _ hi1 hi0)
        (by
          have hcases : i < -1 ∨ 0 < i := by omega
          rcases hcases with h | h
          · exact CochainComplex.isZero_of_isStrictlyGE _ _ _ h
          · exact CochainComplex.isZero_of_isStrictlyLE _ _ _ h) with htermIso
    have hzdouble : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
        Limits.IsZero ((HomologicalComplex.double (c := ComplexShape.up ℤ)
          (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ)) (E.resolution.d (-1) 0) (by decide)).X i) :=
      fun i hi1 hi0 => HomologicalComplex.isZero_double_X _ _ _ hi1 hi0
    have hterm_m1 : termIso (-1) = HomologicalComplex.doubleXIso₀
        (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ)) (c := ComplexShape.up ℤ)
        (E.resolution.d (-1) 0) (by decide) := dif_pos rfl
    have hterm_0 : termIso 0 = HomologicalComplex.doubleXIso₁
        (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ)) (c := ComplexShape.up ℤ)
        (E.resolution.d (-1) 0) (by decide) (by norm_num) :=
      (dif_neg (by norm_num)).trans (dif_pos rfl)
    have hcomm : ∀ i j (hij : (ComplexShape.up ℤ).Rel i j),
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
          (i₁ := (0 : ℤ)) (E.resolution.d (-1) 0) (by decide)).d i j ≫
            (termIso j).hom =
          (termIso i).hom ≫ E.resolution.d i j := by
      intro i j hij
      have hij : i + 1 = j := hij
      by_cases hi1 : i = -1
      · subst hi1
        have hj : j = 0 := by omega
        subst hj
        rw [hterm_0, hterm_m1,
          HomologicalComplex.double_d (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
            (i₁ := (0 : ℤ)) (E.resolution.d (-1) 0) (by decide)
            (show (-1 : ℤ) ≠ 0 by norm_num)]
        simp [CategoryTheory.Category.assoc]
      · rw [HomologicalComplex.double_d_eq_zero₀ (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ)) (E.resolution.d (-1) 0) (by decide) i j hi1, Limits.zero_comp]
        by_cases hi0 : i = 0
        · subst hi0
          have hj : j = 1 := by omega
          subst hj
          rw [hterm_0,
            Limits.IsZero.eq_zero_of_tgt (f := E.resolution.d 0 1)
              (CochainComplex.isZero_of_isStrictlyLE _ _ _ (show (0 : ℤ) < 1 by norm_num)),
            Limits.comp_zero]
        · rw [Limits.IsZero.eq_zero_of_src (f := (termIso i).hom) (hzdouble i hi1 hi0), Limits.zero_comp]
    have hcommInv : ∀ i j (hij : (ComplexShape.up ℤ).Rel i j),
        E.resolution.d i j ≫ (termIso j).inv =
          (termIso i).inv ≫
            (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
              (i₁ := (0 : ℤ)) (E.resolution.d (-1) 0) (by decide)).d i j := by
      intro i j hij
      have hij : i + 1 = j := hij
      by_cases hi1 : i = -1
      · subst hi1
        have hj : j = 0 := by omega
        subst hj
        rw [hterm_0, hterm_m1,
          HomologicalComplex.double_d (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
            (i₁ := (0 : ℤ)) (E.resolution.d (-1) 0) (by decide)
            (show (-1 : ℤ) ≠ 0 by norm_num)]
        simp [CategoryTheory.Category.assoc]
      · rw [HomologicalComplex.double_d_eq_zero₀ (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ)) (E.resolution.d (-1) 0) (by decide) i j hi1, Limits.comp_zero]
        by_cases hi0 : i = 0
        · subst hi0
          have hj : j = 1 := by omega
          subst hj
          rw [Limits.IsZero.eq_zero_of_tgt (f := E.resolution.d 0 1)
              (CochainComplex.isZero_of_isStrictlyLE _ _ _ (show (0 : ℤ) < 1 by norm_num)),
            Limits.zero_comp]
        · rw [Limits.IsZero.eq_zero_of_src (f := E.resolution.d i j) (by
              have hcases : i < -1 ∨ 0 < i := by omega
              rcases hcases with h | h
              · exact CochainComplex.isZero_of_isStrictlyGE _ _ _ h
              · exact CochainComplex.isZero_of_isStrictlyLE _ _ _ h),
            Limits.zero_comp]
    refine DerivedCategory.Q.mapIso ⟨
      { f := fun i => (termIso i).hom, comm' := fun i j hij => (hcomm i j hij).symm },
      { f := fun i => (termIso i).inv, comm' := fun i j hij => (hcommInv i j hij).symm },
      ?_, ?_⟩
    · refine HomologicalComplex.Hom.ext (funext fun i => ?_)
      exact Iso.hom_inv_id (termIso i)
    · refine HomologicalComplex.Hom.ext (funext fun i => ?_)
      exact Iso.inv_hom_id (termIso i)

end HodgeAtoms.Stack
