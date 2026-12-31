module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.globalTwoTermPresentation
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

universe u

/-- A two-term complex of finite locally free sheaves on the small étale site of a
Deligne--Mumford stack, together with an isomorphism in the derived category from its
double complex to a given object `K`, yields a global two-term presentation of `K`. -/
theorem exists_globalTwoTermPresentation_of_twoTermComplex {M : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M)
    (R' : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor))) ℤ)
    (hge : R'.IsStrictlyGE (-1)) (hle : R'.IsStrictlyLE 0)
    (hf1 : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) (R'.X (-1)))
    (hf0 : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) (R'.X 0))
    (K : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor))))
    (cmpr : K ≅ DerivedCategory.Q.obj R') :
    Nonempty (GlobalTwoTermPresentation M hM K) := by
  classical
  have : R'.IsStrictlyGE (-1) := hge
  have : R'.IsStrictlyLE 0 := hle
  set termIso : ∀ i : ℤ,
      (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
        (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide)).X i ≅
        R'.X i := fun i =>
    if hi1 : i = -1 then by
      subst hi1
      exact HomologicalComplex.doubleXIso₀ (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ))
        (c := ComplexShape.up ℤ) (R'.d (-1) 0) (by decide)
    else if hi0 : i = 0 then by
      subst hi0
      exact HomologicalComplex.doubleXIso₁ (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ))
        (c := ComplexShape.up ℤ) (R'.d (-1) 0) (by decide) (by norm_num)
    else Limits.IsZero.iso
      (HomologicalComplex.isZero_double_X _ _ _ hi1 hi0)
      (by
        have hcases : i < -1 ∨ 0 < i := by omega
        rcases hcases with h | h
        · exact CochainComplex.isZero_of_isStrictlyGE _ _ _ h
        · exact CochainComplex.isZero_of_isStrictlyLE _ _ _ h) with htermIso
  have hzdouble : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      Limits.IsZero ((HomologicalComplex.double (c := ComplexShape.up ℤ)
        (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide)).X i) :=
    fun i hi1 hi0 => HomologicalComplex.isZero_double_X _ _ _ hi1 hi0
  have hterm_m1 : termIso (-1) = HomologicalComplex.doubleXIso₀
      (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ)) (c := ComplexShape.up ℤ)
      (R'.d (-1) 0) (by decide) := dif_pos rfl
  have hterm_0 : termIso 0 = HomologicalComplex.doubleXIso₁
      (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ)) (c := ComplexShape.up ℤ)
      (R'.d (-1) 0) (by decide) (by norm_num) :=
    (dif_neg (by norm_num)).trans (dif_pos rfl)
  have hcomm : ∀ i j (hij : (ComplexShape.up ℤ).Rel i j),
      (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
        (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide)).d i j ≫
          (termIso j).hom =
        (termIso i).hom ≫ R'.d i j := by
    intro i j hij
    have hij : i + 1 = j := hij
    by_cases hi1 : i = -1
    · subst hi1
      have hj : j = 0 := by omega
      subst hj
      rw [hterm_0, hterm_m1,
        HomologicalComplex.double_d (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
          (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide)
          (show (-1 : ℤ) ≠ 0 by norm_num)]
      simp [CategoryTheory.Category.assoc]
    · rw [HomologicalComplex.double_d_eq_zero₀ (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide) i j hi1, Limits.zero_comp]
      by_cases hi0 : i = 0
      · subst hi0
        have hj : j = 1 := by omega
        subst hj
        rw [hterm_0,
          Limits.IsZero.eq_zero_of_tgt (f := R'.d 0 1)
            (CochainComplex.isZero_of_isStrictlyLE _ _ _ (show (0 : ℤ) < 1 by norm_num)),
          Limits.comp_zero]
      · rw [Limits.IsZero.eq_zero_of_src (f := (termIso i).hom) (hzdouble i hi1 hi0), Limits.zero_comp]
  have hcommInv : ∀ i j (hij : (ComplexShape.up ℤ).Rel i j),
      R'.d i j ≫ (termIso j).inv =
        (termIso i).inv ≫
          (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
            (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide)).d i j := by
    intro i j hij
    have hij : i + 1 = j := hij
    by_cases hi1 : i = -1
    · subst hi1
      have hj : j = 0 := by omega
      subst hj
      rw [hterm_0, hterm_m1,
        HomologicalComplex.double_d (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
          (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide)
          (show (-1 : ℤ) ≠ 0 by norm_num)]
      simp [CategoryTheory.Category.assoc]
    · rw [HomologicalComplex.double_d_eq_zero₀ (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide) i j hi1, Limits.comp_zero]
      by_cases hi0 : i = 0
      · subst hi0
        have hj : j = 1 := by omega
        subst hj
        rw [Limits.IsZero.eq_zero_of_tgt (f := R'.d 0 1)
            (CochainComplex.isZero_of_isStrictlyLE _ _ _ (show (0 : ℤ) < 1 by norm_num)),
          Limits.zero_comp]
      · rw [Limits.IsZero.eq_zero_of_src (f := R'.d i j) (by
            have hcases : i < -1 ∨ 0 < i := by omega
            rcases hcases with h | h
            · exact CochainComplex.isZero_of_isStrictlyGE _ _ _ h
            · exact CochainComplex.isZero_of_isStrictlyLE _ _ _ h),
          Limits.zero_comp]
  have hdouble : DerivedCategory.Q.obj
      (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
        (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide)) ≅ DerivedCategory.Q.obj R' :=
    DerivedCategory.Q.mapIso ⟨
      { f := fun i => (termIso i).hom, comm' := fun i j hij => (hcomm i j hij).symm },
      { f := fun i => (termIso i).inv, comm' := fun i j hij => (hcommInv i j hij).symm },
      by
        refine HomologicalComplex.Hom.ext (funext fun i => ?_)
        exact Iso.hom_inv_id (termIso i),
      by
        refine HomologicalComplex.Hom.ext (funext fun i => ?_)
        exact Iso.inv_hom_id (termIso i)⟩
  exact ⟨{
    neg := R'.X (-1)
    zero := R'.X 0
    differential := R'.d (-1) 0
    neg_locallyFree := hf1
    zero_locallyFree := hf0
    iso := hdouble ≪≫ cmpr.symm }⟩

/-- Any Deligne--Mumford stack in universe 0 carries a global two-term presentation of the
derived pullback of the resolution of a relative perfect obstruction theory along an
equivalence of stacks over the base. -/
theorem exists_globalTwoTermPresentation_dmStackDerivedPullback
    {S : Scheme.{0}} {X B : StackOver S}
    {M : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X.X) (hB : IsAlgebraicStack B.X)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX hB)
    (hM : IsDeligneMumford M)
    (e : StackInGroupoids.Hom M X.X) :
    Nonempty (GlobalTwoTermPresentation M hM
      ((dmStackDerivedPullback e hX hM).obj (DerivedCategory.Q.obj E.resolution))) := by
  obtain ⟨R', hge, hle, hf1, hf0, cmpr, _⟩ := E.exists_pulledBackResolution e
  exact exists_globalTwoTermPresentation_of_twoTermComplex hM R' hge hle hf1 hf0 _ cmpr

end HodgeAtoms.Stack
