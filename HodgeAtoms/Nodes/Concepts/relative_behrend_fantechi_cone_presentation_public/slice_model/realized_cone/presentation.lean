module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree

public noncomputable section

set_option autoImplicit false

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Along any morphism `g : M ⟶ X` of Deligne–Mumford stacks, the derived pullback of the
resolution of a relative perfect obstruction theory `E` on `X` admits a global two-term
presentation on `M` whose degree `-1` and `0` terms are isomorphic to the small étale module
pullbacks of `E.resolution.X (-1)` and `E.resolution.X 0`, compatibly with the differential. -/
theorem exists_pulledBackPresentation
    {X B M : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X B}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B}
    (E : RelativePerfectObstructionTheory p hX hB)
    (hM : IsDeligneMumford M) (g : StackInGroupoids.Hom M X) :
    ∃ (P : GlobalTwoTermPresentation M hM
        ((dmStackDerivedPullback g hX hM).obj (DerivedCategory.Q.obj E.resolution)))
      (n : P.neg ≅ (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing M.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hM)).obj (E.resolution.X (-1)))
      (z : P.zero ≅ (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing M.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hM)).obj (E.resolution.X 0)),
      P.differential ≫ z.hom =
        n.hom ≫ (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing M.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hM)).map (E.resolution.d (-1) 0) := by
  classical
  let φ := inducedEtaleRingedToposMorphism g hX hM
  let T := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing M.toSchPseudofunctor) φ
  have : T.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  have := E.boundedBelow
  have := E.boundedAbove
  have : Limits.HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  let _ := instHasSheafifyType (etaleTopology X.toSchPseudofunctor)
  let _ := instHasSheafifyType (etaleTopology M.toSchPseudofunctor)
  have hCmp : IsIso ((Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing M.toSchPseudofunctor) φ).app E.resolution) := by
    refine boundedFiniteLocallyFreeCochainComparisonIso.{u + 1} _ _ _ _ (-1) 0 ?_ ?_
    · rintro n (hn | hn)
      · exact E.resolution.isZero_of_isStrictlyGE (-1) n hn
      · exact E.resolution.isZero_of_isStrictlyLE 0 n hn
    · intro n h₁ h₂
      obtain rfl | rfl : n = -1 ∨ n = 0 := by omega
      · exact E.finiteLocallyFreeMinusOne
      · exact E.finiteLocallyFreeZero
  let R' : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor))) ℤ :=
    (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution
  have : R'.IsStrictlyGE (-1) := (CochainComplex.isStrictlyGE_iff _ (-1)).2 fun i hi =>
    T.map_isZero (E.resolution.isZero_of_isStrictlyGE (-1) i hi)
  have : R'.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff _ 0).2 fun i hi =>
    T.map_isZero (E.resolution.isZero_of_isStrictlyLE 0 i hi)
  have hf1 : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) (R'.X (-1)) :=
    modulePullback_preserves_isFiniteLocallyFree φ E.finiteLocallyFreeMinusOne
  have hf0 : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) (R'.X 0) :=
    modulePullback_preserves_isFiniteLocallyFree φ E.finiteLocallyFreeZero
  let cmpr : (dmStackDerivedPullback g hX hM).obj (DerivedCategory.Q.obj E.resolution) ≅
      DerivedCategory.Q.obj R' :=
    @asIso _ _ _ _ ((Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing M.toSchPseudofunctor) φ).app E.resolution) hCmp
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
        (c := ComplexShape.up ℤ) (R'.d (-1) 0) (by decide) (by decide)
    else Limits.IsZero.iso
      (HomologicalComplex.isZero_double_X _ _ _ hi1 hi0)
      (by
        have hcases : i < -1 ∨ 0 < i := by omega
        rcases hcases with h | h
        · exact CochainComplex.isZero_of_isStrictlyGE _ _ _ h
        · exact CochainComplex.isZero_of_isStrictlyLE _ _ _ h)
  have hzdouble : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      Limits.IsZero ((HomologicalComplex.double (c := ComplexShape.up ℤ)
        (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide)).X i) :=
    fun i hi1 hi0 => HomologicalComplex.isZero_double_X _ _ _ hi1 hi0
  have hterm_m1 : termIso (-1) = HomologicalComplex.doubleXIso₀
      (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ)) (c := ComplexShape.up ℤ)
      (R'.d (-1) 0) (by decide) := dite_eq_left rfl
  have hterm_0 : termIso 0 = HomologicalComplex.doubleXIso₁
      (i₀ := (-1 : ℤ)) (i₁ := (0 : ℤ)) (c := ComplexShape.up ℤ)
      (R'.d (-1) 0) (by decide) (by decide) :=
    (dite_eq_right (by decide)).trans (dite_eq_left rfl)
  have hcomm : ∀ i j (hij : (ComplexShape.up ℤ).Rel i j),
      (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
        (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide)).d i j ≫
          (termIso j).hom =
        (termIso i).hom ≫ R'.d i j := by
    intro i j hij
    have hij' : i + 1 = j := hij
    by_cases hi1 : i = -1
    · subst hi1
      have hj : j = 0 := by omega
      subst hj
      rw [hterm_0, hterm_m1,
        HomologicalComplex.double_d (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
          (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide) (show (-1 : ℤ) ≠ 0 by decide)]
      simp [Category.assoc]
    · rw [HomologicalComplex.double_d_eq_zero₀ (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
        (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide) i j hi1, Limits.zero_comp]
      by_cases hi0 : i = 0
      · subst hi0
        have hj : j = 1 := by omega
        subst hj
        rw [hterm_0,
          Limits.IsZero.eq_zero_of_tgt (f := R'.d 0 1)
            (CochainComplex.isZero_of_isStrictlyLE _ _ _ (show (0 : ℤ) < 1 by decide)),
          Limits.comp_zero]
      · rw [Limits.IsZero.eq_zero_of_src (f := (termIso i).hom) (hzdouble i hi1 hi0),
          Limits.zero_comp]
  have hcommInv : ∀ i j (hij : (ComplexShape.up ℤ).Rel i j),
      R'.d i j ≫ (termIso j).inv =
        (termIso i).inv ≫
          (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
            (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide)).d i j := by
    intro i j hij
    have hij' : i + 1 = j := hij
    by_cases hi1 : i = -1
    · subst hi1
      have hj : j = 0 := by omega
      subst hj
      rw [hterm_0, hterm_m1,
        HomologicalComplex.double_d (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
          (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide) (show (-1 : ℤ) ≠ 0 by decide)]
      simp
    · rw [HomologicalComplex.double_d_eq_zero₀ (c := ComplexShape.up ℤ) (i₀ := (-1 : ℤ))
        (i₁ := (0 : ℤ)) (R'.d (-1) 0) (by decide) i j hi1, Limits.comp_zero]
      by_cases hi0 : i = 0
      · subst hi0
        have hj : j = 1 := by omega
        subst hj
        rw [Limits.IsZero.eq_zero_of_tgt (f := R'.d 0 1)
            (CochainComplex.isZero_of_isStrictlyLE _ _ _ (show (0 : ℤ) < 1 by decide)),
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
    iso := hdouble ≪≫ cmpr.symm }, Iso.refl _, Iso.refl _, by simp; rfl⟩

end HodgeAtoms.Stack
