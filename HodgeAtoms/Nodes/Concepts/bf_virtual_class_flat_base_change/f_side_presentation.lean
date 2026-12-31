module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale.api
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk

public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

/-- The isomorphism in the derived category presenting the pullback complex of a global
two-term presentation as the derived pullback of its source. -/
noncomputable def pullbackPresentationIso
    {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {K : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
    (P : GlobalTwoTermPresentation X hX K) :
    DerivedCategory.Q.obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).map P.differential) (by decide)) ≅
      (dmStackDerivedPullback g hX hX').obj K := by
  classical
  let R_X := structureSheafCommRing X.toSchPseudofunctor
  let R_X' := structureSheafCommRing X'.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism g hX hX'
  let T := Sheaf.modulePullback R_X R_X' φ
  letI : T.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R_X R_X' φ).choose
  let L := Sheaf.ringedToposTotalLeftPullback R_X R_X' φ
  let D : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf R_X)) ℤ :=
    HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      P.differential (by decide)
  have hCmp : IsIso ((Sheaf.ringedToposPullbackCochainComparison R_X R_X' φ).app D) := by
    refine HodgeAtoms.Stack.boundedFiniteLocallyFreeCochainComparisonIso R_X R_X' φ D (-1) 0 ?_ ?_
    · intro n hn
      exact HomologicalComplex.isZero_double_X P.differential (by decide) n
        (by omega) (by omega)
    · intro n h1 h2
      have hn : n = -1 ∨ n = 0 := by omega
      rcases hn with rfl | rfl
      · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R_X)).prop_of_iso
          (HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
            P.differential (by decide)).symm P.neg_locallyFree
      · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R_X)).prop_of_iso
          (HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
            P.differential (by decide) (by decide)).symm P.zero_locallyFree
  let cmp : L.obj (DerivedCategory.Q.obj D) ≅
      DerivedCategory.Q.obj ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj D) :=
    asIso ((Sheaf.ringedToposPullbackCochainComparison R_X R_X' φ).app D)
  let eMap : DerivedCategory.Q.obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (T.map P.differential) (by decide)) ≅
      DerivedCategory.Q.obj ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj D) :=
    DerivedCategory.Q.mapIso
      ((HodgeAtoms.cochainDoubleFunctorMapComplexIso T (-1)).app (Arrow.mk P.differential))
  exact eMap ≪≫ cmp.symm ≪≫ L.mapIso P.iso

/-- Compatibility of the pulled-back dual-term isomorphisms with the differential. -/
theorem dualTermIso_compatibility
    {X M : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hM : IsDeligneMumford M)
    (g : StackInGroupoids.Hom M X)
    {M₀ M₁ : StackFiniteLocallyFreeModule X} (δ : M₀.carrier ⟶ M₁.carrier)
    {Y₀ Y₁ : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hY₀ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Y₀)
    (hY₁ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Y₁)
    (d : Y₁ ⟶ Y₀)
    (dualIso₀ : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ Y₀.dual)
    (dualIso₁ : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ Y₁.dual)
    (dualIsoEq : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ dualIso₁.hom =
        dualIso₀.hom ≫ (MonoidalClosed.pre d).app
          (SheafOfModules.unit (ringCatSheaf
            (structureSheafCommRing X.toSchPseudofunctor)))) :
    let φ := inducedEtaleRingedToposMorphism g hX hM
    let T := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing M.toSchPseudofunctor) φ
    let C_M := SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor))
    let U_M := SheafOfModules.unit (ringCatSheaf
      (structureSheafCommRing M.toSchPseudofunctor))
    (SheafOfModules.restrictScalars (structureSheafComparison M).hom).map
        (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap g δ)) ≫
        (dualTermIso hX hM g M₁ Y₁ hY₁ dualIso₁).hom =
      (dualTermIso hX hM g M₀ Y₀ hY₀ dualIso₀).hom ≫
        (MonoidalClosed.pre (C := C_M) (A := T.obj Y₀) (B := T.obj Y₁)
          (T.map d)).app U_M := by
  classical
  intro φ T C_M U_M
  let R_X := structureSheafCommRing X.toSchPseudofunctor
  let R_M := structureSheafCommRing M.toSchPseudofunctor
  letI : T.Monoidal := Sheaf.modulePullbackMonoidal R_X R_M φ
  haveI hcmp0 : IsIso (stackFiniteLocallyFree_etalePullbackComparison g hX hM M₀) :=
    stackFiniteLocallyFree_etalePullbackComparison_iso g hX hM M₀
  haveI hcmp1 : IsIso (stackFiniteLocallyFree_etalePullbackComparison g hX hM M₁) :=
    stackFiniteLocallyFree_etalePullbackComparison_iso g hX hM M₁
  let C_X := SheafOfModules.{u + 1} (ringCatSheaf R_X)
  let toCommX := SheafOfModules.restrictScalars (structureSheafComparison X).hom
  let toCommM := SheafOfModules.restrictScalars (structureSheafComparison M).hom
  let U_X := SheafOfModules.unit (ringCatSheaf R_X)
  let cmp0 : T.obj (toCommX.obj (stackFiniteLocallyFree_toEtale M₀)) ≅
      toCommM.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₀)) :=
    asIso (stackFiniteLocallyFree_etalePullbackComparison g hX hM M₀)
  let cmp1 : T.obj (toCommX.obj (stackFiniteLocallyFree_toEtale M₁)) ≅
      toCommM.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₁)) :=
    asIso (stackFiniteLocallyFree_etalePullbackComparison g hX hM M₁)
  let B := toCommM.map (stackFiniteLocallyFree_toEtaleMap
    (stackFiniteLocallyFree_pullbackMap g δ))
  let Xf := toCommX.map (stackFiniteLocallyFree_toEtaleMap δ)
  let comp0 := monoidalInternalDualComparison
    (C := SheafOfModules.{u + 1} (ringCatSheaf R_X))
    (D := SheafOfModules.{u + 1} (ringCatSheaf R_M)) T Y₀
  let comp1 := monoidalInternalDualComparison
    (C := SheafOfModules.{u + 1} (ringCatSheaf R_X))
    (D := SheafOfModules.{u + 1} (ringCatSheaf R_M)) T Y₁
  have hdi : Xf ≫ dualIso₁.hom = dualIso₀.hom ≫
      (MonoidalClosed.pre (C := SheafOfModules.{u + 1} (ringCatSheaf R_X))
        (A := Y₀) (B := Y₁) d).app U_X := by
    simpa only [Xf, U_X, R_X, toCommX] using dualIsoEq
  have hnat : T.map Xf ≫ cmp1.hom = cmp0.hom ≫ B := by
    simpa only [cmp0, cmp1, B, Xf, T, R_X, R_M, toCommX, toCommM, φ, asIso_hom] using
      (stackFiniteLocallyFree_etalePullbackComparison_naturality g hX hM δ)
  have hb0 : cmp0.inv ≫ T.map dualIso₀.hom ≫ comp0 =
      (dualTermIso hX hM g M₀ Y₀ hY₀ dualIso₀).hom := by
    rw [dualTermIso_hom]
    simp only [comp0, cmp0, T, R_X, R_M, φ, Iso.trans_hom, Iso.symm_hom, asIso_hom,
      asIso_inv, Functor.mapIso_hom]
  have hb1 : cmp1.inv ≫ T.map dualIso₁.hom ≫ comp1 =
      (dualTermIso hX hM g M₁ Y₁ hY₁ dualIso₁).hom := by
    rw [dualTermIso_hom]
    simp only [comp1, cmp1, T, R_X, R_M, φ, Iso.trans_hom, Iso.symm_hom, asIso_hom,
      asIso_inv, Functor.mapIso_hom]
  have hL : B ≫ cmp1.inv = cmp0.inv ≫ T.map Xf := by
    calc
      B ≫ cmp1.inv
          = (cmp0.inv ≫ cmp0.hom) ≫ B ≫ cmp1.inv := by
            rw [cmp0.inv_hom_id]
            simp
      _ = cmp0.inv ≫ (cmp0.hom ≫ B) ≫ cmp1.inv := by simp [Category.assoc]
      _ = cmp0.inv ≫ (T.map Xf ≫ cmp1.hom) ≫ cmp1.inv := by rw [← hnat]
      _ = cmp0.inv ≫ T.map Xf := by simp [Category.assoc]
  have hH' : B ≫ (dualTermIso hX hM g M₁ Y₁ hY₁ dualIso₁).hom =
      (dualTermIso hX hM g M₀ Y₀ hY₀ dualIso₀).hom ≫
        (MonoidalClosed.pre (C := C_M) (A := T.obj Y₀) (B := T.obj Y₁)
          (T.map d)).app U_M := by
    have hnd : comp0 ≫ (MonoidalClosed.pre (C := C_M) (A := T.obj Y₀)
        (B := T.obj Y₁) (T.map d)).app U_M =
        T.map ((MonoidalClosed.pre (C := C_X) (A := Y₀) (B := Y₁) d).app U_X) ≫
          comp1 := by
      have h := HodgeAtoms.monoidalInternalDualComparison_naturality T d
      simpa only [comp0, comp1, C_X, C_M, R_X, R_M, U_X, U_M,
        TauCeti.SheafOfModules.tensorUnit_eq] using h
    calc
      B ≫ (dualTermIso hX hM g M₁ Y₁ hY₁ dualIso₁).hom
          = B ≫ (cmp1.inv ≫ T.map dualIso₁.hom ≫ comp1) := by rw [← hb1]
      _ = (B ≫ cmp1.inv) ≫ (T.map dualIso₁.hom ≫ comp1) := by
            simp only [Category.assoc]
      _ = (cmp0.inv ≫ T.map Xf) ≫ (T.map dualIso₁.hom ≫ comp1) := by rw [hL]
      _ = cmp0.inv ≫ T.map (Xf ≫ dualIso₁.hom) ≫ comp1 := by
            simp only [Category.assoc]
            rw [T.map_comp Xf dualIso₁.hom]
            simp only [Category.assoc]
      _ = cmp0.inv ≫ T.map dualIso₀.hom ≫
            T.map ((MonoidalClosed.pre (C := C_X) (A := Y₀) (B := Y₁) d).app U_X) ≫
              comp1 := by
            rw [hdi, T.map_comp]
            simp only [Category.assoc]
      _ = (cmp0.inv ≫ T.map dualIso₀.hom ≫ comp0) ≫
            (MonoidalClosed.pre (C := C_M) (A := T.obj Y₀) (B := T.obj Y₁)
              (T.map d)).app U_M := by
            rw [← hnd]
            simp only [Category.assoc]
      _ = (dualTermIso hX hM g M₀ Y₀ hY₀ dualIso₀).hom ≫
            (MonoidalClosed.pre (C := C_M) (A := T.obj Y₀) (B := T.obj Y₁)
              (T.map d)).app U_M := by rw [hb0]
  simpa only [B] using hH'

/-- For a compatible obstruction theory `F` on `X'` and a presentation `P` of the resolution of
`E` on `X` with dual-module data `M₀, M₁`, the pullback of `P` along `g` composed with the
derived isomorphism of `compatible` is a global two-term presentation of the resolution of `F`
on `X'`, with terms the pulled-back terms of `P`, and the pullbacks of the dual isomorphisms
are compatible with its differential. -/
theorem exists_baseChangePresentation_withDual
    {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      p'.left ≫ i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
    (compatible : E.IsBaseChangeCompatible F g.left i.left e)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (dualIso₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ P.zero.dual)
    (dualIso₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ P.neg.dual)
    (dualIsoEq : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ dualIso₁.hom =
        dualIso₀.hom ≫ (MonoidalClosed.pre (A := P.zero) (B := P.neg)
          P.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor)))) :
    ∃ (comparison : (dmStackDerivedPullback g.left hX.1 hX'.1).obj
          (DerivedCategory.Q.obj E.resolution) ≅
        DerivedCategory.Q.obj F.resolution),
      (comparison.hom ≫ F.morphism =
        (dmStackDerivedPullback g.left hX.1 hX'.1).map E.morphism ≫
          (RelativeDmCotangentDescent hX.1 hX'.1 hB.1 hB'.1 p.left p'.left g.left i.left e
            E.presentation F.presentation).val) ∧
      let φ := inducedEtaleRingedToposMorphism g.left hX.1 hX'.1
      let T := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
        (structureSheafCommRing X'.X.toSchPseudofunctor) φ
      let P₀ : GlobalTwoTermPresentation X'.X hX'.1 (DerivedCategory.Q.obj F.resolution) :=
        { neg := T.obj P.neg
          zero := T.obj P.zero
          differential := T.map P.differential
          neg_locallyFree :=
            HodgeAtoms.Stack.modulePullback_preserves_isFiniteLocallyFree φ P.neg_locallyFree
          zero_locallyFree :=
            HodgeAtoms.Stack.modulePullback_preserves_isFiniteLocallyFree φ P.zero_locallyFree
          iso := pullbackPresentationIso g.left hX.1 hX'.1 P ≪≫ comparison }
      ∃ (P' : GlobalTwoTermPresentation X'.X hX'.1 (DerivedCategory.Q.obj F.resolution)),
        P' = P₀ ∧
        ∃ (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X'.X).hom).obj
              (stackFiniteLocallyFree_toEtale
                (stackFiniteLocallyFree_pullback g.left M₀)) ≅
              ((Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
                (structureSheafCommRing X'.X.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism g.left hX.1 hX'.1)).obj P.zero).dual)
          (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X'.X).hom).obj
              (stackFiniteLocallyFree_toEtale
                (stackFiniteLocallyFree_pullback g.left M₁)) ≅
              ((Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
                (structureSheafCommRing X'.X.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism g.left hX.1 hX'.1)).obj P.neg).dual),
          ((SheafOfModules.restrictScalars (structureSheafComparison X'.X).hom).map
              (stackFiniteLocallyFree_toEtaleMap
                (stackFiniteLocallyFree_pullbackMap g.left δ)) ≫ b₁.hom =
            b₀.hom ≫ (MonoidalClosed.pre
              (A := (Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
                (structureSheafCommRing X'.X.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism g.left hX.1 hX'.1)).obj P.zero)
              (B := (Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
                (structureSheafCommRing X'.X.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism g.left hX.1 hX'.1)).obj P.neg)
              ((Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
                (structureSheafCommRing X'.X.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism g.left hX.1 hX'.1)).map P.differential)).app
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
                (structureSheafCommRing X'.X.toSchPseudofunctor)))) := by
  classical
  obtain ⟨comparison, hcomparison⟩ := compatible
  refine ⟨comparison, hcomparison, ?_⟩
  intro φ T P₀
  refine ⟨P₀, rfl, ?_⟩
  let b₀ := dualTermIso hX.1 hX'.1 g.left M₀ P.zero P.zero_locallyFree dualIso₀
  let b₁ := dualTermIso hX.1 hX'.1 g.left M₁ P.neg P.neg_locallyFree dualIso₁
  have hcompat := dualTermIso_compatibility hX.1 hX'.1 g.left δ
    P.zero_locallyFree P.neg_locallyFree P.differential
    dualIso₀ dualIso₁ dualIsoEq
  exact ⟨b₀, b₁, hcompat⟩

end HodgeAtoms.Stack

