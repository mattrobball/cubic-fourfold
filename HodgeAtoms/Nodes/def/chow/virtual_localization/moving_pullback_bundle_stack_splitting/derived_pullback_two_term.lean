module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.two_term_iso
public import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonCanonical

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Two cochain complexes supported in degrees `-1` and `0` on two Deligne-Mumford stacks,
with finite locally free terms, are identified after derived pullback to a common stack if
the ordinary module pullbacks of their terms are isomorphic compatibly with the
differentials. -/
theorem nonempty_dmStackDerivedPullback_iso_of_supported {k : Type u} [Field k]
    {P M F : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom P M) (p : StackInGroupoids.Hom P F)
    (hM : IsDeligneMumford M) (hF : IsDeligneMumford F) (hP : IsDeligneMumford P)
    (C : CochainComplex (DifferentialStackModules M) ℤ)
    (K : CochainComplex (DifferentialStackModules F) ℤ)
    (hCz : ∀ j : ℤ, j ≠ -1 → j ≠ 0 → Limits.IsZero (C.X j))
    (hKz : ∀ j : ℤ, j ≠ -1 → j ≠ 0 → Limits.IsZero (K.X j))
    (hCf : ∀ n : ℤ, -1 ≤ n → n ≤ 0 →
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) (C.X n))
    (hKf : ∀ n : ℤ, -1 ≤ n → n ≤ 0 →
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)) (K.X n))
    (e0 : (Sheaf.modulePullback
        (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing P.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism t hM hP)).obj (C.X (-1)) ≅
      (Sheaf.modulePullback
        (structureSheafCommRing F.toSchPseudofunctor)
        (structureSheafCommRing P.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p hF hP)).obj (K.X (-1)))
    (e1 : (Sheaf.modulePullback
        (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing P.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism t hM hP)).obj (C.X 0) ≅
      (Sheaf.modulePullback
        (structureSheafCommRing F.toSchPseudofunctor)
        (structureSheafCommRing P.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p hF hP)).obj (K.X 0))
    (hcomm : e0.hom ≫ (Sheaf.modulePullback
        (structureSheafCommRing F.toSchPseudofunctor)
        (structureSheafCommRing P.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p hF hP)).map (K.d (-1) 0) =
      (Sheaf.modulePullback
        (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing P.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism t hM hP)).map (C.d (-1) 0) ≫ e1.hom) :
    Nonempty ((dmStackDerivedPullback t hM hP).obj (DerivedCategory.Q.obj C) ≅
      (dmStackDerivedPullback p hF hP).obj (DerivedCategory.Q.obj K)) := by
  letI : (Sheaf.modulePullback
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism t hM hP)).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism t hM hP)).choose
  letI : (Sheaf.modulePullback
      (structureSheafCommRing F.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hF hP)).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing F.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hF hP)).choose
  have hCtz : ∀ j : ℤ, j ≠ -1 → j ≠ 0 →
      Limits.IsZero ((((Sheaf.modulePullback
        (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing P.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism t hM hP)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj C).X j) := by
    intro j hj0 hj1
    exact (Sheaf.modulePullback
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism t hM hP)).map_isZero (hCz j hj0 hj1)
  have hKpz : ∀ j : ℤ, j ≠ -1 → j ≠ 0 →
      Limits.IsZero ((((Sheaf.modulePullback
        (structureSheafCommRing F.toSchPseudofunctor)
        (structureSheafCommRing P.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p hF hP)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K).X j) := by
    intro j hj0 hj1
    exact (Sheaf.modulePullback
      (structureSheafCommRing F.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hF hP)).map_isZero (hKz j hj0 hj1)
  have hcommM :
      e0.hom ≫ (((Sheaf.modulePullback
        (structureSheafCommRing F.toSchPseudofunctor)
        (structureSheafCommRing P.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p hF hP)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K).d (-1) 0 =
      (((Sheaf.modulePullback
        (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing P.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism t hM hP)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj C).d (-1) 0 ≫ e1.hom := by
    simp only [Functor.mapHomologicalComplex_obj_d]
    exact hcomm
  have hct : IsIso ((Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism t hM hP)).app C) :=
    boundedFiniteLocallyFreeCochainComparisonIso
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism t hM hP) C (-1) 0
      (fun n hn => hCz n (by omega) (by omega)) hCf
  have hck : IsIso ((Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing F.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hF hP)).app K) :=
    boundedFiniteLocallyFreeCochainComparisonIso
      (structureSheafCommRing F.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hF hP) K (-1) 0
      (fun n hn => hKz n (by omega) (by omega)) hKf
  let ctIso := asIso ((Sheaf.ringedToposPullbackCochainComparison
    (structureSheafCommRing M.toSchPseudofunctor)
    (structureSheafCommRing P.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism t hM hP)).app C)
  let ckIso := asIso ((Sheaf.ringedToposPullbackCochainComparison
    (structureSheafCommRing F.toSchPseudofunctor)
    (structureSheafCommRing P.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism p hF hP)).app K)
  let dC : (Sheaf.modulePullback
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism t hM hP)).obj (C.X (-1)) ⟶
      (Sheaf.modulePullback
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism t hM hP)).obj (C.X 0) :=
    (((Sheaf.modulePullback
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism t hM hP)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj C).d (-1) 0
  let dK : (Sheaf.modulePullback
      (structureSheafCommRing F.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hF hP)).obj (K.X (-1)) ⟶
      (Sheaf.modulePullback
      (structureSheafCommRing F.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hF hP)).obj (K.X 0) :=
    (((Sheaf.modulePullback
      (structureSheafCommRing F.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hF hP)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).d (-1) 0
  have hcommD : e0.hom ≫ dK = dC ≫ e1.hom := by
    simpa only [dC, dK, Functor.mapHomologicalComplex_obj_d] using hcomm
  have hdC : dC = (Sheaf.modulePullback
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism t hM hP)).map (C.d (-1) 0) := by
    simp only [dC]
    rw [Functor.mapHomologicalComplex_obj_d]
  have hdK : dK = (Sheaf.modulePullback
      (structureSheafCommRing F.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hF hP)).map (K.d (-1) 0) := by
    simp only [dK]
    rw [Functor.mapHomologicalComplex_obj_d]
  have hCt : Nonempty (HomologicalComplex.double dC
      (by decide : (ComplexShape.up ℤ).Rel (-1) 0) ≅
        ((Sheaf.modulePullback
          (structureSheafCommRing M.toSchPseudofunctor)
          (structureSheafCommRing P.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism t hM hP)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj C) :=
    nonempty_iso_double_of_supported _ hCtz dC (Iso.refl _) (Iso.refl _) (by
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      exact hdC.symm)
  have hKp : Nonempty (HomologicalComplex.double dK
      (by decide : (ComplexShape.up ℤ).Rel (-1) 0) ≅
        ((Sheaf.modulePullback
          (structureSheafCommRing F.toSchPseudofunctor)
          (structureSheafCommRing P.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism p hF hP)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) :=
    nonempty_iso_double_of_supported _ hKpz dK (Iso.refl _) (Iso.refl _) (by
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      exact hdK.symm)
  let isoDouble := Stacks.HomologicalComplex.doubleIsoOfIso
    (by decide : (ComplexShape.up ℤ).Rel (-1) 0) (by decide)
    dC dK e0 e1 hcommD.symm
  let isoCK := hCt.some.symm ≪≫ isoDouble ≪≫ hKp.some
  refine ⟨ctIso ≪≫ ?_ ≪≫ ckIso.symm⟩
  exact (eqToIso (Functor.comp_obj _ _ C)).trans
    ((DerivedCategory.Q.mapIso isoCK).trans
      (eqToIso (Functor.comp_obj _ _ K)).symm)

end HodgeAtoms
