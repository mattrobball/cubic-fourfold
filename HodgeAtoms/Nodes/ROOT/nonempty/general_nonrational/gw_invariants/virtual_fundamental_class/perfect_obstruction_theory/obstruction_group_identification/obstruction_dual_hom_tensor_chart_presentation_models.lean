module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_transfer

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_affine_chart_local_generators
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

public import Mathlib.Algebra.Module.Projective

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Slice.RestrictionOfComplexes

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

set_option backward.isDefEq.respectTransparency false in
theorem affineSlice_bounded_model_iff
    (X : StackInGroupoids.{0}) (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
    (I : CochainComplex (SheafOfModules.{1} (structureSheaf X.toSchPseudofunctor)) ℤ) :
    let O := structureSheaf X.toSchPseudofunctor
    let A := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    let γ := structureSheafComparison X
    let C := ((SheafOfModules.restrictScalars.{1} γ.hom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I
    let L := ((SheafOfModules.overFunctor A U).mapHomologicalComplex (ComplexShape.up ℤ)).obj C
    let R := O.obj.obj (op U)
    let K := ((SheafOfModules.overFunctor O U).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
    (∃ (a b : ℤ) (E : CochainComplex (SheafOfModules.{1} (A.over U)) ℤ),
      (∀ n : ℤ, (n < a ∨ b < n) → IsZero (E.X n)) ∧
      (∀ n : ℤ, a ≤ n → n ≤ b → SheafOfModules.isFiniteLocallyFree (A.over U) (E.X n)) ∧
      Nonempty (DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj E)) ↔
      ∃ (E : CochainComplex (SheafOfModules.{1} (O.over U)) ℤ) (a b : ℤ),
        E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧
        (∀ n, (E.X n).IsQuasicoherent) ∧
        (∀ n, Module.Finite R ((E.X n).val.obj (op (Over.mk (𝟙 U))))) ∧
        (∀ n, Module.Projective R ((E.X n).val.obj (op (Over.mk (𝟙 U))))) ∧
        Nonempty (DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj E) := by
  intro O A γ C L R K
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  let e : A.over U ≅ O.over U :=
    ((etaleTopology X.toSchPseudofunctor).overPullback RingCat.{1} U).mapIso γ
  let F := SheafOfModules.restrictScalars.{1} e.hom
  let G := SheafOfModules.restrictScalars.{1} e.inv
  let Fc := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let Gc := G.mapHomologicalComplex (ComplexShape.up ℤ)
  obtain ⟨j⟩ := restrictScalars_Q_over γ U I
  constructor
  · rintro ⟨a, b, E, hz, hf, ⟨i⟩⟩
    have hM (n : ℤ) : SheafOfModules.isFiniteLocallyFree (A.over U) (E.X n) := by
      by_cases h : n < a ∨ b < n
      · exact isFiniteLocallyFree_of_isZero (hz n h)
      · exact hf n (by omega) (by omega)
    have hs (n : ℤ) :
        Module.Finite R (((Gc.obj E).X n).val.obj (op (Over.mk (𝟙 U)))) ∧
        Module.Projective R (((Gc.obj E).X n).val.obj (op (Over.mk (𝟙 U)))) := by
      let T := op (Over.mk (𝟙 U))
      let r := (((sheafToPresheaf _ _).mapIso e).app T).ringCatIsoToRingEquiv
      refine finiteProjective_of_semilinear_sections r
        (show (E.X n).val.obj T ≃+ (G.obj (E.X n)).val.obj T from AddEquiv.refl _) ?_
        (affineSlice_commRing_finiteProjective X hX U hU (E.X n) (hM n))
      intro x y
      change x • y = r.symm (r x) • y
      rw [r.symm_apply_apply]
    obtain ⟨k⟩ := restrictScalars_Q_iso e.symm (j ≪≫ i)
    obtain ⟨l⟩ := restrictScalars_Q_roundtrip e.symm K
    refine ⟨Gc.obj E, a, b, ?_, ?_, ?_, fun n => (hs n).1, fun n => (hs n).2,
      ⟨l.symm ≪≫ k⟩⟩
    · exact (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => G.map_isZero (hz n (.inl hn))
    · exact (CochainComplex.isStrictlyLE_iff _ _).mpr fun n hn => G.map_isZero (hz n (.inr hn))
    · intro n
      obtain ⟨q, hq⟩ := (restrictScalarsIso_isFiniteLocallyFree e.symm (E.X n) (hM n)).1.exists_isLocallyFreeData
      exact q.quasiCoherentData.isQuasicoherent
  · rintro ⟨E, a, b, ha, hb, hq, hf, hp, ⟨i⟩⟩
    obtain ⟨k⟩ := restrictScalars_Q_iso e i
    refine ⟨a, b, Fc.obj E, ?_, ?_, ⟨j.symm ≪≫ k⟩⟩
    · rintro n (hn|hn)
      · exact F.map_isZero ((CochainComplex.isStrictlyGE_iff E a).mp ha n hn)
      · exact F.map_isZero ((CochainComplex.isStrictlyLE_iff E b).mp hb n hn)
    · intro n _ _
      have hh := affineSlice_isFiniteLocallyFree_of_sections_finiteProjective X hX U hU
        (E.X n) (hq n) ⟨hf n, hp n⟩
      obtain ⟨q, hq', hfin⟩ := hh.exists_isFiniteLocallyFreeData
      exact restrictScalarsIso_isFiniteLocallyFree e (E.X n)
        ⟨q.isLocallyFree, q.isFinitePresentation⟩

end HodgeAtoms.Stack
