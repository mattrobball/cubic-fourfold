module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_frames
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Biprod
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.homology_biprod_fst

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- The sum of the complex of an obstruction theory `E` with the dual of a bundle in degree `-1`,
with the arrow of `E` on the first summand and zero on the second, is an obstruction theory. -/
theorem exists_obstructionTheory_biprod
    {k : Type} [Field k] {W B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hB : SmoothAlgebraicStackOfDimension B b)
    (q : StackOver.Hom W B)
    (E : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (P : DifferentialStackModules W.X)
    (N : StackFiniteLocallyFreeModule W.X)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P) :
    ∃ (E' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
      (hp : E'.presentation = E.presentation)
      (β : E'.resolution ≅
        E.resolution ⊞ (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P)
      (α : DerivedCategory.Q.obj E'.resolution ≅
        DerivedCategory.Q.obj E.resolution ⊞ (dmDegreeZero P)⟦(1 : ℤ)⟧),
      α.hom ≫ biprod.fst = DerivedCategory.Q.map (β.hom ≫ biprod.fst) ∧
      E'.morphism = α.hom ≫ biprod.desc E.morphism 0 ≫
        eqToHom (congrArg (fun R => R.cotangentObject hW.1 hB.1) hp.symm) := by
  classical
  letI : HasPullbacks (AlgebraicSpaceEtaleObject W.X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks W.X.toSchPseudofunctor
  have hPflat : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor)) P := by
    obtain ⟨q0, hq0, hq0'⟩ :=
      stackFiniteLocallyFree_toEtale_finiteLocalFrames hW.1 (stackFiniteLocallyFree_dual N)
    haveI : q0.IsLocallyFreeData := hq0
    haveI : q0.IsFiniteType := hq0'
    have h0 : SheafOfModules.isFiniteLocallyFree (structureSheaf W.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) :=
      ⟨q0.isLocallyFree, q0.isFinitePresentation⟩
    have h1 := restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison W.X)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) h0
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso ε h1
  have hbiprodFLF : ∀ {M N' : DifferentialStackModules W.X},
      SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor)) M → SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor)) N' →
      SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor)) (M ⊞ N') := by
    intro M N' hM hN'
    haveI : M.IsLocallyFree := hM.1
    haveI : M.IsFinitePresentation := hM.2
    haveI : N'.IsLocallyFree := hN'.1
    haveI : N'.IsFinitePresentation := hN'.2
    exact ⟨inferInstance, inferInstance⟩
  have hboundGE : (E.resolution ⊞
      (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P).IsStrictlyGE
        (-1) := by
    haveI := E.boundedBelow
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    have h1 : IsZero (E.resolution.X i) :=
      E.resolution.isZero_of_isStrictlyGE (-1) i hi
    have h2 : IsZero (((CochainComplex.singleFunctor (DifferentialStackModules W.X)
        (-1)).obj P).X i) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
    exact (HomologicalComplex.biprodXIso E.resolution _ i).isZero_iff.mpr
      ((biprod_isZero_iff _ _).mpr ⟨h1, h2⟩)
  have hboundLE : (E.resolution ⊞
      (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P).IsStrictlyLE
        0 := by
    haveI := E.boundedAbove
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    have h1 : IsZero (E.resolution.X i) :=
      E.resolution.isZero_of_isStrictlyLE 0 i hi
    have h2 : IsZero (((CochainComplex.singleFunctor (DifferentialStackModules W.X)
        (-1)).obj P).X i) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
    exact (HomologicalComplex.biprodXIso E.resolution _ i).isZero_iff.mpr
      ((biprod_isZero_iff _ _).mpr ⟨h1, h2⟩)
  have hFLFminus : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor))
      ((E.resolution ⊞ (CochainComplex.singleFunctor (DifferentialStackModules W.X)
        (-1)).obj P).X (-1)) := by
    have hS : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor))
        (((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P).X (-1)) :=
      ObjectProperty.IsClosedUnderIsomorphisms.of_iso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) P).symm hPflat
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
      (HomologicalComplex.biprodXIso E.resolution _ (-1)).symm
      (hbiprodFLF E.finiteLocallyFreeMinusOne hS)
  have hFLFzero : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor))
      ((E.resolution ⊞ (CochainComplex.singleFunctor (DifferentialStackModules W.X)
        (-1)).obj P).X 0) := by
    have hz : IsZero (((CochainComplex.singleFunctor (DifferentialStackModules W.X)
        (-1)).obj P).X 0) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by norm_num)
    haveI : IsIso (biprod.fst : E.resolution.X 0 ⊞
        (((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P).X 0) ⟶
          E.resolution.X 0) :=
      ⟨⟨biprod.inl, by
        apply biprod.hom_ext
        · simp
        · simp [biprod.inl_snd, hz.eq_of_tgt biprod.snd (0 : _ ⟶ _)], biprod.inl_fst⟩⟩
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
      ((HomologicalComplex.biprodXIso E.resolution _ 0) ≪≫ asIso biprod.fst).symm
      E.finiteLocallyFreeZero
  have hS0 : IsZero ((DerivedCategory.homologyFunctor (DifferentialStackModules W.X) 0).obj
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (DifferentialStackModules W.X)
        (-1)).obj P))) := by
    have h1 : DerivedCategory.Q.obj ((CochainComplex.singleFunctor
        (DifferentialStackModules W.X) (-1)).obj P) ≅
        (DerivedCategory.singleFunctor (DifferentialStackModules W.X) (-1)).obj P :=
      eqToIso (DerivedCategory.Q_obj_single_obj _ _ _)
    exact ((DerivedCategory.homologyFunctor (DifferentialStackModules W.X) 0).mapIso
      h1).isZero_iff.mpr
      (DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor
        (DifferentialStackModules W.X) (-1)).obj P) (-1) 0 (by norm_num))
  have hisoFst0 : IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules W.X)
      0).map (DerivedCategory.Q.map (biprod.fst : E.resolution ⊞
        (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P ⟶
          E.resolution))) :=
    isIso_homologyFunctor_map_Q_map_biprod_fst_of_single E.resolution P
  have hiso0 : IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules W.X) 0).map
      (DerivedCategory.Q.map (biprod.fst : E.resolution ⊞
        (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P ⟶
          E.resolution) ≫ E.morphism)) := by
    rw [Functor.map_comp]
    exact IsIso.comp_isIso' hisoFst0 E.isoH0
  have hepiMinus1 : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules W.X)
      (-1)).map (DerivedCategory.Q.map (biprod.fst : E.resolution ⊞
        (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P ⟶
          E.resolution) ≫ E.morphism)) := by
    have hsplit : SplitEpi ((DerivedCategory.homologyFunctor
        (DifferentialStackModules W.X) (-1)).map (DerivedCategory.Q.map
          (biprod.fst : E.resolution ⊞
            (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P ⟶
              E.resolution))) :=
      ⟨(DerivedCategory.homologyFunctor (DifferentialStackModules W.X) (-1)).map
        (DerivedCategory.Q.map (biprod.inl : E.resolution ⟶ E.resolution ⊞
          (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P)), by
          simp [← Functor.map_comp, biprod.inl_fst]⟩
    rw [Functor.map_comp]
    exact epi_comp' hsplit.epi E.epiHMinus1
  have αS : DerivedCategory.Q.obj ((CochainComplex.singleFunctor
        (DifferentialStackModules W.X) (-1)).obj P) ≅ (dmDegreeZero P)⟦(1 : ℤ)⟧ :=
    (eqToIso (DerivedCategory.Q_obj_single_obj _ _ _)) ≪≫
      (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by norm_num)).symm.app P)
  have hmapdesc : biprod.map (𝟙 (DerivedCategory.Q.obj E.resolution)) αS.hom ≫
        biprod.desc E.morphism 0 =
      biprod.desc E.morphism (αS.hom ≫ 0) := by
    apply biprod.hom_ext' <;> simp
  have htotal : (biprod.fst : E.resolution ⊞
        (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P ⟶
          E.resolution) ≫ biprod.inl +
      (biprod.snd : E.resolution ⊞
        (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P ⟶
          ((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P)) ≫
        biprod.inr =
      𝟙 (E.resolution ⊞
        (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P) := by
    apply biprod.hom_ext' <;> simp
  let αQ : DerivedCategory.Q.obj (E.resolution ⊞
        (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P) ≅
      DerivedCategory.Q.obj E.resolution ⊞
        DerivedCategory.Q.obj ((CochainComplex.singleFunctor
          (DifferentialStackModules W.X) (-1)).obj P) :=
    { hom := biprod.lift (DerivedCategory.Q.map biprod.fst) (DerivedCategory.Q.map biprod.snd)
      inv := biprod.desc (DerivedCategory.Q.map biprod.inl) (DerivedCategory.Q.map biprod.inr)
      hom_inv_id := by
        rw [biprod.lift_desc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
          htotal]
        exact DerivedCategory.Q.map_id _
      inv_hom_id := by
        apply biprod.hom_ext <;> simp [Category.assoc, ← Functor.map_comp] }
  have hαQhom : αQ.hom = biprod.lift (DerivedCategory.Q.map biprod.fst)
      (DerivedCategory.Q.map biprod.snd) := rfl
  let E' : RelativePerfectObstructionTheory q.left hW.1 hB.1 :=
    { presentation := E.presentation
      resolution := E.resolution ⊞
        (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P
      boundedBelow := hboundGE
      boundedAbove := hboundLE
      finiteLocallyFreeMinusOne := hFLFminus
      finiteLocallyFreeZero := hFLFzero
      morphism := DerivedCategory.Q.map (biprod.fst : E.resolution ⊞
          (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P ⟶
            E.resolution) ≫ E.morphism
      isoH0 := hiso0
      epiHMinus1 := hepiMinus1 }
  refine ⟨E', rfl, Iso.refl _, αQ ≪≫ biprod.mapIso (Iso.refl _) αS, ?_, ?_⟩
  · simp [hαQhom]
  · have hmorph : (αQ ≪≫ biprod.mapIso (Iso.refl _) αS).hom ≫ biprod.desc E.morphism 0 =
        DerivedCategory.Q.map (biprod.fst : E.resolution ⊞
          (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P ⟶
            E.resolution) ≫ E.morphism := by
      rw [Iso.trans_hom, biprod.mapIso_hom, Iso.refl_hom, Category.assoc, hmapdesc, hαQhom,
        biprod.lift_desc]
      simp only [comp_zero, add_zero]
    have hE'mor : E'.morphism = DerivedCategory.Q.map (biprod.fst : E.resolution ⊞
        (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P ⟶
          E.resolution) ≫ E.morphism := rfl
    rw [hE'mor, ← Category.assoc]
    simp only [hmorph,
      show eqToHom (congrArg (fun R => R.cotangentObject hW.1 hB.1)
        (Eq.refl E.presentation).symm) = 𝟙 _ from rfl, Category.comp_id]
    exact hmorph.symm

end HodgeAtoms
