module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.dual_biprod_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.cone_terms
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.additive.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd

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

/-- For the biproduct obstruction theory data, the dual identifications of the biproduct module
with the degree -1 term of the new resolution are compatible with the differentials. -/
theorem exists_dualIsoEq'_of
    {k : Type} [Field k] {W B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hB : SmoothAlgebraicStackOfDimension B b)
    (q : StackOver.Hom W B) {t₁ t₀ : ℕ}
    (E : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hE : BehrendFantechiConeWitness hW hB q E t₁ t₀)
    (N : StackFiniteLocallyFreeModule W.X) (c : ℕ)
    (P : DifferentialStackModules W.X)
    (E' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (β : E'.resolution ≅
        E.resolution ⊞ (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P)
    (δ' : hE.M₀.carrier ⟶ (stackFiniteLocallyFree_biprod hE.M₁ N).carrier)
    (hδ'fst : δ' ≫ stackFiniteLocallyFree_biprod_fst hE.M₁ N = hE.δ)
    (hδ'snd : δ' ≫ stackFiniteLocallyFree_biprod_snd hE.M₁ N = 0)
    (c2 : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.dual) :
    ∃ (dualIso0' : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
          (stackFiniteLocallyFree_toEtale hE.M₀) ≅ (E'.resolution.X 0).dual)
      (dualIso1' : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_biprod hE.M₁ N)) ≅
          (E'.resolution.X (-1)).dual),
      (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ') ≫ dualIso1'.hom =
        dualIso0'.hom ≫ (MonoidalClosed.pre (E'.resolution.d (-1) 0)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing W.X.toSchPseudofunctor))) := by
  have hSd : ((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P).d
      (-1) 0 = 0 :=
    (isZero_zero _).eq_zero_of_tgt _
  let e0 : E'.resolution.X 0 ≅ E.resolution.X 0 :=
    asIso (β.hom.f 0) ≪≫ (HomologicalComplex.eval _ _ 0).mapBiprod _ _ ≪≫
      (isoBiprodZero (isZero_zero _)).symm
  let e1 : E'.resolution.X (-1) ≅ E.resolution.X (-1) ⊞ P :=
    asIso (β.hom.f (-1)) ≪≫ (HomologicalComplex.eval (DifferentialStackModules W.X) (ComplexShape.up ℤ) (-1)).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P) ≪≫
      biprod.mapIso (Iso.refl _) (Iso.refl _)
  have hSd : ((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P).d
      (-1) 0 = 0 :=
    (isZero_zero _).eq_zero_of_tgt _
  let dualIso0' : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
        (stackFiniteLocallyFree_toEtale hE.M₀) ≅ (E'.resolution.X 0).dual :=
    hE.dualIso₀ ≪≫ asIso ((MonoidalClosed.pre e0.hom).app (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor))))
  obtain ⟨eT2, heT2fst, heT2snd⟩ :
      ∃ e : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_biprod hE.M₁ N) ≅
          stackFiniteLocallyFree_toEtale hE.M₁ ⊞ stackFiniteLocallyFree_toEtale N,
        e.hom ≫ biprod.fst =
          stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_fst hE.M₁ N) ∧
        e.hom ≫ biprod.snd =
          stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_snd hE.M₁ N) := by
    obtain ⟨i, s, h1, h2, h3, h4⟩ := stackFiniteLocallyFree_biprod_splitting hE.M₁ N
    have hs0 : s ≫ stackFiniteLocallyFree_biprod_snd hE.M₁ N = 0 := by
      have h0 : (s ≫ stackFiniteLocallyFree_biprod_snd hE.M₁ N) ≫ i = 0 := by
        have h4' := congrArg (fun φ => s ≫ φ) h4
        simpa [← Category.assoc, h2] using h4'
      calc s ≫ stackFiniteLocallyFree_biprod_snd hE.M₁ N
          = (s ≫ stackFiniteLocallyFree_biprod_snd hE.M₁ N) ≫ i ≫
              stackFiniteLocallyFree_biprod_snd hE.M₁ N := by simp [Category.assoc, h1]
        _ = 0 := by rw [← Category.assoc, h0]; simp
    have hid : stackFiniteLocallyFree_biprod_fst hE.M₁ N ≫ s +
        stackFiniteLocallyFree_biprod_snd hE.M₁ N ≫ i =
        𝟙 (stackFiniteLocallyFree_biprod hE.M₁ N).carrier := by
      rw [add_comm]; exact h4
    refine ⟨{
          hom := biprod.lift
            (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_fst hE.M₁ N))
            (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_snd hE.M₁ N))
          inv := biprod.desc (stackFiniteLocallyFree_toEtaleMap s)
            (stackFiniteLocallyFree_toEtaleMap i)
          hom_inv_id := ?_
          inv_hom_id := ?_ }, biprod.lift_fst _ _, biprod.lift_snd _ _⟩
    · rw [biprod.lift_desc, ← stackFiniteLocallyFree_toEtaleMap_comp,
        ← stackFiniteLocallyFree_toEtaleMap_comp, ← stackFiniteLocallyFree_toEtaleMap_add, hid,
        stackFiniteLocallyFree_toEtaleMap_id]
    · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [← stackFiniteLocallyFree_toEtaleMap_comp, h1, h2, h3, hs0,
          stackFiniteLocallyFree_toEtaleMap_id, stackFiniteLocallyFree_toEtaleMap_zero]
  obtain ⟨DB, hDBfst, hDBsnd, hDBinl, hDBinr⟩ :=
    ihomBiprodDualIso (E.resolution.X (-1)) P
  let hFmap : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
        (stackFiniteLocallyFree_toEtale hE.M₁ ⊞ stackFiniteLocallyFree_toEtale N) ≅
      (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
          (stackFiniteLocallyFree_toEtale hE.M₁) ⊞
        (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
          (stackFiniteLocallyFree_toEtale N) := {
    hom := biprod.lift
      ((SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map biprod.fst)
      ((SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map biprod.snd)
    inv := biprod.desc
      ((SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map biprod.inl)
      ((SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map biprod.inr)
    hom_inv_id := by
      rw [biprod.lift_desc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
        biprod.total]
      simp
    inv_hom_id := by
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← Functor.map_comp] }
  let hΨ : (E.resolution.X (-1) ⊞ P).dual ≅ (E'.resolution.X (-1)).dual :=
    asIso ((MonoidalClosed.pre e1.hom).app
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing W.X.toSchPseudofunctor))))
  let dualIso1' : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_biprod hE.M₁ N)) ≅
        (E'.resolution.X (-1)).dual :=
    (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).mapIso eT2 ≪≫
      hFmap ≪≫ biprod.mapIso hE.dualIso₁ c2 ≪≫ DB.symm ≪≫ hΨ
  have hΨinv : hΨ.inv = (MonoidalClosed.pre e1.inv).app
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing W.X.toSchPseudofunctor))) := by
    show inv ((MonoidalClosed.pre e1.hom).app
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing W.X.toSchPseudofunctor)))) = _
    apply IsIso.inv_eq_of_hom_inv_id
    simp [← CategoryTheory.NatTrans.comp_app, ← MonoidalClosed.pre_map, e1.inv_hom_id]
  have hβinv0 : β.inv.f 0 ≫ β.hom.f 0 = 𝟙 ((E.resolution ⊞
      (CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P).X 0) := by
    have h := congrArg (fun φ => φ.f 0) β.inv_hom_id
    simpa [HomologicalComplex.comp_f] using h
  have e1inv : e1.inv = (biprod.mapIso (Iso.refl _) (Iso.refl _)).inv ≫
      ((HomologicalComplex.eval (DifferentialStackModules W.X) (ComplexShape.up ℤ) (-1)).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P)).inv ≫ inv (β.hom.f (-1)) := rfl
  have e0hom : e0.hom = β.hom.f 0 ≫
      ((HomologicalComplex.eval (DifferentialStackModules W.X) (ComplexShape.up ℤ) 0).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P)).hom ≫
      (isoBiprodZero (isZero_zero _)).symm.hom := rfl
  have hψfst : biprod.inl ≫ e1.inv ≫ E'.resolution.d (-1) 0 ≫ e0.hom =
      E.resolution.d (-1) 0 := by
    have step2 : biprod.inl ≫ e1.inv ≫ E'.resolution.d (-1) 0 ≫ e0.hom =
        E.resolution.d (-1) 0 ≫ biprod.inl ≫
          ((HomologicalComplex.eval (DifferentialStackModules W.X) (ComplexShape.up ℤ) 0).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P)).inv ≫ β.inv.f 0 ≫ e0.hom := by
      have h := congrArg (· ≫ e0.hom) (inl_inv_comp_d (β := β))
      rw [e1inv]
      simp only [Iso.trans_inv, asIso_inv, Category.assoc] at h ⊢
      exact h
    rw [step2, e0hom]
    rw [← Category.assoc (β.inv.f 0) (β.hom.f 0)
        (((HomologicalComplex.eval (DifferentialStackModules W.X) (ComplexShape.up ℤ) 0).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P)).hom ≫
          (isoBiprodZero (isZero_zero _)).symm.hom), hβinv0, Category.id_comp,
      ← Category.assoc
        ((HomologicalComplex.eval (DifferentialStackModules W.X) (ComplexShape.up ℤ) 0).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P)).inv
        ((HomologicalComplex.eval (DifferentialStackModules W.X) (ComplexShape.up ℤ) 0).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P)).hom
        (isoBiprodZero (isZero_zero _)).symm.hom, Iso.inv_hom_id, Category.id_comp,
      show (isoBiprodZero (isZero_zero _)).symm.hom = biprod.fst from rfl]
    exact (congrArg (E.resolution.d (-1) 0 ≫ ·) biprod.inl_fst).trans (Category.comp_id _)
  have hψsnd : biprod.inr ≫ e1.inv ≫ E'.resolution.d (-1) 0 ≫ e0.hom = 0 := by
    have step2 : biprod.inr ≫ e1.inv ≫ E'.resolution.d (-1) 0 ≫ e0.hom =
        ((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P).d (-1) 0 ≫
          biprod.inr ≫
          ((HomologicalComplex.eval (DifferentialStackModules W.X) (ComplexShape.up ℤ) 0).mapBiprod E.resolution ((CochainComplex.singleFunctor (DifferentialStackModules W.X) (-1)).obj P)).inv ≫ β.inv.f 0 ≫ e0.hom := by
      have h := congrArg (· ≫ e0.hom) (inr_inv_comp_d (β := β))
      rw [e1inv]
      simp only [Iso.trans_inv, asIso_inv, Category.assoc] at h ⊢
      exact h
    rw [step2, hSd]
    simp
  have dualIsoEq' : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ') ≫ dualIso1'.hom =
        dualIso0'.hom ≫ (MonoidalClosed.pre (E'.resolution.d (-1) 0)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing W.X.toSchPseudofunctor))) := by
    have hpre0 : ∀ {X Y : DifferentialStackModules W.X},
        (MonoidalClosed.pre (0 : X ⟶ Y)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing W.X.toSchPseudofunctor))) = 0 := by
      intro X Y
      apply MonoidalClosed.uncurry_injective
      simp [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq]
    have hpc : ∀ {X Y Z : DifferentialStackModules W.X} (f : X ⟶ Y) (g : Y ⟶ Z),
        (MonoidalClosed.pre g).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing W.X.toSchPseudofunctor))) ≫
          (MonoidalClosed.pre f).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing W.X.toSchPseudofunctor))) =
        (MonoidalClosed.pre (f ≫ g)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing W.X.toSchPseudofunctor))) := by
      intro X Y Z f g
      rw [MonoidalClosed.pre_map]
      rfl
    have hFmapfst : hFmap.hom ≫ biprod.fst =
        (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map biprod.fst :=
      biprod.lift_fst _ _
    have hFmapsnd : hFmap.hom ≫ biprod.snd =
        (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map biprod.snd :=
      biprod.lift_snd _ _
    have dualIso1'hom : dualIso1'.hom =
        (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map eT2.hom ≫
          hFmap.hom ≫ (biprod.mapIso hE.dualIso₁ c2).hom ≫ DB.symm.hom ≫ hΨ.hom := rfl
    have dualIso0'hom : dualIso0'.hom = hE.dualIso₀.hom ≫
        (MonoidalClosed.pre e0.hom).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing W.X.toSchPseudofunctor))) := rfl
    have key : ((SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ') ≫ dualIso1'.hom) ≫ hΨ.inv =
        (dualIso0'.hom ≫ (MonoidalClosed.pre (E'.resolution.d (-1) 0)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing W.X.toSchPseudofunctor)))) ≫ hΨ.inv := by
      refine (cancel_mono DB.hom).1 (biprod.hom_ext _ _ ?_ ?_)
      · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        calc (((SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map
              (stackFiniteLocallyFree_toEtaleMap δ') ≫ dualIso1'.hom) ≫ hΨ.inv) ≫ DB.hom ≫
            biprod.fst
            = (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map
                (stackFiniteLocallyFree_toEtaleMap hE.δ) ≫ hE.dualIso₁.hom := by
              simp only [dualIso1'hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
                Iso.inv_hom_id_assoc]
              have hA : hFmap.hom ≫ (biprod.mapIso hE.dualIso₁ c2).hom ≫ biprod.fst =
                  (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map biprod.fst ≫ hE.dualIso₁.hom :=
                (congrArg (hFmap.hom ≫ ·) (biprod.map_fst hE.dualIso₁.hom c2.hom)).trans
                  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hE.dualIso₁.hom) hFmapfst))
              refine (congrArg (fun x => (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map
                (stackFiniteLocallyFree_toEtaleMap δ') ≫ (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map eT2.hom ≫ x) hA).trans ?_
              rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, heT2fst,
                ← stackFiniteLocallyFree_toEtaleMap_comp, hδ'fst]
          _ = ((dualIso0'.hom ≫ (MonoidalClosed.pre (E'.resolution.d (-1) 0)).app
                (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
                  (structureSheafCommRing W.X.toSchPseudofunctor)))) ≫ hΨ.inv) ≫ DB.hom ≫
              biprod.fst := by
              rw [hE.dualIsoEq]
              simp only [hΨinv, Category.assoc, hDBfst, ← CategoryTheory.NatTrans.comp_app,
                ← MonoidalClosed.pre_map, dualIso0'hom]
              exact congrArg (hE.dualIso₀.hom ≫ ·) ((hpc _ _).trans (by rw [hψfst])).symm
      · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        calc (((SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map
              (stackFiniteLocallyFree_toEtaleMap δ') ≫ dualIso1'.hom) ≫ hΨ.inv) ≫ DB.hom ≫
            biprod.snd
            = 0 := by
              simp only [dualIso1'hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
                Iso.inv_hom_id_assoc]
              have hA : hFmap.hom ≫ (biprod.mapIso hE.dualIso₁ c2).hom ≫ biprod.snd =
                  (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map biprod.snd ≫ c2.hom :=
                (congrArg (hFmap.hom ≫ ·) (biprod.map_snd hE.dualIso₁.hom c2.hom)).trans
                  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c2.hom) hFmapsnd))
              refine (congrArg (fun x => (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map
                (stackFiniteLocallyFree_toEtaleMap δ') ≫ (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map eT2.hom ≫ x) hA).trans ?_
              rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, heT2snd,
                ← stackFiniteLocallyFree_toEtaleMap_comp, hδ'snd]
              rw [stackFiniteLocallyFree_toEtaleMap_zero, Functor.map_zero, Limits.zero_comp]
          _ = ((dualIso0'.hom ≫ (MonoidalClosed.pre (E'.resolution.d (-1) 0)).app
                (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
                  (structureSheafCommRing W.X.toSchPseudofunctor)))) ≫ hΨ.inv) ≫ DB.hom ≫
              biprod.snd := by
              simp only [hΨinv, Category.assoc, hDBsnd, ← CategoryTheory.NatTrans.comp_app,
                ← MonoidalClosed.pre_map, dualIso0'hom]
              exact ((congrArg (hE.dualIso₀.hom ≫ ·) ((hpc _ _).trans
                (by rw [hψsnd, hpre0]))).trans Limits.comp_zero).symm
    calc (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map
            (stackFiniteLocallyFree_toEtaleMap δ') ≫ dualIso1'.hom
        = (((SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map
            (stackFiniteLocallyFree_toEtaleMap δ') ≫ dualIso1'.hom) ≫ hΨ.inv) ≫ hΨ.hom := by
          simp
      _ = ((dualIso0'.hom ≫ (MonoidalClosed.pre (E'.resolution.d (-1) 0)).app
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing W.X.toSchPseudofunctor)))) ≫ hΨ.inv) ≫ hΨ.hom := by
          rw [key]
      _ = dualIso0'.hom ≫ (MonoidalClosed.pre (E'.resolution.d (-1) 0)).app
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing W.X.toSchPseudofunctor))) := by
          simp
  exact ⟨dualIso0', dualIso1', dualIsoEq'⟩

end HodgeAtoms
