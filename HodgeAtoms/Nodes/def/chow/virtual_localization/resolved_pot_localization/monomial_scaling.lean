module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.section_scalar
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_etale_global_sections.implementation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct.api

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

/-- Multiplication by the monomial of a character of the torus on a bundle on the product of the
torus with a stack. On the sections over a test it is multiplication by the value of the character
at the torus component of the test, and on the étale module it is the monomial multiplication. -/
theorem exists_monomialScaling {S : Scheme.{u}} {r : ℕ} (Y : StackOver S) (χ : Fin r → ℤ)
    (D : StackFiniteLocallyFreeModule
      (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Y).X) :
    let P := (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Y).X
    let M : DifferentialStackModules P :=
      (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
        (stackFiniteLocallyFree_toEtale D)
    ∃ mu : D.carrier ⟶ D.carrier,
      (∀ (x : P.toSchPseudofunctor.CoGrothendieck) (m : D.carrier.val.obj (op x)),
        mu.val.app (op x) m = gammaSmul' D
          (Scheme.Γ.map (show x.base ⟶ _ from x.fiber.fst.down.as).op (splitTorusMonomial S χ)) m) ∧
      (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
          (stackFiniteLocallyFree_toEtaleMap mu) =
        (λ_ M).inv ≫ (splitTorusMonomialMultiplication Y χ ▷ M) ≫ (λ_ M).hom := by
  intro P M
  change StackFiniteLocallyFreeModule P at D
  -- The monomial value at a test object.
  let rf : ∀ x : P.toSchPseudofunctor.CoGrothendieck, Γ(x.base, ⊤) :=
    fun x => (Scheme.Γ.map (show x.base ⟶ _ from x.fiber.fst.down.as).op)
      (splitTorusMonomial S χ)
  -- Compatibility of `rf` with morphisms of tests.
  have hrf : ∀ {x' x : P.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x),
      f.base.appTop.hom (rf x) = rf x' := by
    intro x' x f
    have h1 := groupSchemeActionProduct_fst_eq_of_hom f.fiber
    rw [groupSchemeActionProduct_map_fst] at h1
    change (Scheme.Γ.map f.base.op) ((Scheme.Γ.map (x.fiber.fst.down.as).op)
      (splitTorusMonomial S χ)) =
      (Scheme.Γ.map (x'.fiber.fst.down.as).op) (splitTorusMonomial S χ)
    have h1' : x'.fiber.fst.down.as = f.base ≫ x.fiber.fst.down.as := h1
    have hc : ∀ (a : x'.base ⟶ x.base),
        (Scheme.Γ.map a.op) ((Scheme.Γ.map (x.fiber.fst.down.as).op)
          (splitTorusMonomial S χ)) =
          (Scheme.Γ.map ((a ≫ x.fiber.fst.down.as).op)) (splitTorusMonomial S χ) := by
      intro a
      rw [op_comp, Functor.map_comp]
      rfl
    rw [hc f.base, ← h1']
  -- The endomorphism of the carrier given by `gammaSmul'` with `rf`.
  let mu : D.carrier ⟶ D.carrier :=
    ⟨{
      app := fun X =>
        ModuleCat.ofHom {
          toFun := fun m => gammaSmul' D (rf X.unop) m
          map_add' := fun m₁ m₂ => by
            rw [gammaSmul'_def, gammaSmul'_def, gammaSmul'_def, smul_add]
          map_smul' := fun r m => by
            rw [gammaSmul'_def, gammaSmul'_def]
            simp only [RingHom.id_apply]
            rw [smul_smul, smul_smul]
            exact congrArg (· • m) (mul_comm (rf (unop X)) r) }
      naturality := fun {X Yb} g => by
        ext m
        change gammaSmul' D (rf Yb.unop) (D.carrier.val.map g m) =
          D.carrier.val.map g (gammaSmul' D (rf X.unop) m)
        exact (carrier_map_gammaSmul_id D g.unop (rf X.unop) (rf Yb.unop) (hrf g.unop) m).symm }⟩
  -- General scalar lemma: tensoring with a unit endomorphism is scalar multiplication
  -- by its section, checked on the underlying presheaves via the forgetful tensorator.
  have hG : ∀ (a : SheafOfModules.unit
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)) ⟶
      SheafOfModules.unit
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))
    (W : (AlgebraicSpaceEtaleObject P.toSchPseudofunctor)ᵒᵖ) (m : M.val.obj W),
      (((λ_ M).inv ≫ (a ▷ M) ≫ (λ_ M).hom).val.app W) m =
        @HSMul.hSMul ((TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W) (M.val.obj W) _ _
          (((SheafOfModules.unit _).unitHomEquiv a).val W) m := by
    intro a W m
    letI : CommRing ((TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W) :=
      inferInstanceAs (CommRing
        ((structureSheafCommRing P.toSchPseudofunctor).obj.obj W))
    let σ : (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W :=
      ((SheafOfModules.unit _).unitHomEquiv a).val W
    have ha1 : a.val.app W
        (1 : (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W) = σ :=
      (SheafOfModules.unitHomEquiv_apply_coe _ a W).symm
    have hLUinv : ((λ_ M.val).inv.app W) m =
        (1 : (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W) ⊗ₜ[
          (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W] m := by
      change ((λ_ (M.val.obj W)).inv) m = _
      exact ModuleCat.MonoidalCategory.leftUnitor_inv_apply m
    have hLUhom : ∀ z : (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W,
        ((λ_ M.val).hom.app W) (z ⊗ₜ[
          (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W] m) = z • m := by
      intro z
      change ((λ_ (M.val.obj W)).hom) (z ⊗ₜ[
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W] m) = z • m
      exact ModuleCat.MonoidalCategory.leftUnitor_hom_apply z m
    have step1 : (Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing P.toSchPseudofunctor)))
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing P.toSchPseudofunctor))) M).app W
        ((1 : (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W) ⊗ₜ[
            (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W] m) =
        ((λ_ M).inv).val.app W m := by
      have h := Functor.LaxMonoidal.left_unitality_inv
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing P.toSchPseudofunctor))) M
      simp only [TauCeti.SheafOfModules.forget_ε, id_whiskerRight] at h
      have hc := congrFun (congrArg (fun φ => φ.app W) h) m
      change (Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor)))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor))) M).app W
          (((λ_ M.val).inv.app W) m) = ((λ_ M).inv).val.app W m at hc
      rw [hLUinv] at hc
      exact hc
    have step2 : ((a ▷ M).val.app W)
        ((Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor)))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor))) M).app W
          ((1 : (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W) ⊗ₜ[
              (TauCeti.SheafOfModules.ringCatSheaf
                (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W] m)) =
        (Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor)))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor))) M).app W
          (σ ⊗ₜ[
            (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W] m) := by
      have h := Functor.LaxMonoidal.μ_natural
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing P.toSchPseudofunctor))) a (𝟙 M)
      simp only [SheafOfModules.forget_map, SheafOfModules.id_val, tensorHom_id] at h
      have ht : ((a.val ⊗ₘ 𝟙 M.val).app W)
          ((1 : (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W) ⊗ₜ[
              (TauCeti.SheafOfModules.ringCatSheaf
                (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W] m) =
          σ ⊗ₜ[
            (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W] m := by
        show ((a.val.app W) ⊗ₘ (𝟙 (M.val.obj W)))
          ((1 : (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W) ⊗ₜ[
              (TauCeti.SheafOfModules.ringCatSheaf
                (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W] m) = _
        rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ha1]
        rfl
      have hc := congrFun (congrArg (fun φ => φ.app W) h)
        ((1 : (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W) ⊗ₜ[
            (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W] m)
      simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply] at hc
      exact ((congrArg (fun y => (Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor)))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor))) M).app W y) ht).symm.trans hc).symm
    have step3 : ((λ_ M).hom.val.app W)
        ((Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor)))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor))) M).app W
          (σ ⊗ₜ[
            (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W] m)) = σ • m := by
      have h := Functor.LaxMonoidal.left_unitality
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing P.toSchPseudofunctor))) M
      simp only [TauCeti.SheafOfModules.forget_ε, id_whiskerRight, Category.id_comp,
        SheafOfModules.forget_map] at h
      have hc := congrFun (congrArg (fun φ => φ.app W) h)
        (σ ⊗ₜ[
          (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing P.toSchPseudofunctor)).obj.obj W] m)
      simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply] at hc
      exact hc.symm.trans (hLUhom σ)
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]
    exact (congrArg ((λ_ M).hom.val.app W) (congrArg ((a ▷ M).val.app W) step1.symm)).trans
      ((congrArg ((λ_ M).hom.val.app W) step2).trans step3)
  refine ⟨mu, fun x m => rfl, ?_⟩
  obtain ⟨b, hbval, hbspec⟩ := splitTorusMonomialMultiplication_spec Y χ
  apply SheafOfModules.hom_ext
  ext W m
  obtain ⟨s, hs⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective D W).2 m
  let cW : globalFunctions W.unop.V.obj :=
    (show globalFunctions W.unop.V.obj from b.val (op W.unop))
  have hts : ∀ j, mu.val.app (op (etaleElemToCoGroth W.unop j)) (s.1 j) = (cW • s).1 j := by
    intro j
    change gammaSmul' D (rf (etaleElemToCoGroth W.unop j)) (s.1 j) =
      etaleGlobalEval W.unop j cW •
        (show D.carrier.val.obj (op (etaleElemToCoGroth W.unop j)) from (s.1 j))
    rw [gammaSmul'_def]
    congr 1
    exact (hbval W.unop j).symm
  have hL : ((SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
        (stackFiniteLocallyFree_toEtaleMap mu)).val.app W
        (stackFiniteLocallyFree_toEtaleSection D W s) =
      (((toSheafify (etaleTopology P.toSchPseudofunctor)
        (structurePresheaf P.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat)).app W).hom cW) •
        stackFiniteLocallyFree_toEtaleSection D W s := by
    change (stackFiniteLocallyFree_toEtaleMap mu).val.app W
        (stackFiniteLocallyFree_toEtaleSection D W s) = _
    rw [stackFiniteLocallyFree_toEtaleMap_section mu W s (cW • s) hts,
      stackFiniteLocallyFree_toEtaleSection_smul]
  have hcomp : ((structureSheafComparison P).hom.hom.app W)
        (((toSheafify (etaleTopology P.toSchPseudofunctor)
          (structurePresheaf P.toSchPseudofunctor)).app W) (b.val (op W.unop))) =
      (((toSheafify (etaleTopology P.toSchPseudofunctor)
        (structurePresheaf P.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat)).app W).hom cW) :=
by
    rw [structureSheafComparison_eq_gen]
    exact structureSheafComparison_gen_toSheafify P.toSchPseudofunctor W.unop (b.val (op W.unop))
  have hR : (((λ_ M).inv ≫ (splitTorusMonomialMultiplication Y χ ▷ M) ≫ (λ_ M).hom).val.app W)
        (stackFiniteLocallyFree_toEtaleSection D W s) =
      (((toSheafify (etaleTopology P.toSchPseudofunctor)
        (structurePresheaf P.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat)).app W).hom cW) •
        stackFiniteLocallyFree_toEtaleSection D W s := by
    rw [hG (splitTorusMonomialMultiplication Y χ) W _, hbspec W]
    change ((structureSheafComparison P).hom.hom.app W
        (((toSheafify (etaleTopology P.toSchPseudofunctor)
          (structurePresheaf P.toSchPseudofunctor)).app W) (b.val (op W.unop)))) •
        stackFiniteLocallyFree_toEtaleSection D W s = _
    rw [hcomp]
  rw [← hs]
  exact hL.trans hR.symm

end HodgeAtoms
