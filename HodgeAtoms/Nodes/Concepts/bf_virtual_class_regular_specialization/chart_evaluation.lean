module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A compatible family on a diagram with initial object is determined
freely by its value there. -/
theorem regularSpecialization_initialEval {C : Type*} [Category* C] {R : Type*} [Ring R]
    (F : C ⥤ ModuleCat.{0} R) (j : C) (hj : IsInitial j) :
    Function.Bijective (fun x : ModuleCat.sectionsSubmodule F => x.1 j) := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext i
    exact (x.2 (hj.to i)).symm.trans ((congrArg (fun t => F.map (hj.to i) t) h).trans (y.2 (hj.to i)))
  · intro y
    refine ⟨⟨fun i => F.map (hj.to i) y, ?_⟩, ?_⟩
    · intro i k f
      change F.map f (F.map (hj.to i) y) = F.map (hj.to k) y
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hj.hom_ext (hj.to i ≫ f) (hj.to k)]
    · change F.map (hj.to j) y = y
      rw [hj.hom_ext (hj.to j) (𝟙 j), F.map_id]
      rfl

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

set_option backward.isDefEq.respectTransparency false in
/-- On a scheme chart the structure sheaf has the ordinary ring of functions.
Its comparison to the sheaf of rings respects the original sections. -/
theorem regularSpecialization_chartRingEval (hX : IsDeligneMumford X)
    (c : RelativeConeEmbeddingChart p) :
    let Z := (normalSheafChartEtaleObject c).object
    let R := structureSheafCommRing X.toSchPseudofunctor
    ∃ k : R.obj.obj (op Z) ≃+* Γ(c.U, ⊤),
      ∀ r : R.obj.obj (op Z), (structureSheafComparison X).hom.hom.app (op Z) r =
        (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app (op Z)
            ((representedGlobalSectionsEvaluation c.U).symm (k r)) := by
  intro Z R
  have hr := structurePresheaf_isSheaf X
  have hc := Presheaf.isSheaf_of_isSheaf_comp (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor) (forget₂ CommRingCat RingCat) hr
  let ir := isoSheafify _ hr
  let ic := isoSheafify _ hc
  let e := representedGlobalSectionsEvaluation c.U
  refine ⟨((ic.app (op Z)).symm.commRingCatIsoToRingEquiv).trans e, fun r => ?_⟩
  rw [← isoSheafify_hom _ hr]
  apply (ConcreteCategory.bijective_of_isIso (ir.inv.app (op Z))).injective
  refine (structureSheafComparison_hom_inv_app_apply hX hr hc Z r).trans ?_
  exact (e.symm_apply_apply (ic.inv.app (op Z) r)).symm.trans
    (Iso.hom_inv_id_apply (ir.app (op Z)) _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the étale realization of a bundle at the identity point of
a scheme chart, compatibly with every marked section and scalar. -/
theorem regularSpecialization_chartSectionEval (hX : IsDeligneMumford X)
    (c : RelativeConeEmbeddingChart p) :
    let Z := (normalSheafChartEtaleObject c).object
    let R := structureSheafCommRing X.toSchPseudofunctor
    ∃ k : R.obj.obj (op Z) ≃+* Γ(c.U, ⊤),
      (∀ r : R.obj.obj (op Z), r =
        (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op Z)
            ((representedGlobalSectionsEvaluation c.U).symm (k r))) ∧
      ∀ L : StackFiniteLocallyFreeModule X,
      let M := (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale L)
      ∃ e : M.val.obj (op Z) ≃+ L.carrier.val.obj (op c.point),
        (∀ (r : R.obj.obj (op Z)) x, e (r • x) = k r • e x) ∧
        ∀ t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor L.carrier Z),
          e (stackFiniteLocallyFree_toEtaleSection L (op Z) t) =
            t.1 (Functor.elementsMk Z.V.obj (op c.U) (𝟙 c.U)) := by
  intro Z R
  obtain ⟨k, hk⟩ := regularSpecialization_chartRingEval hX c
  refine ⟨k, ?_, fun L => ?_⟩
  · intro r
    have hr := structurePresheaf_isSheaf X
    have hc := Presheaf.isSheaf_of_isSheaf_comp (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor) (forget₂ CommRingCat RingCat) hr
    let ir := isoSheafify _ hr
    let ic := isoSheafify _ hc
    have h := hk r
    rw [← isoSheafify_hom _ hr] at h
    rw [← isoSheafify_hom _ hc]
    apply (ConcreteCategory.bijective_of_isIso (ic.inv.app (op Z))).injective
    refine (structureSheafComparison_hom_inv_app_apply hX hr hc Z r).symm.trans ?_
    rw [h]
    exact (Iso.hom_inv_id_apply (ir.app (op Z)) _).trans
      (Iso.hom_inv_id_apply (ic.app (op Z)) _).symm
  intro M
  let F := etaleSectionsFunctor L.carrier Z
  let j := Functor.elementsMk Z.V.obj (op c.U) (𝟙 c.U)
  let a : ModuleCat.sectionsSubmodule F ≃+ M.val.obj (op Z) :=
    AddEquiv.ofBijective (AddMonoidHom.mk' (stackFiniteLocallyFree_toEtaleSection L (op Z))
      (stackFiniteLocallyFree_toEtaleSection_add L (op Z)))
      (stackFiniteLocallyFree_toEtaleSection_bijective L (op Z))
  let b : ModuleCat.sectionsSubmodule F ≃+ L.carrier.val.obj (op c.point) :=
    AddEquiv.ofBijective (AddMonoidHom.mk' (fun t => t.1 j) (fun _ _ => rfl))
      (regularSpecialization_initialEval F j (Functor.Elements.isInitialYonedaObj c.U))
  refine ⟨a.symm.trans b, ?_, fun t => congrArg b (a.symm_apply_apply t)⟩
  intro r x
  obtain ⟨t, rfl⟩ := a.surjective x
  let s := (representedGlobalSectionsEvaluation c.U).symm (k r)
  have h : a (s • t) = r • a t := by
    rw [show r • a t = (structureSheafComparison X).hom.hom.app (op Z) r •
      (show (stackFiniteLocallyFree_toEtale L).val.obj (op Z) from a t) from rfl, hk]
    exact stackFiniteLocallyFree_toEtaleSection_smul L (op Z) s t
  rw [← h, AddEquiv.trans_apply, AddEquiv.trans_apply, a.symm_apply_apply, a.symm_apply_apply]
  exact congrArg (fun z : Γ(c.U, ⊤) => z • b t)
    ((representedGlobalSectionsEvaluation c.U).apply_symm_apply (k r))

end HodgeAtoms.Stack
