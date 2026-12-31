module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_chart_eval
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_evaluation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false

/-- On a Cartesian chart the image of a compatible dual family under a module map
to the conormal is linear in its value at the representing point. -/
theorem exists_dual_chart_linear {P Z : StackInGroupoids.{u}} {j : StackInGroupoids.Hom P Z}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z}
    (c : RelativeDifferentialChart (f := j) (hX := hP) (hY := hZ))
    [AlgebraicGeometry.IsClosedImmersion c.schemeMap]
    (M : StackFiniteLocallyFreeModule P)
    (q : (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual M)) ⟶ dmConormalModule j hZ hP)
    (R : (dmConormalModule j hZ hP).val.obj (op c.source.object) → Γ(c.schemeMap.conormal.obj, ⊤))
    (hadd : ∀ x y, R (x + y) = R x + R y)
    (hsmul : ∀ (a : Γ(c.source.U, ⊤)) x, R (dmChartFunction c.source a • x) = a • R x) :
    let A := c.source
    let j₀ := Functor.elementsMk A.object.V.obj (op A.U) (A.chart.inv.hom.app (op A.U) (𝟙 A.U))
    let D := stackFiniteLocallyFree_dual M
    ∃ L : Γ((M.pullback (etaleElemToCoGroth A.object j₀)).dual.obj, ⊤) →ₗ[Γ(A.U, ⊤)]
        Γ(c.schemeMap.conormal.obj, ⊤),
      ∀ s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier A.object),
        L (s.1 j₀) = R (q.val.app (op A.object) (stackFiniteLocallyFree_toEtaleSection D (op A.object) s)) := by
  intro A j₀ D
  let E := (M.pullback (etaleElemToCoGroth A.object j₀)).dual.obj
  let S := ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier A.object)
  let ev : S → Γ(E, ⊤) := fun s => s.1 j₀
  have hinj : Function.Injective ev := by
    intro s t h
    apply Subtype.ext
    funext k
    let g : j₀ ⟶ k :=
      ⟨(A.chart.hom.hom.app k.1 k.2 : k.1.unop ⟶ A.U).op, by
        let f : k.1.unop ⟶ A.U := A.chart.hom.hom.app k.1 k.2
        have hn := congrArg (fun m => m (𝟙 A.U)) (A.chart.inv.hom.naturality f.op)
        have hid : A.chart.inv.hom.app k.1 (A.chart.hom.hom.app k.1 k.2) = k.2 :=
          congrArg (fun η => η.hom.app k.1 k.2) A.chart.hom_inv_id
        exact hn.symm.trans ((congrArg (A.chart.inv.hom.app k.1) (Category.comp_id f)).trans hid)⟩
    exact (s.2 g).symm.trans ((congrArg ((etaleSectionsFunctor D.carrier A.object).map g) h).trans (t.2 g))
  choose lift hlift using fun z : Γ(E, ⊤) => dual_chart_family D A z
  let Q := fun s : S => R (q.val.app (op A.object) (stackFiniteLocallyFree_toEtaleSection D (op A.object) s))
  let L := fun z => Q (lift z)
  have key (s : S) : L (ev s) = Q s := congrArg Q (hinj (hlift (ev s)))
  refine ⟨{ toFun := L, map_add' := ?_, map_smul' := ?_ }, key⟩
  · intro x y
    have h : ev (lift x + lift y) = x + y :=
      congrArg₂ (fun a b : Γ(E, ⊤) => a + b) (hlift x) (hlift y)
    change L (x + y) = Q (lift x) + Q (lift y)
    rw [← h, key]
    dsimp only [Q]
    rw [stackFiniteLocallyFree_toEtaleSection_add, map_add, hadd]
  · intro a x
    let r := globalFunctionsMap A.chart.hom.hom ((representedGlobalSectionsEvaluation A.U).symm a)
    have hr : etaleGlobalEval A.object j₀ r = a := by
      trans representedGlobalSectionsEvaluation A.U (globalFunctionsMap A.chart.inv.hom r)
      · rw [representedGlobalSectionsEvaluation_apply, globalFunctionsMap_apply_val]
        rfl
      dsimp only [r]
      rw [globalFunctionsMap_comp_apply, show A.chart.inv.hom ≫ A.chart.hom.hom = 𝟙 _ from
        congrArg (fun φ => φ.hom) A.chart.inv_hom_id, globalFunctionsMap_id_apply,
        RingEquiv.apply_symm_apply]
    have h : ev (r • lift x) = a • x :=
      congrArg₂ (fun (b : Γ(A.U, ⊤)) (z : Γ(E, ⊤)) => b • z) hr (hlift x)
    change L (a • x) = a • Q (lift x)
    rw [← h, key]
    dsimp only [Q]
    rw [← hsmul, ← map_smul]
    refine congrArg R (congrArg (q.val.app (op A.object)) ?_)
    rw [stackFiniteLocallyFree_toEtaleSection_smul]
    have hcomp := structureSheafComparison_gen_toSheafify P.toSchPseudofunctor A.object r
    rw [← structureSheafComparison_eq_gen, ← dmChartFunction_def A a] at hcomp
    exact congrArg (fun b : (structureSheaf P.toSchPseudofunctor).obj.obj (op A.object) =>
      b • stackFiniteLocallyFree_toEtaleSection D (op A.object) (lift x)) hcomp.symm

end HodgeAtoms
