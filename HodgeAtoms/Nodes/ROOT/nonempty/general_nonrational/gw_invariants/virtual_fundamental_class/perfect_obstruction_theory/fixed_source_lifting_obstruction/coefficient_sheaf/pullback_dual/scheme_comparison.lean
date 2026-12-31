module

public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
import TauCeti.AlgebraicGeometry.Modules.Dual
import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections

/-!
# The scheme dual comparison and evaluation on scheme charts

Step 1 of the proof of `quasiCoherentPullback_dualComparison` (node
`fixed_source_pullback_dual_comparison`): the chart ring isomorphism and its naturality,
and the canonical comparison between the pullback of a finite locally free dual and the
dual of the pullback, on schemes, with the evaluation morphism it induces on global
sections.
-/

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
  AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject
  (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)

/-- The ring isomorphism from the global functions of the functor of points of the chart
scheme of an object of the small étale site to the global functions of the chart scheme,
induced by the stored chart isomorphism. -/
def schemeChartRingEquiv (X : AlgSpace.{u}) (U : Charts X) :
    globalFunctions U.object.V.obj ≃+* Γ(U.U, ⊤) :=
  HodgeAtoms.Stack.globalFunctionsEquivOfIso
    { hom := U.chart.hom.hom
      inv := U.chart.inv.hom
      hom_inv_id := by
        have h0 := congrArg (fun k => k.hom) U.chart.hom_inv_id
        simp only [ObjectProperty.FullSubcategory.comp_hom,
          ObjectProperty.FullSubcategory.id_hom] at h0
        exact h0
      inv_hom_id := by
        have h0 := congrArg (fun k => k.hom) U.chart.inv_hom_id
        simp only [ObjectProperty.FullSubcategory.comp_hom,
          ObjectProperty.FullSubcategory.id_hom] at h0
        exact h0 }

theorem schemeChartRingEquiv_apply (X : AlgSpace.{u}) (U : Charts X)
    (r : globalFunctions U.object.V.obj) :
    schemeChartRingEquiv X U r =
      representedGlobalSectionsEvaluation U.U (globalFunctionsMap U.chart.inv.hom r) :=
  globalFunctionsEquivOfIso_apply _ r

/-- Pulling evaluation of global sections back along a scheme morphism computes the map on
global functions: the two sides agree once both are evaluated at the identity point. -/
theorem representedGlobalSectionsEvaluation_map (U V : Scheme.{u}) (h : V ⟶ U)
    (t : globalFunctions (yoneda.obj U)) :
    h.appTop.hom ((representedGlobalSectionsEvaluation U) t) =
      representedGlobalSectionsEvaluation V (globalFunctionsMap (yoneda.map h) t) := by
  let eU := representedGlobalSectionsEvaluation U
  let eV := representedGlobalSectionsEvaluation V
  have htransport (U' V' : Scheme.{u}) (h' : V' ⟶ U') (s : Γ(U', ⊤)) :
      globalFunctionsMap (yoneda.map h') ((representedGlobalSectionsEvaluation U').symm s) =
        (representedGlobalSectionsEvaluation V').symm (h'.appTop s) := by
    apply Subtype.ext
    funext j
    rw [globalFunctionsMap_apply_val]
    change (j.val ≫ h').appTop s = j.val.appTop (h'.appTop s)
    rw [Scheme.Hom.comp_appTop]
    rfl
  calc
    h.appTop.hom (eU t) = eV (eV.symm (h.appTop.hom (eU t))) := by
      rw [RingEquiv.apply_symm_apply]
    _ = eV (globalFunctionsMap (yoneda.map h) (eU.symm (eU t))) := by
      rw [← htransport U V h (eU t)]
    _ = eV (globalFunctionsMap (yoneda.map h) t) := by
      exact congrArg (fun s => eV (globalFunctionsMap (yoneda.map h) s))
        (RingEquiv.symm_apply_apply eU t)

/-- The chart-ring equivalence is natural along chart arrows: pullback of global functions along
the induced morphism of chart schemes agrees with the restriction of the chart-realization
structure ring presheaf, transported along the chart isomorphisms. -/
theorem schemeChartRingEquiv_naturality (X : AlgSpace.{u})
    {A B : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ}
    (f : A ⟶ B)
    (r : globalFunctions A.unop.object.V.obj) :
    let h : B.unop.U ⟶ A.unop.U :=
      AlgSpace.ofScheme.preimage (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom)
    h.appTop.hom (schemeChartRingEquiv X A.unop r) =
      schemeChartRingEquiv X B.unop
        ((CommRingCat.Hom.hom ((chartRealizationStructureRingPresheaf
          (ofAlgSpace X).toSchPseudofunctor).map f)) r) := by
  let h : B.unop.U ⟶ A.unop.U :=
    AlgSpace.ofScheme.preimage (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom)
  have hchartY : yoneda.map h ≫ A.unop.chart.inv.hom =
      B.unop.chart.inv.hom ≫ (f.unop.hom.φ).hom := by
    change (AlgSpace.ofScheme.map h).hom ≫ A.unop.chart.inv.hom = _
    have hφ : AlgSpace.ofScheme.map (AlgSpace.ofScheme.preimage
        (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom)) =
        B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom :=
      AlgSpace.ofScheme.map_preimage _
    have hcomp : A.unop.chart.hom.hom ≫ A.unop.chart.inv.hom =
        𝟙 (A.unop.object.V.obj) := by
      rw [← ObjectProperty.FullSubcategory.id_hom]
      exact congrArg InducedCategory.Hom.hom A.unop.chart.hom_inv_id
    have hh := congrArg (fun k => k.hom) hφ
    calc (AlgSpace.ofScheme.map h).hom ≫ A.unop.chart.inv.hom
        = (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom).hom ≫
          A.unop.chart.inv.hom := by rw [hh]
      _ = B.unop.chart.inv.hom ≫ (f.unop.hom.φ).hom := by
        change ((B.unop.chart.inv.hom ≫ (f.unop.hom.φ).hom) ≫
          A.unop.chart.hom.hom) ≫ A.unop.chart.inv.hom = _
        rw [Category.assoc, hcomp]
        simp
  have hEval : h.appTop.hom
        ((representedGlobalSectionsEvaluation A.unop.U)
          (globalFunctionsMap A.unop.chart.inv.hom r)) =
      (representedGlobalSectionsEvaluation B.unop.U)
        (globalFunctionsMap (yoneda.map h)
          (globalFunctionsMap A.unop.chart.inv.hom r)) :=
    representedGlobalSectionsEvaluation_map A.unop.U B.unop.U h
      (globalFunctionsMap A.unop.chart.inv.hom r)
  have key : globalFunctionsMap (yoneda.map h) (globalFunctionsMap A.unop.chart.inv.hom r) =
      globalFunctionsMap B.unop.chart.inv.hom
        (globalFunctionsMap (f.unop.hom.φ).hom r) := by
    exact (globalFunctionsMap_comp_apply _ _ r).trans
      ((congrArg (fun g => globalFunctionsMap g r) hchartY).trans
        (globalFunctionsMap_comp_apply _ _ r).symm)
  have hA := schemeChartRingEquiv_apply X A.unop r
  have hB := schemeChartRingEquiv_apply X B.unop
    ((CommRingCat.Hom.hom ((chartRealizationStructureRingPresheaf
      (ofAlgSpace X).toSchPseudofunctor).map f)) r)
  calc h.appTop.hom (schemeChartRingEquiv X A.unop r)
      = h.appTop.hom ((representedGlobalSectionsEvaluation A.unop.U)
          (globalFunctionsMap A.unop.chart.inv.hom r)) := congrArg _ hA
    _ = (representedGlobalSectionsEvaluation B.unop.U)
          (globalFunctionsMap (yoneda.map h) (globalFunctionsMap A.unop.chart.inv.hom r)) := hEval
    _ = (representedGlobalSectionsEvaluation B.unop.U)
          (globalFunctionsMap B.unop.chart.inv.hom
            (globalFunctionsMap (f.unop.hom.φ).hom r)) := congrArg _ key
    _ = schemeChartRingEquiv X B.unop ((CommRingCat.Hom.hom
          ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor).map f)) r) :=
        hB.symm

/-- The canonical comparison between the pulled-back dual module and the dual of the pulled-back
module, evaluated at the unit, as a morphism of scheme modules. -/
def schemeDualComparison {U Y : Scheme.{u}} (gU : U ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) :
    (Scheme.Modules.pullback gU).obj E.dual.obj ⟶
      (ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules) :=
  ((Scheme.Modules.pullback gU).ihomComparison E.obj).app (𝟙_ Y.Modules) ≫
    (ihom ((Scheme.Modules.pullback gU).obj E.obj)).map
      (Scheme.Modules.pullbackObjUnitIso gU).hom

/-- The morphism out of the pulled-back module that evaluates a global section of the pulled-back
dual against a global section of the pulled-back module, via the canonical comparison. -/
def schemeDualEvalHom {U Y : Scheme.{u}} (gU : U ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y)
    (s : Γ((Scheme.Modules.pullback gU).obj E.dual.obj, ⊤)) :
    (Scheme.Modules.pullback gU).obj E.obj ⟶ 𝟙_ U.Modules :=
  let EU := (Scheme.Modules.pullback gU).obj E.obj
  let t := (Scheme.Modules.unitHomEquivTop ((ihom EU).obj (𝟙_ U.Modules))).symm
    ((schemeDualComparison gU E).app ⊤ s)
  (ρ_ EU).inv ≫ EU ◁ t ≫ (ihom.ev EU).app (𝟙_ U.Modules)

/-- The canonical comparison of the pulled-back dual with the dual of the pullback is an
isomorphism: it is the internal-Hom base-change comparison at the structure sheaf, and the
pulled-back dual is identified with the dual of the pullback by `pullbackDualIso`. -/
theorem isIso_schemeDualComparison {U Y : Scheme.{u}} (gU : U ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) :
    IsIso (schemeDualComparison gU E) := by
  have h := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom gU E
  have hIso : IsIso (FiniteLocallyFreeSheaf.pullbackDualIso gU E).hom.hom :=
    (ObjectProperty.isIso_hom_iff _).mpr inferInstance
  rw [h] at hIso
  have h1 : IsIso (((Scheme.Modules.pullback gU).ihomComparison E.obj).app (𝟙_ Y.Modules) ≫
      (ihom ((Scheme.Modules.pullback gU).obj E.obj)).map
        (Scheme.Modules.pullbackObjUnitIso gU).hom ≫
      eqToHom (congrArg (fun M : U.Modules ↦ (ihom M).obj (𝟙_ U.Modules))
        (FiniteLocallyFreeSheaf.pullback_obj_obj gU E).symm)) :=
    (isIso_comp_left_iff _ _).mp hIso
  have h2 : ((Scheme.Modules.pullback gU).ihomComparison E.obj).app (𝟙_ Y.Modules) ≫
      (ihom ((Scheme.Modules.pullback gU).obj E.obj)).map
        (Scheme.Modules.pullbackObjUnitIso gU).hom ≫
      eqToHom (congrArg (fun M : U.Modules ↦ (ihom M).obj (𝟙_ U.Modules))
        (FiniteLocallyFreeSheaf.pullback_obj_obj gU E).symm) ≫
      inv (eqToHom (congrArg (fun M : U.Modules ↦ (ihom M).obj (𝟙_ U.Modules))
        (FiniteLocallyFreeSheaf.pullback_obj_obj gU E).symm)) =
      ((Scheme.Modules.pullback gU).ihomComparison E.obj).app (𝟙_ Y.Modules) ≫
      (ihom ((Scheme.Modules.pullback gU).obj E.obj)).map
        (Scheme.Modules.pullbackObjUnitIso gU).hom := by
    rw [IsIso.hom_inv_id, Category.comp_id]
  have h3 : IsIso (((Scheme.Modules.pullback gU).ihomComparison E.obj).app (𝟙_ Y.Modules) ≫
      (ihom ((Scheme.Modules.pullback gU).obj E.obj)).map
        (Scheme.Modules.pullbackObjUnitIso gU).hom) := by
    rw [← h2]
    exact inferInstance
  exact h3

end HodgeAtoms.Stack
