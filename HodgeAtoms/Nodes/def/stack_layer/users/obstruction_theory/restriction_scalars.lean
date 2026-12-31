module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

/-!
# Linearity of the chart-realization restriction maps

New-layer restatement (all schemes of a universe `u`, no base; algebraic spaces are TauCeti's
`AlgSpace`) of the old `chartRealizationRestrictionScalars` (stated there over `Spec ℂ` at
universe 0; nothing in it uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

private theorem chartRealizationRestrictionPreimageMap (X : AlgSpace.{u})
    (A B : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ)
    (f : A ⟶ B) :
    AlgSpace.ofScheme.map (AlgSpace.ofScheme.preimage
      (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom)) =
      B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom := by
  let h := AlgSpace.ofScheme.preimage
    (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom)
  simpa [h]

private theorem chartRealizationRestrictionChartMapHom (X : AlgSpace.{u})
    (A B : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ)
    (f : A ⟶ B) :
    (AlgSpace.ofScheme.map (AlgSpace.ofScheme.preimage
      (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom))).hom ≫ A.unop.chart.inv.hom =
      B.unop.chart.inv.hom ≫ (f.unop.hom.φ).hom := by
  have hφ := chartRealizationRestrictionPreimageMap X A B f
  have hcomp : A.unop.chart.hom.hom ≫ A.unop.chart.inv.hom = 𝟙 _ := by
    simpa using congrArg (fun k => k.hom) A.unop.chart.hom_inv_id
  have hh := congrArg (fun k => k.hom) hφ
  calc
    (AlgSpace.ofScheme.map (AlgSpace.ofScheme.preimage
      (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom))).hom ≫
        A.unop.chart.inv.hom =
        (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom).hom ≫
          A.unop.chart.inv.hom := by rw [hh]
    _ = B.unop.chart.inv.hom ≫ (f.unop.hom.φ).hom := by
      change ((B.unop.chart.inv.hom ≫ (f.unop.hom.φ).hom) ≫
        A.unop.chart.hom.hom) ≫ A.unop.chart.inv.hom = _
      rw [Category.assoc, hcomp]
      simp

/-- Pulling back along `h` the family `(representedGlobalSectionsEvaluation U).symm s`, which
sends `(T, y)` to `y^* s`, gives `(representedGlobalSectionsEvaluation V).symm (h.appTop s)`:
the inverse evaluation on `V` is applied to `h^* s`, not evaluation at `1_V` applied to `s`. -/
private theorem representedGlobalSectionsEvaluation_transport (U V : Scheme.{u})
    (h : V ⟶ U) (s : Γ(U, ⊤)) :
    globalFunctionsMap (yoneda.map h)
        ((representedGlobalSectionsEvaluation U).symm s) =
      (representedGlobalSectionsEvaluation V).symm (h.appTop s) := by
  let eU := representedGlobalSectionsEvaluation U
  let eV := representedGlobalSectionsEvaluation V
  apply Subtype.ext
  funext j
  rw [globalFunctionsMap_apply_val]
  change (j.val ≫ h).appTop s = j.val.appTop (h.appTop s)
  rw [Scheme.Hom.comp_appTop]
  rfl

private theorem representedGlobalSectionsEvaluation_map (U V : Scheme.{u}) (h : V ⟶ U)
    (t : globalFunctions (yoneda.obj U)) :
    h.appTop.hom ((representedGlobalSectionsEvaluation U) t) =
      representedGlobalSectionsEvaluation V (globalFunctionsMap (yoneda.map h) t) := by
  let eU := representedGlobalSectionsEvaluation U
  let eV := representedGlobalSectionsEvaluation V
  calc
    h.appTop.hom (eU t) = eV (eV.symm (h.appTop.hom (eU t))) := by
      rw [eV.apply_symm_apply]
    _ = eV (globalFunctionsMap (yoneda.map h) (eU.symm (eU t))) := by
      rw [← representedGlobalSectionsEvaluation_transport U V h (eU t)]
    _ = eV (globalFunctionsMap (yoneda.map h) t) := by
      exact congrArg (fun s => eV (globalFunctionsMap (yoneda.map h) s))
        (eU.symm_apply_apply t)

private theorem chartRealizationRestrictionBase (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (A B : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ)
    (f : A ⟶ B) :
    let gT : (ofAlgSpace X).toSchPseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let h : B.unop.U ⟶ A.unop.U :=
      AlgSpace.ofScheme.preimage (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom)
    h ≫ schemeChartToBase A.unop gT = schemeChartToBase B.unop gT := by
  let gT : (ofAlgSpace X).toSchPseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom g.hom
  let h : B.unop.U ⟶ A.unop.U :=
    AlgSpace.ofScheme.preimage (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom)
  exact chartRealizationRestrictionBaseCompatibility _ Z A B f gT

private theorem chartRealizationScalarCompat (X : AlgSpace.{u})
    (A B : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ)
    (f : A ⟶ B)
    (r : ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
      forget₂ CommRingCat RingCat).obj A) :
    let h : B.unop.U ⟶ A.unop.U :=
      AlgSpace.ofScheme.preimage (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom)
    let βA := (representedGlobalSectionsEvaluation A.unop.U).toRingHom.comp
      (globalFunctionsMap A.unop.chart.inv.hom)
    let βB := (representedGlobalSectionsEvaluation B.unop.U).toRingHom.comp
      (globalFunctionsMap B.unop.chart.inv.hom)
    (h.appTop).hom (βA r) =
      βB ((CommRingCat.Hom.hom
        ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor).map f)) r) := by
  let h : B.unop.U ⟶ A.unop.U :=
    AlgSpace.ofScheme.preimage (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom)
  have hchartY : yoneda.map h ≫ A.unop.chart.inv.hom =
      B.unop.chart.inv.hom ≫ (f.unop.hom.φ).hom := by
    change (AlgSpace.ofScheme.map h).hom ≫ A.unop.chart.inv.hom = _
    change (AlgSpace.ofScheme.map (AlgSpace.ofScheme.preimage
      (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom))).hom ≫
        A.unop.chart.inv.hom = _
    exact chartRealizationRestrictionChartMapHom X A B f
  let βA := (representedGlobalSectionsEvaluation A.unop.U).toRingHom.comp
    (globalFunctionsMap A.unop.chart.inv.hom)
  let βB := (representedGlobalSectionsEvaluation B.unop.U).toRingHom.comp
    (globalFunctionsMap B.unop.chart.inv.hom)
  let eA := representedGlobalSectionsEvaluation A.unop.U
  let eB := representedGlobalSectionsEvaluation B.unop.U
  have hEval :
      h.appTop.hom (βA r) =
        eB (globalFunctionsMap (yoneda.map h) (globalFunctionsMap A.unop.chart.inv.hom r)) := by
    change h.appTop.hom (eA (globalFunctionsMap A.unop.chart.inv.hom r)) = _
    exact representedGlobalSectionsEvaluation_map A.unop.U B.unop.U h
      (globalFunctionsMap A.unop.chart.inv.hom r)
  change h.appTop.hom (βA r) = βB ((CommRingCat.Hom.hom
      ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor).map f)) r)
  rw [hEval]
  dsimp only [βB]
  change eB (globalFunctionsMap (yoneda.map h) (globalFunctionsMap A.unop.chart.inv.hom r)) =
    eB (globalFunctionsMap B.unop.chart.inv.hom
      ((CommRingCat.Hom.hom
        ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor).map f)) r))
  apply congrArg eB
  change globalFunctionsMap (yoneda.map h) (globalFunctionsMap A.unop.chart.inv.hom r) =
    globalFunctionsMap B.unop.chart.inv.hom
      (globalFunctionsMap (f.unop.hom.φ).hom r)
  erw [globalFunctionsMap_comp_apply, globalFunctionsMap_comp_apply, hchartY]
  rfl

/-- The restriction map for a chart arrow `f : A ⟶ B` is semilinear along the ring map of the
chart-realization structure presheaf: it sends `r • m` to `f^* r • (restriction of m)`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.restriction_scalars"]
theorem chartRealizationRestrictionScalars (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (A B : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ)
    (f : A ⟶ B)
    (r : ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
      forget₂ CommRingCat RingCat).obj A)
    (m : chartRealizationFibre X Z g N hN A) :
    (chartRealizationRestriction X Z g N hN A B f).hom (r • m) =
      (((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
        forget₂ CommRingCat RingCat).map f r) •
        (chartRealizationRestriction X Z g N hN A B f).hom m := by
  let gT : (ofAlgSpace X).toSchPseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom g.hom
  let h : B.unop.U ⟶ A.unop.U :=
    AlgSpace.ofScheme.preimage (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom)
  let fA := schemeChartToBase A.unop gT
  let fB := schemeChartToBase B.unop gT
  have hbase : h ≫ fA = fB := by
    change (AlgSpace.ofScheme.preimage
      (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom)) ≫
        schemeChartToBase A.unop
          (HodgeAtoms.Stack.ofPresheafHom g.hom) =
      schemeChartToBase B.unop
        (HodgeAtoms.Stack.ofPresheafHom g.hom)
    exact chartRealizationRestrictionBase X Z g A B f
  let QA := (Scheme.Modules.pullback fA).obj N
  let SA := (Scheme.Modules.presheaf QA).obj (Opposite.op ⊤)
  let comparison : (Scheme.Modules.pullback h).obj QA ≅ (Scheme.Modules.pullback fB).obj N :=
    (Scheme.Modules.pullbackComp h fA).app N ≪≫
      (Scheme.Modules.pullbackCongr hbase).app N
  let adjunctionMap :=
    (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app QA ≫
      (Scheme.Modules.pushforward h).map comparison.hom
  have hsrc : r • m =
      ((representedGlobalSectionsEvaluation A.unop.U).toRingHom.comp
        (globalFunctionsMap A.unop.chart.inv.hom)) r • (show SA from m) := by
    dsimp only [chartRealizationFibre]
    exact ModuleCat.restrictScalars.smul_def _ _ _
  have hmap : (adjunctionMap.val.app (Opposite.op ⊤))
        (((representedGlobalSectionsEvaluation A.unop.U).toRingHom.comp
          (globalFunctionsMap A.unop.chart.inv.hom)) r • (show SA from m)) =
      ((representedGlobalSectionsEvaluation A.unop.U).toRingHom.comp
        (globalFunctionsMap A.unop.chart.inv.hom)) r •
        (adjunctionMap.val.app (Opposite.op ⊤) (show SA from m)) := by
    exact map_smul _ _ _
  let β := (representedGlobalSectionsEvaluation B.unop.U).toRingHom.comp
    (globalFunctionsMap B.unop.chart.inv.hom)
  have hscalar :
      RingCat.Hom.hom ((Scheme.Hom.toRingCatSheafHom h).hom.app (Opposite.op ⊤))
          (((representedGlobalSectionsEvaluation A.unop.U).toRingHom.comp
            (globalFunctionsMap A.unop.chart.inv.hom)) r) =
        β ((CommRingCat.Hom.hom
          ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor).map f)) r) := by
    change h.appTop.hom _ = _
    exact chartRealizationScalarCompat X A B f r
  change (ConcreteCategory.hom (adjunctionMap.val.app (Opposite.op ⊤))) (r • m) =
    ((CommRingCat.Hom.hom
      ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor).map f)) r) •
      (chartRealizationRestriction X Z g N hN A B f).hom m
  rw [hsrc, hmap]
  let α := ((representedGlobalSectionsEvaluation A.unop.U).toRingHom.comp
    (globalFunctionsMap A.unop.chart.inv.hom)) r
  let ρ := (CommRingCat.Hom.hom
    ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor).map f)) r
  have hpush : α • (show Γ((Scheme.Modules.pushforward h).obj
        ((Scheme.Modules.pullback fB).obj N), ⊤) from
        ConcreteCategory.hom (adjunctionMap.val.app (Opposite.op ⊤)) m) =
      (h.app ⊤).hom α • (show Γ((Scheme.Modules.pullback fB).obj N, h ⁻¹ᵁ ⊤) from
        ConcreteCategory.hom (adjunctionMap.val.app (Opposite.op ⊤)) m) :=
    TauCeti.AlgebraicGeometry.pushforward_obj_smul h
      ((Scheme.Modules.pullback fB).obj N) α
      (ConcreteCategory.hom (adjunctionMap.val.app (Opposite.op ⊤)) m)
  have hscalar' : (h.app ⊤).hom α = β ρ := by
    change RingCat.Hom.hom ((Scheme.Hom.toRingCatSheafHom h).hom.app (Opposite.op ⊤)) α = _
    exact hscalar
  have hscalarOpen : (h.app ⊤).hom α = h.preimage_top.symm ▸ β ρ := by
    cases h.preimage_top
    exact hscalar'
  change α • (show Γ((Scheme.Modules.pushforward h).obj
      ((Scheme.Modules.pullback fB).obj N), ⊤) from
      ConcreteCategory.hom (adjunctionMap.val.app (Opposite.op ⊤)) m) =
    ρ • (chartRealizationRestriction X Z g N hN A B f).hom m
  rw [hpush, hscalarOpen]
  change β ρ • (show Γ((Scheme.Modules.pullback fB).obj N, ⊤) from
      ConcreteCategory.hom (adjunctionMap.val.app (Opposite.op ⊤)) m) =
    ρ • (chartRealizationRestriction X Z g N hN A B f).hom m
  have hrestriction : (chartRealizationRestriction X Z g N hN A B f).hom m =
      (ConcreteCategory.hom (adjunctionMap.val.app (Opposite.op ⊤))) m := by
    simp only [chartRealizationRestriction, chartRealizationFibre, Scheme.Modules.presheaf,
      Scheme.Modules.pushforward, SheafOfModules.pushforward,
      PresheafOfModules.pushforward, PresheafOfModules.pushforward₀,
      PresheafOfModules.pushforward₀Obj, PresheafOfModules.restrictScalars,
      ModuleCat.restrictScalars]
    rfl
  rw [hrestriction]
  exact (ModuleCat.restrictScalars.smul_def _ _ _).symm

end HodgeAtoms.Stack
