module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_opens
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_identity_d
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_open_d
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_open_transport
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice.api
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory


set_option backward.isDefEq.respectTransparency false in
/-- Transfer identifications that agree on differentials across the site isomorphisms
for the open subschemes of the identity chart. -/
theorem identityChart_linearSections_d {W B : Scheme.{u}} (p : W ⟶ B)
    (M : W.Modules) (d : ∀ U : W.Opens, Γ(W, U) → Γ(M, U)) :
    let D := sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap p)
      (schemeStack_isDeligneMumford B) (schemeStack_isDeligneMumford W)).structureMap
    let E := D.1
    let src := (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))
    let T : W.Opens → InducedCategory
      (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object) :=
      fun U => (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk U.ι)
    let a (U : W.Opens) (r : Γ(W, U)) := (representedGlobalSectionsEvaluation U.toScheme).symm
      (W.restrictFunctorΓ.inv.app (op U) r)
    ∀ (F : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf src.object.V⟩)
      (e : (relativeChartRestriction src.object).obj E ≅ F)
      (φ : ∀ U : W.Opens, Γ(M, U) ≃+ F.val.obj (op (T U))),
    (∀ {U V : W.Opens} (i : U ⟶ V) (fT : T U ⟶ T V) (s : Γ(M, V)),
      F.val.map fT.op (φ V s) = φ U (M.presheaf.map i.op s)) →
    (∀ U (r : Γ(W, U)) (s : Γ(M, U)),
      let b : (chartRealizationStructureRingPresheaf
        (ofAlgSpace src.object.V).toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat).obj
        (op (T U)) := a U r
      φ U (r • s) = b • φ U s) →
    (∀ U (r : Γ(W, U)),
      let A := (relativeChartSiteFunctor src.object).obj (T U)
      e.hom.val.app (op (T U)) (D.2.d (X := op A)
        ((toSheafify _ (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
          (op A) (a U r))) = φ U (d U r)) →
    ∃ k : ∀ U : W.Opens, Γ(M, U) ≃+ E.val.obj (op ((opensEtaleObjects W).obj U)),
      (∀ (U : W.Opens) (r : Γ(W, U)),
        k U (d U r) =
          D.2.d (X := op ((opensEtaleObjects W).obj U))
            ((toSheafify _ (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
              (op ((opensEtaleObjects W).obj U))
              ((representedGlobalSectionsEvaluation U.toScheme).symm
                (W.restrictFunctorΓ.inv.app (op U) r)))) ∧
      (∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(M, V)),
        E.val.map ((opensEtaleObjects W).map i).op (k V s) = k U (M.presheaf.map i.op s)) ∧
      (∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(M, U)),
      k U (r • s) =
        (show (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)).obj.obj
            (op ((opensEtaleObjects W).obj U)) from
          (toSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
            (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
              (op ((opensEtaleObjects W).obj U))
            ((representedGlobalSectionsEvaluation U.toScheme).symm
              (W.restrictFunctorΓ.inv.app (op U) r))) • k U s) := by
  intro D E src T a F e φ hres hmul hd
  refine (identityChart_sites W).elim ?_
  intro j hjall
  as_aux_lemma =>
  obtain ⟨hj, hjres⟩ := hjall
  have hs : ∀ U (r : Γ(W, U)), globalFunctionsMap (j U).inv.φ.hom (a U r) = a U r := by
    intro U r
    rw [hj U]
    exact globalFunctionsMap_id_apply _
  refine (identityChart_linearSections_spec W M src.object T E
    e j hjres φ hres a hmul hs).elim ?_
  intro k hkk
  as_aux_lemma =>
  obtain ⟨hk, hkr, hks⟩ := hkk
  refine ⟨k, ?_, hkr, hks⟩
  intro U r
  as_aux_lemma =>
  let A := (relativeChartSiteFunctor src.object).obj (T U)
  let x := D.2.d (X := op A)
    ((toSheafify _ (structurePresheaf (schemeStack W).toSchPseudofunctor)).app (op A) (a U r))
  have hx := hd U r
  refine (hk U _).trans ?_
  have hy : e.inv.val.app (op (T U)) (φ U (d U r)) = x := by
    refine (congrArg (e.inv.val.app (op (T U))) hx.symm).trans ?_
    exact congrArg (fun f => f.val.app (op (T U)) x) e.hom_inv_id
  refine (congrArg (E.val.map (j U).inv.op) hy).trans ?_
  exact identityChart_transport_d (schemeStackMap p) (schemeStack_isDeligneMumford W)
    (schemeStack_isDeligneMumford B) (j U).inv (a U r) (a U r) (hs U r)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison on a realized module can be tested using pullback of sections
to the top open of each identity chart. -/
theorem identityChart_realizedSections_d {W B : Scheme.{u}} (p : W ⟶ B)
    (M : W.Modules) (hM : M.IsQuasicoherent) (d : ∀ U : W.Opens, Γ(W, U) → Γ(M, U)) :
    let D := sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap p)
      (schemeStack_isDeligneMumford B) (schemeStack_isDeligneMumford W)).structureMap
    let E := D.1
    let src := (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))
    let T : W.Opens → InducedCategory
      (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object) :=
      fun U => (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk U.ι)
    let a (U : W.Opens) (r : Γ(W, U)) := (representedGlobalSectionsEvaluation U.toScheme).symm
      (W.restrictFunctorΓ.inv.app (op U) r)
    ∀ (F : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf src.object.V⟩)
      (hF : etaleModuleRealization src.object.V W src.chart.hom M hM = F)
      (e : (relativeChartRestriction src.object).obj E ≅ F),
    (∀ U (r : Γ(W, U)),
      let A := (relativeChartSiteFunctor src.object).obj (T U)
      e.hom.val.app (op (T U)) (D.2.d (X := op A)
        ((toSheafify _ (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
          (op A) (a U r))) = (eqToHom hF).val.app (op (T U)) (ULift.up
            ((schemeChartToBase (T U) (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)).pullbackSectionsLE
              M U ⊤ (by rw [identityChart_schemeChartToBase_eq W U]; exact fun x _ => x.2)
              (d U r)))) →
    ∃ k : ∀ U : W.Opens, Γ(M, U) ≃+ E.val.obj (op ((opensEtaleObjects W).obj U)),
      (∀ (U : W.Opens) (r : Γ(W, U)),
        k U (d U r) =
          D.2.d (X := op ((opensEtaleObjects W).obj U))
            ((toSheafify _ (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
              (op ((opensEtaleObjects W).obj U))
              ((representedGlobalSectionsEvaluation U.toScheme).symm
                (W.restrictFunctorΓ.inv.app (op U) r)))) ∧
      (∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(M, V)),
        E.val.map ((opensEtaleObjects W).map i).op (k V s) = k U (M.presheaf.map i.op s)) ∧
      (∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(M, U)),
      k U (r • s) =
        (show (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)).obj.obj
            (op ((opensEtaleObjects W).obj U)) from
          (toSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
            (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
              (op ((opensEtaleObjects W).obj U))
            ((representedGlobalSectionsEvaluation U.toScheme).symm
              (W.restrictFunctorΓ.inv.app (op U) r))) • k U s) := by
  intro D E src T a F hF e hd
  obtain ⟨φ, hφ, hr, hm⟩ := identityChart_openSections_equiv_spec W M hM F hF
  exact identityChart_linearSections_d p M d F e φ hr hm
    (fun U r => (hd U r).trans (hφ U _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- On Zariski opens the relative differential module is the restriction of the étale
differential module. The additive identifications respect restriction and scalars
and carry the ordinary differential to the differential of the represented function. -/
theorem schemeDifferential_openSections {W B : Scheme.{u}} (p : W ⟶ B) :
    let D := sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap p)
      (schemeStack_isDeligneMumford B) (schemeStack_isDeligneMumford W)).structureMap
    let M : W.Modules := (schemeDifferentialPair p).1
    let E := D.1
    ∃ k : ∀ U : W.Opens, Γ(M, U) ≃+ E.val.obj (op ((opensEtaleObjects W).obj U)),
      (∀ (U : W.Opens) (r : Γ(W, U)),
        k U ((schemeDifferentialPair p).2.d r) =
          D.2.d (X := op ((opensEtaleObjects W).obj U))
            ((toSheafify _ (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
              (op ((opensEtaleObjects W).obj U))
              ((representedGlobalSectionsEvaluation U.toScheme).symm
                (W.restrictFunctorΓ.inv.app (op U) r)))) ∧
      (∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(M, V)),
        E.val.map ((opensEtaleObjects W).map i).op (k V s) = k U (M.presheaf.map i.op s)) ∧
      (∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(M, U)),
      k U (r • s) =
        (show (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)).obj.obj
            (op ((opensEtaleObjects W).obj U)) from
          (toSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
            (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
              (op ((opensEtaleObjects W).obj U))
            ((representedGlobalSectionsEvaluation U.toScheme).symm
              (W.restrictFunctorΓ.inv.app (op U) r))) • k U s) := by
  intro D M E
  let src := (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))
  let T : W.Opens → InducedCategory
      (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object) :=
      fun U => (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk U.ι)
  let a (U : W.Opens) (r : Γ(W, U)) := (representedGlobalSectionsEvaluation U.toScheme).symm
    (W.restrictFunctorΓ.inv.app (op U) r)
  refine (identityChart_differentialComparison p).elim ?_
  intro e hd
  as_aux_lemma =>
  refine identityChart_realizedSections_d p M (schemeDifferentialPair_isQuasicoherent p)
    (fun _ r => (schemeDifferentialPair p).2.d r) _ rfl e ?_
  intro U r
  exact (hd (T U) (a U r)).trans (ordinaryChartDerivationValue_open p U r)

end HodgeAtoms.Stack
