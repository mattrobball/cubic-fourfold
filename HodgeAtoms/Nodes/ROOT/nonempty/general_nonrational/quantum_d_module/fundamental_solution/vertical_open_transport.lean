module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists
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


/-- The equivalences transported across chart isomorphisms are linear over
represented functions, and their values are given by restriction. -/
theorem identityChart_linearSections_spec (W : Scheme.{u}) (M : W.Modules)
    (J : AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor)
    (T : W.Opens → InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace J.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace J.V).toSchPseudofunctor => A.object))
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)))
    {F : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf J.V⟩}
    (e : (relativeChartRestriction J).obj E ≅ F)
    (siteIso : ∀ U : W.Opens, (relativeChartSiteFunctor J).obj (T U) ≅ (opensEtaleObjects W).obj U)
    (Hsite : ∀ (U V : W.Opens) (i : U ⟶ V),
        ∃ fT : T U ⟶ T V, (siteIso U).inv ≫ (relativeChartSiteFunctor J).map fT =
          (opensEtaleObjects W).map i ≫ (siteIso V).inv)
    (φ : ∀ U : W.Opens, Γ(M, U) ≃+ F.val.obj (op (T U)))
    (hφ_res : ∀ {U V : W.Opens} (i : U ⟶ V) (fT : T U ⟶ T V) (s : Γ(M, V)),
      F.val.map fT.op (φ V s) = φ U (M.presheaf.map i.op s))
    (scalar : ∀ U : W.Opens, Γ(W, U) →
      (chartRealizationStructureRingPresheaf (ofAlgSpace J.V).toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat).obj (op (T U)))
    (hφ_smul : ∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(M, U)),
      φ U (r • s) = scalar U r • φ U s)
    (hs : ∀ (U : W.Opens) (r : Γ(W, U)),
      globalFunctionsMap (siteIso U).inv.φ.hom (scalar U r) =
        (representedGlobalSectionsEvaluation U.toScheme).symm
          (W.restrictFunctorΓ.inv.app (op U) r)) :
    ∃ k : ∀ U : W.Opens, Γ(M, U) ≃+ E.val.obj (op ((opensEtaleObjects W).obj U)),
      (∀ (U : W.Opens) (s : Γ(M, U)),
        k U s = E.val.map (siteIso U).inv.op (e.inv.val.app (op (T U)) (φ U s))) ∧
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
  obtain ⟨k, hk, hk_res⟩ := identityChart_transport_natural W M J T E e
    siteIso Hsite φ hφ_res
  have hk_smul : ∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(M, U)),
      k U (r • s) =
        (show (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)).obj.obj
            (op ((opensEtaleObjects W).obj U)) from
          (toSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
            (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
              (op ((opensEtaleObjects W).obj U))
            ((representedGlobalSectionsEvaluation U.toScheme).symm
              (W.restrictFunctorΓ.inv.app (op U) r))) • k U s := by
    intro U r s
    as_aux_lemma =>
    rw [hk, hk]
    let a := scalar U r
    have hmap_smul := (e.inv.val.app (op (T U))).hom.map_smul a (φ U s)
    have hrel := relativeChartRestriction_smul J E (T U) a
      (e.inv.val.app (op (T U)) (φ U s))
    rw [hφ_smul U r s, hmap_smul, hrel]
    refine (PresheafOfModules.map_smul E.val (siteIso U).inv.op _ _).trans ?_
    congr 1
    have hnat_sh := ConcreteCategory.congr_hom
      ((toSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
        (structurePresheaf (schemeStack W).toSchPseudofunctor)).naturality (siteIso U).inv.op) a
    refine hnat_sh.symm.trans ?_
    apply congrArg ((toSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
      (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
        (op ((opensEtaleObjects W).obj U)))
    exact hs U r
  exact ⟨k, hk, hk_res, hk_smul⟩

set_option backward.isDefEq.respectTransparency false in
/-- A differential of a represented function restricts to the differential
of its pullback under a morphism of objects of the small étale site. -/
theorem identityChart_transport_d {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {A B : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (j : A ⟶ B)
    (a : globalFunctions B.V.obj) (b : globalFunctions A.V.obj)
    (hab : globalFunctionsMap j.φ.hom a = b) :
    let D := sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap
    let η := toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)
    D.1.val.map j.op (D.2.d (X := op B) (η.app (op B) a)) =
      D.2.d (X := op A) (η.app (op A) b) := by
  intro D η
  refine (D.2.d_map j.op (η.app (op B) a)).symm.trans ?_
  apply congrArg (D.2.d (X := op A))
  exact (ConcreteCategory.congr_hom (η.naturality j.op) a).symm.trans
    (congrArg (η.app (op A)) hab)

end HodgeAtoms.Stack
