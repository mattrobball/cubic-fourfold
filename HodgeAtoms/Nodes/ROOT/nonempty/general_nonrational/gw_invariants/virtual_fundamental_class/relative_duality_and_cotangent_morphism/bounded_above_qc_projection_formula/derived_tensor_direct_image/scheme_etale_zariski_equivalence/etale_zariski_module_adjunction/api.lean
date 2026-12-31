module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_module_adjunction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_module_adjunction
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Evaluation of `etaleZariskiRingMap` on a sheafification unit at a lifted open. -/
@[blueprint "HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingMap_app"]
theorem etaleZariskiRingMap_app (X : Scheme.{u}) (U : X.Opens) (x : Γ(X, U)) :
    let Y := (schemeStack X).toSchPseudofunctor
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let J := e.inverse.inducedTopology (Opens.grothendieckTopology X)
    let Q : (AsSmall.{u + 1} X.Opens)ᵒᵖ ⥤ RingCat.{u + 1} :=
      e.inverse.op ⋙ X.ringCatSheaf.obj ⋙
        ({ obj := fun R => RingCat.of (ULift.{u + 1} R)
           map := fun f => RingCat.ofHom
             (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
           map_id := by intro R; ext x; rfl
           map_comp := by intro R S T f g; ext x; rfl } : RingCat.{u} ⥤ RingCat.{u + 1})
    let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let G := zariskiRestrictionSiteFunctor Y X chart.v chart.isEtale
    (etaleZariskiRingMap X).hom.app (op (e.functor.obj U))
        ((toSheafify J Q).app (op (e.functor.obj U)) (ULift.up x)) =
      (toSheafify (etaleTopology Y)
        (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat.{u + 1})).app (op (G.obj U))
        ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation U.toScheme).symm
          (X.restrictFunctorΓ.inv.app (op U) x)) := by
  intro Y e J Q chart G
  let K := etaleTopology Y
  let F := e.inverse ⋙ G
  letI : F.IsContinuous J K := etaleZariskiRingMap_isContinuous X
  let C := X.restrictFunctor ⋙ Over.forget X
  let γ : ∀ W : X.Opens, X.ringCatSheaf.obj.obj (op W) →+*
      globalFunctions (yoneda.obj (C.obj W)) := fun W =>
    (HodgeAtoms.Stack.representedGlobalSectionsEvaluation (C.obj W)).symm.toRingHom.comp
      (X.restrictFunctorΓ.inv.app (op W)).hom
  let η := toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)
  let sections (W : X.Opens) : X.ringCatSheaf.obj.obj (op W) →+*
      (structureSheaf Y).obj.obj (op (G.obj W)) :=
    (η.app (op (G.obj W))).hom.comp (γ W)
  let target := (F.sheafPushforwardContinuous RingCat J K).obj (structureSheaf Y)
  let morph : Q ⟶ target.obj :=
    { app := fun W => RingCat.ofHom
        ((sections (e.inverse.obj W.unop)).comp ULift.ringEquiv.toRingHom)
      naturality := by
        intro W V i
        ext a
        exact (openRestriction_ringNaturality Y X G (fun _ => rfl)
          (fun _ => HEq.rfl) γ (fun _ _ _ _ => rfl)
          (e.inverse.map i.unop) a.down).symm }
  have hψ : (etaleZariskiRingMap X).hom = sheafifyLift J morph target.property := rfl
  rw [hψ]
  have h := congrFun (congrArg (fun f => f.app (op (e.functor.obj U)))
    (toSheafify_sheafifyLift J morph target.property)) (ULift.up x)
  exact h

end HodgeAtoms.SchemeEtaleZariski
