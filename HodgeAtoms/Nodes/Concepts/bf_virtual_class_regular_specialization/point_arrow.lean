module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.model_pullback

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

set_option quotPrecheck false in
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤

set_option backward.isDefEq.respectTransparency false in
/-- Equality on the full open of an étale chart can be checked before
passing to the module direct image. -/
theorem regularSpecialization_pointArrow (U : Scheme.{0})
    {M N : DifferentialStackModules (schemeStack U)} (g : M ⟶ N) :
    let G := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism U)
    let V := op (AsSmall.up.obj (⊤ : U.Opens))
    ∀ (x : (G.obj M).val.obj V) (y : (G.obj N).val.obj V),
      g.val.app (op (TopChart U)) (cast (etaleZariskiDirectImage_obj_eq_top U M ⊤) x) =
        cast (etaleZariskiDirectImage_obj_eq_top U N ⊤) y →
      (G.map g).val.app V x = y := by
  intro G V x y h
  let a := Equiv.cast (etaleZariskiDirectImage_obj_eq_top U M ⊤)
  let b := Equiv.cast (etaleZariskiDirectImage_obj_eq_top U N ⊤)
  refine (congrArg ((G.map g).val.app V) (a.symm_apply_apply x)).symm.trans ?_
  refine (etaleZariskiDirectImage_map_app_cast_open U g ⊤ (a x)).trans ?_
  exact b.symm_apply_eq.mpr h

set_option backward.isDefEq.respectTransparency false in
/-- A direct image equation may be applied using any two specified
representatives of the source and target sections. -/
theorem regularSpecialization_modelAction (U : Scheme.{0})
    {M N : DifferentialStackModules (schemeStack U)} (g : M ⟶ N) :
    let G := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism U)
    let V := op (AsSmall.up.obj (⊤ : U.Opens))
    ∀ (x : (G.obj M).val.obj V) (y : (G.obj N).val.obj V)
      (s : M.val.obj (op (TopChart U))) (t : N.val.obj (op (TopChart U))),
      cast (etaleZariskiDirectImage_obj_eq_top U M ⊤) x = s →
      cast (etaleZariskiDirectImage_obj_eq_top U N ⊤) y = t →
      t = g.val.app (op (TopChart U)) s →
      (G.map g).val.app V x = y := by
  intro G V x y s t hs ht hg
  apply regularSpecialization_pointArrow
  rw [hs, ht, hg]

set_option backward.isDefEq.respectTransparency false in
/-- Realize the pulled differential on two prescribed top sections by
naturality of the pullback at the same section pair. -/
theorem regularSpecialization_markedDifferential
    {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (c : RelativeConeEmbeddingChart p)
    {Y Y₀ : DifferentialStackModules X} (d : Y ⟶ Y₀) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject c).object
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
    let η := inducedEtaleRingedToposMorphism c.toSource hX hU
    let P := Sheaf.modulePullback R (structureSheafCommRing (schemeStack c.U).toSchPseudofunctor) η
    let G := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism c.U)
    let V := op (AsSmall.up.obj (⊤ : c.U.Opens))
    ∀ (pt : (sectionPairPresheaf c.toSource Z hX hU).obj (op (TopChart c.U)))
      (x : Y.val.obj (op Z)) (y : (G.obj (P.obj Y)).val.obj V) (z : (G.obj (P.obj Y₀)).val.obj V),
      cast (etaleZariskiDirectImage_obj_eq_top c.U (P.obj Y) ⊤) y =
        etaleSectionPullbackPub c.toSource hX hU Y Z (TopChart c.U) pt x →
      cast (etaleZariskiDirectImage_obj_eq_top c.U (P.obj Y₀) ⊤) z =
        etaleSectionPullbackPub c.toSource hX hU Y₀ Z (TopChart c.U) pt (d.val.app (op Z) x) →
      (G.map (P.map d)).val.app V y = z := by
  intro R Z hU η P G V pt x y z hy hz
  exact regularSpecialization_modelAction c.U (P.map d) y z _ _ hy hz
    (etaleSectionPullbackPub_naturality_pub c.toSource hX hU d Z _ pt x)

set_option backward.isDefEq.respectTransparency false in
/-- On any one term of a marked comparison, identify the sections
using the scalar isomorphism of the bundle realization. -/
theorem regularSpecialization_markedCoordinates
    {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (c : RelativeConeEmbeddingChart p)
    (Y : DifferentialStackModules X) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject c).object
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
    let η := inducedEtaleRingedToposMorphism c.toSource hX hU
    let P := Sheaf.modulePullback R (structureSheafCommRing (schemeStack c.U).toSchPseudofunctor) η
    ∀ (k : R.obj.obj (op Z) ≃+* Γ(c.U, ⊤))
      (_ : ∀ r : R.obj.obj (op Z), r =
        (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op Z)
            ((representedGlobalSectionsEvaluation c.U).symm (k r)))
      (pt : (sectionPairPresheaf c.toSource Z hX hU).obj (op (TopChart c.U)))
      (_ : pt.1 = EtaleSiteHom.φ ((sliceChartFunctor hX Z).obj (TopChart c.U)).hom)
      (A : c.U.Modules)
      (bA : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj A.val ≅ schemeEtaleZariskiModulePresheaf c.U (P.obj Y)),
      ∃ a : Y.val.obj (op Z) ≃+ Γ(A, ⊤),
        (∀ (r : R.obj.obj (op Z)) x, a (r • x) = k r • a x) ∧
        ∀ x, cast (etaleZariskiDirectImage_obj_eq_top c.U (P.obj Y) ⊤)
          (bA.hom.app (op ⊤) (ULift.up (a x))) =
          etaleSectionPullbackPub c.toSource hX hU Y Z (TopChart c.U) pt x := by
  intro R Z hU η P k hk pt hp A bA
  obtain ⟨a, ha, ea⟩ := regularSpecialization_modelPullback hX c Y pt hp A bA
  refine ⟨a, fun r x => ?_, ea⟩
  have hr : chartRingSection X Z ((representedGlobalSectionsEvaluation c.U).symm (k r)) = r :=
    (chartRingSection_eq _ _ _).trans (hk r).symm
  exact (congrArg (fun z => a (z • x)) hr).symm.trans (ha _ _)

end HodgeAtoms.Stack
