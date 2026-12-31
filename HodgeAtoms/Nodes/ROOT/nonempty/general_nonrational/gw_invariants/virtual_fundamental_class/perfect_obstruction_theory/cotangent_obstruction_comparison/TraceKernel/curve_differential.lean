module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.api.val
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.presentation_descent

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)

set_option backward.isDefEq.respectTransparency false in
/-- With the source identified by smooth augmentation and the target by
its étale cotangent presentation, the differential is the map of ringed topoi. -/
theorem traceKernel_curve_differential
    {Y B : Scheme.{u}} (p : Y ⟶ B) [hSmooth : Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (b : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : St X ⟶ St S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (h : St S ⟶ St (schemeStack B)) (F : St X ⟶ St (schemeStack Y))
    (e : F ≫ StMap p ≅ f ≫ h)
    [locY : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]
    [locX : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))] :
    let pStack : St (schemeStack Y) ⟶ St (schemeStack B) := StMap p
    let φ := inducedEtaleRingedToposMorphism pStack hB hY
    let Ω := (sheafDifferentialPair φ.structureMap).1
    let β := ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism F hY hX) 0 Ω
    let α := DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pStack) hY hB.isAlgebraicStack b
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS.isAlgebraicStack a
    let L := dmStackDerivedPullback F hY hX
    let d := (smoothTargetRelativeDifferential p hY hB b hX hS.isAlgebraicStack f hf a h F e).val
    L.map α ≫ β ≫ d ≫ (dmCotangentPresentationIso hX hS f A').inv =
      ringedToposCotangentBaseChange φ (inducedEtaleRingedToposMorphism f hS hX)
        (inducedEtaleRingedToposMorphism h hB hS) (inducedEtaleRingedToposMorphism F hY hX)
        ((ringedToposIsoSymm (etaleRingedToposCompositionIso pStack F hB hY hX)).trans
          ((etaleRingedToposTwoCellIso hB hX e).trans
            (etaleRingedToposCompositionIso h f hB hS hX))) := by
  intro pStack φ Ω β α A A' L d
  have hα : IsIso α := (smoothEtaleCotangentComparison p hY hB).1
  have hd := smoothTargetRelativeDifferential_value p hY hB b hX hS.isAlgebraicStack f hf a h F e
  dsimp only at hd
  rw [← Category.assoc β, hd, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    IsIso.hom_inv_id_assoc, Category.assoc]
  exact dmCotangentPresentationIso_descent hY hB hX hS e A A'

end HodgeAtoms.Stack
