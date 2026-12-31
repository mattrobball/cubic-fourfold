module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)

/-- The API equation for the underlying morphism of the smooth-target differential. -/
@[blueprint "smooth_target_relative_differential_value"]
theorem smoothTargetRelativeDifferential_value
    {Y B : Scheme.{u}} (p : Y ⟶ B) [hSmooth : Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (b : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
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
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a
    let i := @dmCotangentPresentationIso (schemeStack Y) (schemeStack B) hY hB pStack A locY
    let smoothComparison := smoothEtaleCotangentComparison p hY hB
    let hα : IsIso α := smoothComparison.1
    let c := @RelativeDmCotangentDescent (schemeStack Y) (schemeStack B) X S
      hY hX hB.isAlgebraicStack hS pStack f F h e A A' locY locX
    β ≫ (@smoothTargetRelativeDifferential Y B p hSmooth hY hB b X S hX hS f hf a h F e locY locX).val =
      (dmStackDerivedPullback F hY hX).map (@inv _ _ _ _ α hα ≫ i.hom) ≫ c.val := by
  simp only [smoothTargetRelativeDifferential, IsIso.hom_inv_id_assoc]
  rfl

end HodgeAtoms.Stack
