module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_square
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition_child2
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)


set_option backward.isDefEq.respectTransparency false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
theorem smoothTargetDiff_comp_pullback_aux
    {Y B : Scheme.{u}} (p : Y ⟶ B) [hSmooth : Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (aS : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (f : St X ⟶ St S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a' : SmoothAtlas S.toSchPseudofunctor)
    (h : St S ⟶ St (schemeStack B))
    (αStack : St (schemeStack Y) ⟶ St (schemeStack Y))
    (e_α : αStack ≫ StMap p ≅ StMap p ≫ 𝟙 (St (schemeStack B)))
    (F F' : St X ⟶ St (schemeStack Y))
    (eF : Cell(X, schemeStack Y; F', F ≫ αStack))
    (e : F ≫ StMap p ≅ f ≫ h)
    (e' : F' ≫ StMap p ≅ f ≫ h)
    [locY : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (Ring[schemeStack Y])))]
    [locX : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (Ring[X])))] :
    let pStack : St (schemeStack Y) ⟶ St (schemeStack B) := StMap p
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism pStack hB hY).structureMap).1
    have hp : IsRepresentableWith (fun _ _ _ => True) pStack :=
      scheme_to_DMStack_representable hB Y pStack
    let d_α := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB aS
      (schemeStack Y) (schemeStack B) hY hB.isAlgebraicStack pStack hp aS
      (𝟙 (St (schemeStack B))) αStack e_α locY locY).val
    let JF := @dmStackDerivedPullback (schemeStack Y) X F hY hX locY locX
    let cF := (@RelativeDmCotangentDescent (schemeStack Y) (schemeStack B) X S
      hY hX hB.isAlgebraicStack hS pStack f F h e
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := pStack) hY hB.isAlgebraicStack aS)
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a') locY locX).val
    let d' := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB aS X S
      hX hS f hf a' h F' e' locY locX).val
    ∃ ι : (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (Ring[X]))) 0).obj
          ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F' hY hX)).obj Ω) ≅
        JF.obj ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (Ring[schemeStack Y]))) 0).obj
          ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism αStack hY hY)).obj Ω)),
      ι.hom ≫ (JF.map d_α ≫ cF) = d' := by
  have he := hom_schemeStack_eq_of_iso (X := X) (S := Y) eF
  subst F'
  exact @smoothTargetRelativeDifferential_pullback_along_square Y B p hSmooth hY hB aS
    (schemeStack Y) (schemeStack B) hY hB.isAlgebraicStack (StMap p)
    (scheme_to_DMStack_representable hB Y (StMap p)) aS (𝟙 _) αStack e_α
    X S hX hS f hf a' h F e h (Bicategory.rightUnitor h) e' locY locY locX

end HodgeAtoms.Stack
