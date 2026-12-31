module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.smooth_target_differential_change
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack



local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)


set_option backward.isDefEq.respectTransparency false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
universe u

theorem smoothTargetRelativeDifferential_source_iso
    {Y B : Scheme.{u}} (p : Y ⟶ B) [hp : Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (aS bS : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (f : St X ⟶ St S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (h : St S ⟶ St (schemeStack B))
    (F G : St X ⟶ St (schemeStack Y))
    (e : F ≫ StMap p ≅ f ≫ h) (e' : G ≫ StMap p ≅ f ≫ h) (η : F ≅ G)
    [locY : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Ring[schemeStack Y])))]
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Ring[X])))] :
    let pStack : St (schemeStack Y) ⟶ St (schemeStack B) := StMap p
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism pStack hB hY).structureMap).1
    let K := DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (Ring[X]))) 0
    ∃ i : K.obj ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F hY hX)).obj Ω) ≅
        K.obj ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism G hY hX)).obj Ω),
      i.hom ≫ (smoothTargetRelativeDifferential p hY hB bS hX hS f hf a h G e').val =
        (smoothTargetRelativeDifferential p hY hB aS hX hS f hf a h F e).val := by
  intro pStack Ω K
  refine ⟨K.mapIso ((Sheaf.modulePullbackTwoIso (etaleRingedToposTwoCellIso hY hX η)).app Ω), ?_⟩
  have he := smoothTargetRelativeDifferential_change p hY hB aS bS hX hS f hf a a h F G e e' η
  dsimp only at he
  rw [dmCotangentIdentitySquareIso_self, Category.comp_id] at he
  exact he

end HodgeAtoms.Stack
