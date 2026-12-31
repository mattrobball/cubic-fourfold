module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.scheme_base_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.api.val
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition_child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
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
theorem isIso_smoothTargetRelativeDifferential_of_etale
    {Y B : Scheme.{u}} (p : Y ⟶ B) [hSmooth : Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (aS : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    (αStack : St (schemeStack Y) ⟶ St (schemeStack Y))
    (hα_et : IsRepresentableWith (HoldsViaSome @Etale) αStack)
    (hα_comp : αStack.vcomp (StMap p) = StMap p)
    (e_α : αStack ≫ StMap p ≅ StMap p ≫ 𝟙 (schemeStack B).toSchPseudofunctor)
    [locY : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (Ring[schemeStack Y])))] :
    have hp : IsRepresentableWith (fun _ _ _ => True) (StMap p) :=
      scheme_to_DMStack_representable hB Y (StMap p)
    IsIso (@smoothTargetRelativeDifferential Y B p hSmooth hY hB aS
      (schemeStack Y) (schemeStack B) hY hB.isAlgebraicStack
      (StMap p) hp aS (𝟙 (schemeStack B).toSchPseudofunctor) αStack e_α locY locY).val := by
  intro hp
  have hval := @smoothTargetRelativeDifferential_value Y B p hSmooth hY hB aS
    (schemeStack Y) (schemeStack B) hY hB.isAlgebraicStack
    (StMap p) hp aS (𝟙 (schemeStack B).toSchPseudofunctor) αStack e_α locY locY
  let pStack : St (schemeStack Y) ⟶ St (schemeStack B) := StMap p
  let A_Y := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pStack) hY hB.isAlgebraicStack aS
  let φP := inducedEtaleRingedToposMorphism pStack hB hY
  let Ω := (sheafDifferentialPair φP.structureMap).1
  let β := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism αStack hY hY) 0 Ω
  have hβ : IsIso β := ((smoothEtaleCotangentComparison p hY hB).2.2 hY αStack).1
  have hα0 : IsIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique φP.structureMap).choose) :=
    (smoothEtaleCotangentComparison p hY hB).1
  have hiY : IsIso (@dmCotangentPresentationIso (schemeStack Y) (schemeStack B) hY hB pStack A_Y locY).hom :=
    Iso.isIso_hom _
  have hc : IsIso (RelativeDmCotangentDescent hY hY hB.isAlgebraicStack hB.isAlgebraicStack
      pStack pStack αStack (𝟙 (schemeStack B).toSchPseudofunctor) e_α A_Y A_Y).val :=
    isIso_descent_etale_of_comp_eq hY hY hB.isAlgebraicStack pStack pStack αStack hα_et
      hα_comp e_α A_Y A_Y
  have hκ : IsIso (@inv _ _ _ _ (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique φP.structureMap).choose) hα0 ≫
      (@dmCotangentPresentationIso (schemeStack Y) (schemeStack B) hY hB pStack A_Y locY).hom) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hiY
  have hκ_map : IsIso ((dmStackDerivedPullback αStack hY hY).map
      (@inv _ _ _ _ (DerivedCategory.Q.map
        (cotangentDegreeZeroAugmentation_existsUnique φP.structureMap).choose) hα0 ≫
        (@dmCotangentPresentationIso (schemeStack Y) (schemeStack B) hY hB pStack A_Y locY).hom)) :=
    letI := hκ
    inferInstance
  have hRHS : IsIso ((dmStackDerivedPullback αStack hY hY).map
      (@inv _ _ _ _ (DerivedCategory.Q.map
        (cotangentDegreeZeroAugmentation_existsUnique φP.structureMap).choose) hα0 ≫
        (@dmCotangentPresentationIso (schemeStack Y) (schemeStack B) hY hB pStack A_Y locY).hom) ≫
      (RelativeDmCotangentDescent hY hY hB.isAlgebraicStack hB.isAlgebraicStack
        pStack pStack αStack (𝟙 (schemeStack B).toSchPseudofunctor) e_α A_Y A_Y).val) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hκ_map hc
  have hLHS : IsIso (β ≫ (@smoothTargetRelativeDifferential Y B p hSmooth hY hB aS
      (schemeStack Y) (schemeStack B) hY hB.isAlgebraicStack
      pStack hp aS (𝟙 (schemeStack B).toSchPseudofunctor) αStack e_α locY locY).val) := by
    rw [hval]
    exact hRHS
  exact IsIso.of_isIso_comp_left β _

end HodgeAtoms.Stack
