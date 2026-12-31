module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.pullback_shift_single
public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
open AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- The pulled evaluation cotangent coefficient on the common curve is the
internal dual of a vector bundle placed in degree zero. -/
theorem forgettingTangentCoefficient
    {Y S₀ : Scheme.{u}} (pY : Y ⟶ S₀) [Smooth pY]
    {U Q : StackInGroupoids.{u}} (hU : IsDeligneMumford U) (hQ : IsDeligneMumford Q)
    (F : StackInGroupoids.Hom U (schemeStack Y)) (k : StackInGroupoids.Hom Q U) :
    let ΩY : Mod[schemeStack Y] :=
      (sheafDifferentialPair (E[schemeStackMap pY, DM[S₀], DM[Y]]).structureMap).1
    let ΩU := (modulePullback.{u + 1} (Ring[schemeStack Y]) (Ring[U]) E[F, DM[Y], hU]).obj ΩY
    letI := derivedSheafMonoidalClosedData (Ring[Q])
    ∃ V : Mod[Q], SheafOfModules.isFiniteLocallyFree (Oet[Q]) V ∧
      Nonempty ((dmStackDerivedPullback k hU hQ).obj ((Single[U]).obj ΩU) ≅
        (ihom ((Single[Q]).obj V)).obj (𝟙_ _)) := by
  intro ΩY ΩU
  have hΩ : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y]) ΩY := by
    obtain ⟨q, hq, hfin⟩ :=
      smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree pY (DM[Y]) (DM[S₀])
    have : q.IsLocallyFreeData := hq
    have : q.IsFiniteType := by
      constructor
      intro i
      have := hfin i
      constructor
      infer_instance
    exact ⟨q.isLocallyFree, q.isFinitePresentation⟩
  have hΩU := (pullbackCotangentDual_isIso F (DM[Y]) hU ΩY hΩ).1
  obtain ⟨_, hV, ht, hd, hi⟩ := pullbackCotangentDual_isIso k hU hQ ΩU hΩU
  obtain ⟨e⟩ := dmStackDerivedPullback_single_iso k hU hQ ΩU hΩU 0
  exact ⟨_, hV, ⟨e ≪≫ asIso (pullbackCotangentDual k hU hQ ΩU ht hd)⟩⟩

end HodgeAtoms.Stack
