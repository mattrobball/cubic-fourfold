module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.dm_lift_of_ring_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.dm_lift_of_ring_lift
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "Struct" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

set_option quotPrecheck false in
/-- The morphism from the scheme stack of the base of an object classified by that object. -/
local notation "Class" X:max v:max =>
  (show StackInGroupoids.Hom (schemeStack (Pseudofunctor.CoGrothendieck.base v)) X from
    (StackInGroupoids.yonedaEquiv (Pseudofunctor.CoGrothendieck.base v) X).inverse.obj
      (Pseudofunctor.CoGrothendieck.fiber v))

set_option hygiene false in
set_option quotPrecheck false in
local notation "SetSheaf" X:max =>
  sheafCompose (etaleTopology (StackInGroupoids.toSchPseudofunctor X)) (forget CommRingCat.{u + 1})

set_option backward.isDefEq.respectTransparency false in
theorem affineObstruction_ring_lift_cell {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T') [IsClosedImmersion i]
    (hi : IsNilpotent (Scheme.Hom.ker i))
    (g : Rep T ⟶ Y.toSchPseudofunctor)
    (s : (ringedInverseImage (inducedEtaleRingedToposMorphism g hY (SchemeDM T)).geometric).obj
        (Struct Y) ⟶
      (ringedInverseImage (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
        (SchemeDM T)).geometric).obj (Struct (schemeStack T')))
    (hs' : s ≫ (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
        (SchemeDM T)).structureMap =
      (inducedEtaleRingedToposMorphism g hY (SchemeDM T)).structureMap) :
    ∃ (M : Rep T' ⟶ Y.toSchPseudofunctor) (ρ : g ≅ schemeStackMap i ≫ M),
      (SetSheaf (schemeStack T)).map s =
        ((etaleRingedToposTwoCellIso hY (SchemeDM T) ρ).toGeometricIso.alpha ≪≫
            (etaleRingedToposCompositionIso M (schemeStackMap i) hY (SchemeDM T')
              (SchemeDM T)).toGeometricIso.alpha).hom.app
          ((SetSheaf Y).obj (Struct Y)) ≫
          (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T)).geometric.L.map
            ((SetSheaf (schemeStack T')).map
              (inducedEtaleRingedToposMorphism M hY (SchemeDM T')).structureMap) := by
  have hsurj : Surjective i := surjective_of_isNilpotent_ker i hi
  have huh : Stacks.AlgebraicGeometry.UniversalHomeomorphism i :=
    Stacks.Etale.universalHomeomorphism_of_isClosedImmersion_of_surjective i hsurj.surj
  let x₀ : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor :=
    ⟨T, (g.app (.mk (op T))).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))⟩
  let g' : Rep T ⟶ Y.toSchPseudofunctor := Class Y x₀
  let θ : g' ≅ g := ((StackInGroupoids.yonedaEquiv T Y).unitIso.app g).symm
  let Θ := etaleRingedToposTwoCellIso hY (SchemeDM T) θ
  let s₀ := (RingedToposMorphism.inverseImageTwoMorphismComparison Θ.toGeometricIso).hom.app
    (Struct Y) ≫ s
  have hs₀ : s₀ ≫ (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
        (SchemeDM T)).structureMap =
      (inducedEtaleRingedToposMorphism g' hY (SchemeDM T)).structureMap :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs').trans Θ.structureMap_compat)
  obtain ⟨pr, hpr, hres, hpush, hprs, hcell⟩ := exists_chartSectionPairs_cells hY
  obtain ⟨x, ξ, hx, hξ, hloc⟩ := exists_extension_of_ringLift_of_pairs hY x₀ i hi (pr x₀) (hpr (x₀ := x₀))
    (hres (x₀ := x₀)) (hpush (x₀ := x₀)) s₀ hs₀
  obtain ⟨B, y⟩ := x
  change B = T' at hx
  subst hx
  let x : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor := ⟨B, y⟩
  have hξb : i = ξ.base := IsHomLift.eq_of_isHomLift
    (Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor) (a := x₀) (b := x) i ξ
  obtain ⟨ρ, hρ⟩ := exists_cell_of_extension hY (x₀ := x₀) (x := x) ξ i hξb hi θ s hs' (pr x₀)
    (hpr (x₀ := x₀)) (hres (x₀ := x₀)) (hpush (x₀ := x₀)) (hprs (x₀ := x₀)) (pr x) (hpr (x₀ := x))
    (hcell ξ) s₀ rfl hloc
  exact ⟨Class Y x, ρ, hρ⟩
end HodgeAtoms.Stack
