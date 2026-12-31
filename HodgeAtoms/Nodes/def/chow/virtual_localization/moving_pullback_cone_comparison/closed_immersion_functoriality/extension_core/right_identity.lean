module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pullback_id
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_rightIdentity {X : StackInGroupoids.{0}}
    (N : StackFiniteLocallyFreeModule X) :
    let U := stackFiniteLocallyFree_pullback (𝟙 X.toSchPseudofunctor) N
    let R := SheafOfModules.restrictScalars.{1} (structureSheafComparison X).hom
    ∃ eu : R.obj (stackFiniteLocallyFree_toEtale U) ≅ R.obj (stackFiniteLocallyFree_toEtale N),
      ∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor U.carrier Z)),
      ∃ t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z),
        eu.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection U (op Z) s) =
          stackFiniteLocallyFree_toEtaleSection N (op Z) t ∧
        ∀ j, HEq (s.1 j) (t.1 j) := by
  dsimp only
  rw [stackFiniteLocallyFree_pullback_id_eq]
  exact ⟨Iso.refl _,fun _ s => ⟨s,rfl,fun _ => HEq.rfl⟩⟩

end HodgeAtoms.Stack
