module

public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_proj_product_bridge
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_standard_pair.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_standard_pair.identity_pullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack


/-- Simultaneous choice of product coordinates on a standard stable quotient
identifying all the coordinate characters with the corresponding hyperplane lines. -/
theorem mkStandardStablePair_character_carriers {K : Type} [Field K] (r : ℕ)
    (v d : ℤ) (c : ℕ) (hc : d - v < (c : ℤ)) :
    let m := max c 1
    let a := mkStandardStablePair (k := K) (r := r) v d c hc
    let A := MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin m)) K
    let P : Over (Spec (CommRingCat.of K)) :=
      Over.mk (Proj.toSpecZero A ≫ Spec.map
        (CommRingCat.ofHom (ProjectiveSpace.degreeZeroEquiv (ULift.{0} (Fin m)) K).symm.toRingHom))
    let factors : ULift.{0} (Fin r) → Over (Spec (CommRingCat.of K)) := fun _ => P
    a.pair.dimension = r * m ∧
      ∃ e : a.pair.quotient ≅ ∏ᶜ factors, ∀ i : ULift.{0} (Fin r),
        let E := stackFiniteLocallyFree_pullback a.classifying.left
          (torusCharacterLine (splitTorusOverSpecIso K (ULift.{0} (Fin r))).symm
            (Finsupp.single i 1))
        let p := (e.hom ≫ Pi.π factors i).left ≫ (standardProjOverIso K m (by omega)).hom.left
        Nonempty (E.carrier ≅
          (stackFiniteLocallyFree_pullback (schemeStackMap p) (stackProjSpaceO1 K (m - 1))).carrier) := by
  intro m a A P factors
  obtain ⟨hdim, e, hlines⟩ := mkStandardStablePair_character_twists (K := K) r v d c hc
  refine ⟨hdim, e, ?_⟩
  intro i E p
  obtain ⟨hi⟩ := hlines i
  obtain ⟨ht⟩ := stackProjSpaceO1_pullback_identity_iso (K := K) (m - 1)
  exact schemeStack_carrierIso_of_identity_pullback p E (stackProjSpaceO1 K (m - 1))
    ⟨hi ≪≫ (Scheme.Modules.pullback p).mapIso ht.symm⟩

end HodgeAtoms.Stack
