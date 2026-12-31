module

public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_proj_product_bridge
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_proj_product_bridge.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

universe u

/-- Simultaneous choice of product coordinates on a standard stable quotient
identifying all the coordinate characters with the corresponding hyperplane lines. -/
theorem mkStandardStablePair_character_twists {K : Type u} [Field K] (r : ℕ)
    (v d : ℤ) (c : ℕ) (hc : d - v < (c : ℤ)) :
    let m := max c 1
    let a := mkStandardStablePair (k := K) (r := r) v d c hc
    let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin m)) K
    let P : Over (Spec (CommRingCat.of K)) :=
      Over.mk (Proj.toSpecZero A ≫ Spec.map
        (CommRingCat.ofHom (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin m)) K).symm.toRingHom))
    let factors : ULift.{u} (Fin r) → Over (Spec (CommRingCat.of K)) := fun _ => P
    let B := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))
    let idB : B.X.toSchPseudofunctor.CoGrothendieck :=
      ⟨a.pair.quotient.left, ⟨⟨𝟙 a.pair.quotient.left⟩⟩⟩
    a.pair.dimension = r * m ∧
      ∃ e : a.pair.quotient ≅ ∏ᶜ factors, ∀ i : ULift.{u} (Fin r),
        let E := stackFiniteLocallyFree_pullback a.classifying.left
          (torusCharacterLine (splitTorusOverSpecIso K (ULift.{u} (Fin r))).symm
            (Finsupp.single i 1))
        let p := (e.hom ≫ Pi.π factors i).left ≫ (standardProjOverIso K m (by omega)).hom.left
        Nonempty ((E.pullback idB).obj ≅
          (Scheme.Modules.pullback p).obj
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m - 1 + 1)) K) 1)) := by
  intro m a A P factors B idB
  let h := edidinGrahamStandardPair_geometry (K := K) r m (by omega)
  let hex := Classical.choose_spec h
  obtain ⟨e, _, hdim, _, _, _, hlines⟩ := (Classical.choose_spec hex).2
  refine ⟨hdim, e, ?_⟩
  intro i E p
  obtain ⟨hi⟩ := hlines i
  obtain ⟨ht⟩ := standardProjOverIso_pullback_twist K m (by omega) 1
  let q := (e.hom ≫ Pi.π factors i).left
  let j := (standardProjOverIso K m (by omega)).hom.left
  exact ⟨hi ≪≫ (Scheme.Modules.pullback q).mapIso ht.symm ≪≫
    (Scheme.Modules.pullbackComp q j).app _⟩

end HodgeAtoms.Stack
