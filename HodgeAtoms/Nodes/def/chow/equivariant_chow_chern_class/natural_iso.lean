module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.class

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.natural_proper
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.natural_flat
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.natural_gysin
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- The Chern family does not depend on the choice of the test map within its isomorphism
class: isomorphic test maps pull the bundle back to modules with isomorphic carriers on
every mixed space, and the ordinary Chern operations only see the carrier isomorphism
class. -/
theorem chernFamily_iso (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) (j : ℕ)
    (Z : AffineEquivariantDMStack k r) (g g' : Z.action.action ⟶ X.action.action)
    (hgg : Nonempty (g ≅ g')) :
    chernFamily X E j (EquivariantChowTest.mk Z g) =
      chernFamily X E j (EquivariantChowTest.mk Z g') := by
  refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
  by_cases hZ : Nonempty (GeometricPoint Z.toStackOver.X)
  · change chernFamily X E j (EquivariantChowTest.mk Z g) (inc[Z, i] x) =
      chernFamily X E j (EquivariantChowTest.mk Z g') (inc[Z, i] x)
    erw [chernFamily_apply_lof X E j (EquivariantChowTest.mk Z g) i hZ (chosenStablePair Z j i)
        (chosenStablePair_spec Z j i),
      chernFamily_apply_lof X E j (EquivariantChowTest.mk Z g') i hZ (chosenStablePair Z j i)
        (chosenStablePair_spec Z j i)]
    refine congrArg _ ?_
    apply (equivariantChowEval Z (i - (j : ℤ)) hZ
      ⟨(chosenStablePair Z j i).codim, chosenStablePair_spec Z j i, (chosenStablePair Z j i).pair,
        (chosenStablePair Z j i).classifying, (chosenStablePair Z j i).classifies⟩).injective
    erw [eval_stageChern Z _ j i hZ (chosenStablePair Z j i) (chosenStablePair_spec Z j i),
      eval_stageChern Z _ j i hZ (chosenStablePair Z j i) (chosenStablePair_spec Z j i)]
    obtain ⟨i1⟩ := stackActionQuotientMap_congr Tgrp Z.stack X.stack Z.action X.action g g' hgg.some
    have hcarrier : Nonempty
        ((stackFiniteLocallyFree_pullback
            (((chosenStablePair Z j i).toQuotient
              (stackActionQuotientForget _ Z.stack Z.action)).left)
            (stackFiniteLocallyFree_pullback
              (stackActionQuotientMap Tgrp Z.stack X.stack Z.action X.action g).left E)).carrier ≅
          (stackFiniteLocallyFree_pullback
            (((chosenStablePair Z j i).toQuotient
              (stackActionQuotientForget _ Z.stack Z.action)).left)
            (stackFiniteLocallyFree_pullback
              (stackActionQuotientMap Tgrp Z.stack X.stack Z.action X.action g').left E)).carrier) :=
      pullback_congr_carrier_iso _ _ _ i1 E
    have hord := LinearMap.congr_fun
      ((Classical.choose_spec (equivariantChernOperations_compatible (K := k))).2.2.2.2
        (((chosenStablePair Z j i).mixed (stackActionQuotientForget _ Z.stack Z.action)))
        ((Z.comparisons i).mixedDM (chosenStablePair Z j i)) _ _ j _ hcarrier)
      (equivariantChowEval Z i hZ (chosenStablePair Z j i) x)
    exact congrArg _ hord
  · obtain ⟨z, hz⟩ := chernFamily_homogeneous X E j (EquivariantChowTest.mk Z g) i x
    obtain ⟨w, hw⟩ := chernFamily_homogeneous X E j (EquivariantChowTest.mk Z g') i x
    have hz0 : z = 0 := by
      have hsub := equivariantChowGroup_subsingleton Z (i - (j : ℤ)) hZ
      exact Subsingleton.elim z 0
    have hw0 : w = 0 := by
      have hsub := equivariantChowGroup_subsingleton Z (i - (j : ℤ)) hZ
      exact Subsingleton.elim w 0
    simp only [LinearMap.comp_apply]
    erw [hz, hw, hz0, hw0, map_zero]

/-- The Chern family is natural: it is invariant under isomorphisms of test maps and
commutes with proper pushforward, flat pullback and refined Gysin on tests. -/
theorem chernFamily_testMap (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) (j : ℕ) :
    EquivariantChowTestMap X (chernFamily X E j) := by
  refine ⟨fun Z g g' h => chernFamily_iso X E j Z g g' h, ?_, ?_, ?_⟩
  · intro Z' Z h hh g f x
    exact LinearMap.congr_fun (chernFamily_proper X E j Z' Z h hh g) x
  · intro Z' Z h hf d hd g f x
    exact LinearMap.congr_fun (chernFamily_flat X E j Z' Z h hf d hd g) x
  · intro Y' Y Z W jY gY d hj α hC g f _h x
    exact LinearMap.congr_fun (chernFamily_gysin X E j Y' Y Z W jY gY d hj α hC g) x

/-- The Chern family is a homogeneous operational class of degree `j`. -/
theorem chernFamily_mem (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) (j : ℕ) :
    chernFamily X E j ∈ EquivariantOperationalChowClass X (j : ℤ) := by
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · exact (Classical.choose_spec (equivariantNaturalChowOperators_exists X) _).2
      (chernFamily_testMap X E j)
  · refine Submodule.mem_pi.2 fun a _ => ?_
    rw [LinearMap.mem_homogeneousSubmodule]
    refine LinearMap.isHomogeneous_def.2 fun i y hy => ?_
    obtain ⟨t, rfl⟩ := hy
    obtain ⟨z, hz⟩ := chernFamily_homogeneous X E j a i t
    have key : ∀ b : ℤ, i - (j : ℤ) = b →
        DirectSum.lof ℚ ℤ (fun v => ↥(EquivariantChowGroup a.source v)) (i - (j : ℤ)) z ∈
          LinearMap.range (DirectSum.lof ℚ ℤ (fun v => ↥(EquivariantChowGroup a.source v)) b) := by
      rintro b rfl
      exact ⟨z, rfl⟩
    erw [hz]
    exact key _ (sub_eq_add_neg i (j : ℤ))

end HodgeAtoms.Stack
