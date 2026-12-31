module

public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.quotient_preimage_irreducible
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_weight
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.tensor_cancel
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.spread_field
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_algebraic
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A rationally framed line on the unit fibre admits an invariant frame after a
character twist on a nonempty saturated open of the integral inverse image. -/
theorem exists_mixed_line_invariant_section
    (Y Q : StackOver S) (k : StackInGroupoids.Hom Y.X Q.X)
    (q : StackInGroupoids.Hom Q.X (quotientStackOver (T).X (Over.mk (𝟙 S))).X)
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver (T).X (Over.mk (𝟙 S))).X)
    (sq : IsTwoCartesian k Y.toBase q t)
    (ht : ∀ (U : Scheme.{0}) (x : U ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))).obj
          ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor T).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice (T).X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
    (V : IntegralClosedSubstack Y)
    (C : Set (dmFiniteTypeProperStacks.points Q.X))
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (P : StackFiniteLocallyFreeModule Q.X)
    (hP : ∀ (x : Q.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (P.pullback x).rank t = 1)
    (B : Set (dmFiniteTypeProperStacks.points V.W.toStack))
    (hB : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) B)
    (hd : @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) B)
    (T_B : ClosedSubstack V.W.toStack)
    (hTB : ∀ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
      T_B.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∉ B)
    (frame : let U := T_B.openComplement (V.W.toStackOver Y)
      Nonempty ((stackFiniteLocallyFree_pullback
        ((U.2.left.vcomp (V.W.inclusionOver Y).left).vcomp k) P).carrier ≅
          (stackFiniteLocallyFree_unit U.1.X).carrier)) :
    ∃ (a : ℤ) (A : Set (dmFiniteTypeProperStacks.points V.W.toStack))
      (T_Z : ClosedSubstack V.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A ∧ A.Nonempty ∧
      (∀ p₁ p₂ : dmFiniteTypeProperStacks.points V.W.toStack,
        stackPointsMap k (V.W.pointsMap p₁) = stackPointsMap k (V.W.pointsMap p₂) →
          (p₁ ∈ A ↔ p₂ ∈ A)) ∧
      (∀ z : StackFieldPoint V.W.toStack.toSchPseudofunctor,
        T_Z.objects.prop ⟨op z.S⟩ z.x ↔
          (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨z.S, z.isSpecOfField, z.x⟩) ∉ A) ∧
      let split := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
      let L := stackFiniteLocallyFree_tensor P (stackFiniteLocallyFree_pullback q
        (torusCharacterLine split (Finsupp.single ⟨0⟩ (-a))))
      let U_V := T_Z.openComplement (V.W.toStackOver Y)
      let jQ : StackInGroupoids.Hom U_V.1.X Q.X :=
        (U_V.2.left.vcomp (V.W.inclusionOver Y).left).vcomp k
      ∃ s : ∀ u : U_V.1.X.toSchPseudofunctor.CoGrothendieck,
        L.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map jQ).obj u)),
        (∀ {u₁ u₂ : U_V.1.X.toSchPseudofunctor.CoGrothendieck} (b : u₁ ⟶ u₂),
          L.carrier.val.map ((Pseudofunctor.CoGrothendieck.map jQ).map b).op (s u₂) = s u₁) ∧
        (∀ {u₁ u₂ : U_V.1.X.toSchPseudofunctor.CoGrothendieck}
          (θ : (Pseudofunctor.CoGrothendieck.map jQ).obj u₁ ⟶
            (Pseudofunctor.CoGrothendieck.map jQ).obj u₂)
          (h : u₁.base = u₂.base),
          θ.base = eqToHom h → L.carrier.val.map θ.op (s u₂) = s u₁) ∧
        (∀ (K : Type) [Field K]
          (x : U_V.1.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
          s ⟨Spec (CommRingCat.of K), x⟩ ≠ 0) := by
  let _ := splitTorus_isAffineHom (K := ℂ) 1
  let _ := splitTorus_flat (K := ℂ) 1
  let _ := splitTorus_locallyOfFinitePresentation (K := ℂ) 1
  let _ := splitTorus_smooth (k := ℂ) 1
  have hs := isRepresentableWith_fst_of_isTwoCartesian sq
    (trivialTorsorMap_isRepresentableWith T t ht).1
  let split := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
  let χ := fun a : ℤ => stackFiniteLocallyFree_pullback q
    (torusCharacterLine split (Finsupp.single ⟨0⟩ a))
  let M := fun a : ℤ => stackFiniteLocallyFree_tensor P (χ (-a))
  have hM : ∀ a (x : Q.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((M a).pullback x).rank t = 1 := fun a =>
    stackFiniteLocallyFree_tensor_rank_one _ _ 1 hP
      (stackFiniteLocallyFree_pullback_rank q _ 1
        (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ (-a))))
  have hsur := isRepresentableWith_fst_of_isTwoCartesian sq
    (trivialTorsorMap_isRepresentableWith T t ht).2
  refine spread_generic_invariant_section Y Q k hs hsur V C hV B hB hd T_B hTB M hM ?_
  intro U j K _ x y
  obtain ⟨a, b, v, hb, hv, htrans⟩ := torus_orbit_frame_weight Y Q k q t sq ht V C hV
    P hP B hB hd T_B hTB frame K x
  refine ⟨a, stackFiniteLocallyFree_tensor_field_cancel Q.X P (χ (-a)) hP
    (stackFiniteLocallyFree_pullback_rank q _ 1
      (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ (-a)))) K y.fiber
    b (v (-a)) hb (hv (-a)) ?_⟩
  intro F _ z w f g
  obtain ⟨u, hu, hχ⟩ := htrans F z f g
  refine ⟨u ^ a, hu, ?_⟩
  have hc := hχ (-a)
  rw [zpow_neg] at hc
  exact hc

end HodgeAtoms.Stack
