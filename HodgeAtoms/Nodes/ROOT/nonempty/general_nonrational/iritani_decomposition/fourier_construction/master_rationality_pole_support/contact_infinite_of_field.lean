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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_infinite_spread
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.power_field_weight
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.dense_power
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- It suffices to check a scalar identity for weight-one vectors at field
objects of the integral inverse image when the marked weight is nonzero. -/
theorem contact_infinite_of_field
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
    (hop : @IsOpenMap _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
      (dmFiniteTypeProperStacks.pointsTopology Q.X) (stackPointsMap k))
    (hC : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Q.X) C)
    (L : StackFiniteLocallyFreeModule Q.X)
    (hL : ∀ x t, (L.pullback x).rank t = 1) :
    let split := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
    let χ := stackFiniteLocallyFree_pullback q (torusCharacterLine split (Finsupp.single ⟨0⟩ 1))
    ∀ (hχ : ∀ x t, (χ.pullback x).rank t = 1),
    (∀ (K : Type) [Field K] (x : V.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      let y := (Pseudofunctor.CoGrothendieck.map ((V.W.inclusionOver Y).left.vcomp k)).obj
        ⟨Spec (CommRingCat.of K), x⟩
      let R := TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Q.X.toSchPseudofunctor Q.X.isGroupoid)
      ∀ (m : ℕ), 0 < m → ∀ (a : ℤ), a ≠ 0 →
      ∀ (b : (stackLineNatPow L m).carrier.val.obj (op y)) (v : χ.carrier.val.obj (op y)),
        b ≠ 0 → v ≠ 0 →
        (∀ (F : Type) [Field F] (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
          let w : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
          ∀ f g : w ⟶ y, ∃ u : (R.obj.obj (op w))ˣ,
            (stackLineNatPow L m).carrier.val.map g.op b =
              (u ^ a).val • (stackLineNatPow L m).carrier.val.map f.op b ∧
            χ.carrier.val.map g.op v = u.val • χ.carrier.val.map f.op v) →
        ∃ (n : ℕ) (c : K), 0 < n ∧ c ≠ 0 ∧
      (∀ (F : Type) [Field F] (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
        let w : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
        ∀ f g : w ⟶ y, ∃ l r : K →+* F, ∃ t : Fˣ,
          f.base = Spec.map (CommRingCat.ofHom l) ∧ g.base = Spec.map (CommRingCat.ofHom r) ∧
          χ.carrier.val.map g.op v = specSectionScalar (Q := Q.X) z t.val • χ.carrier.val.map f.op v ∧
          l c * t.val ^ n = r c)) →
    letI := dmFiniteTypeProperStacks.pointsTopology Q.X
      ∃ Z : Set (dmFiniteTypeProperStacks.points Q.X), IsClosed Z ∧ Z ⊂ C ∧
        ((∀ (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
          (g : StackInGroupoids.Hom X.X Q.X),
          Set.range (stackPointsMap g) ⊆ C \ Z →
          letI := etaleModuleHasRank_one_isInvertible _
            (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g χ) 1
              (stackFiniteLocallyFree_pullback_rank g χ 1 hχ))
          ∀ (m : ℤ) (x : rationalChowGroup X.X m),
            firstChernChowOperation X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g χ)) m x = 0) ∨
         (∀ (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
          (g : StackInGroupoids.Hom X.X Q.X),
          Set.range (stackPointsMap g) ⊆ C \ Z →
          letI := etaleModuleHasRank_one_isInvertible _
            (stackFiniteLocallyFree_toEtale_hasRank hX.1 (stackFiniteLocallyFree_pullback g L) 1
              (stackFiniteLocallyFree_pullback_rank g L 1 hL))
          ∀ (m : ℤ) (x : rationalChowGroup X.X m),
            firstChernChowOperation X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L)) m x = 0)) := by
  intro split χ hχ hfield
  let _ := splitTorus_isAffineHom (K := ℂ) 1
  let _ := splitTorus_flat (K := ℂ) 1
  let _ := splitTorus_locallyOfFinitePresentation (K := ℂ) 1
  let _ := splitTorus_smooth (k := ℂ) 1
  have hs := isRepresentableWith_fst_of_isTwoCartesian sq
    (trivialTorsorMap_isRepresentableWith T t ht).1
  have hsur := isRepresentableWith_fst_of_isTwoCartesian sq
    (trivialTorsorMap_isRepresentableWith T t ht).2
  obtain ⟨m, hm, B, hB, hd, T_B, hTB, frame⟩ :=
    exists_denseOpen_stackLineNatPow Y V k L hL
  let M := fun a : ℤ => if a = 0 then stackLineNatPow L m else stackLineNatPow χ a.natAbs
  have hM : ∀ a (x : Q.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((M a).pullback x).rank t = 1 := by
    intro a
    unfold M
    split
    · exact stackLineNatPow_rank_one L hL m
    · exact stackLineNatPow_rank_one χ hχ _
  refine contact_infinite_spread Y Q k hs hsur V C hV B hB hd T_B hTB M hM hop hC χ L hχ hL ?_ ?_
  · intro a
    by_cases ha : a = 0
    · exact Or.inr ⟨m, hm, ite_eq_left ha⟩
    · exact Or.inl ⟨_, Int.natAbs_pos.mpr ha, ite_eq_right ha⟩
  intro U j K _ x y
  obtain ⟨a,b,v,hb,hv,htrans⟩ := torus_orbit_frame_weight Y Q k q t sq ht V C hV
    (stackLineNatPow L m) (stackLineNatPow_rank_one L hL m) B hB hd T_B hTB frame K x
  by_cases ha : a = 0
  · refine ⟨0, ?_⟩
    have hzero : M 0 = stackLineNatPow L m := ite_eq_left rfl
    rw [hzero]
    refine ⟨b, hb, ?_⟩
    intro F _ z w f g
    obtain ⟨u, hu, _⟩ := htrans F z f g
    rw [ha, zpow_zero, Units.val_one, one_smul] at hu
    exact hu.symm
  let xV := (U.2.left.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj x
  have hcrit := hfield K xV m hm a ha b (v 1) hb (hv 1)
  have hc := hcrit (by
    intro F _ z w f g
    obtain ⟨u, hu, hvu⟩ := htrans F z f g
    refine ⟨u,hu,?_⟩
    have e := hvu 1
    rw [zpow_one] at e
    exact e)
  obtain ⟨n,c,hn,hc0,hscale⟩ := hc
  refine ⟨(n : ℤ), ?_⟩
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnM : M n = stackLineNatPow χ n := by
    unfold M
    rw [ite_eq_right hn0, Int.natAbs_natCast]
  rw [hnM]
  exact stackLineNatPow_field_weight Q.X χ hχ K y.fiber n c hc0 (v 1) (hv 1) hscale

end HodgeAtoms.Stack
