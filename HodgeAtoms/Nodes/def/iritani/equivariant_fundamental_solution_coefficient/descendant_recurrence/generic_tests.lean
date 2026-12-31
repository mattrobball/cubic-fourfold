module

public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.quotient_preimage_irreducible
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.dense_power
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.mixed_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.saturated_open_quotient
public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- On an integral inverse image in a torus square, a positive power and a character
twist suffice to trivialize a line on integral tests over a relatively open stratum. -/
theorem exists_generic_twist_integral_tests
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
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) k)
    (hu : IsRepresentableWith (HoldsViaSome @Surjective) k)
    (hop : @IsOpenMap _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
      (dmFiniteTypeProperStacks.pointsTopology Q.X) (stackPointsMap k))
    (hC : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Q.X) C) :
    let split := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
    let L : {m : ℕ // 0 < m} × ℤ → StackFiniteLocallyFreeModule Q.X := fun r =>
      stackFiniteLocallyFree_tensor (stackLineNatPow P r.1.1)
        (stackFiniteLocallyFree_pullback q
          (torusCharacterLine split (Finsupp.single ⟨0⟩ (-r.2))))
    ∃ (Z : Set (dmFiniteTypeProperStacks.points Q.X)) (r : {m : ℕ // 0 < m} × ℤ),
      @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Q.X) Z ∧ Z ⊂ C ∧
      ∀ (X : StackOver S) (g : StackInGroupoids.Hom X.X Q.X),
        Set.range (stackPointsMap g) ⊆ C \ Z →
        ∀ W : IntegralClosedSubstack X,
          Nonempty ((stackFiniteLocallyFree_pullback (W.W.inclusionOver X).left
            (stackFiniteLocallyFree_pullback g (L r))).carrier ≅
            (stackFiniteLocallyFree_unit (W.W.toStackOver X).X).carrier) := by
  intro split L
  obtain ⟨m, hm, B, hB, hd, T_B, hTB, frame⟩ :=
    exists_denseOpen_stackLineNatPow Y V k P hP
  have hpow := stackLineNatPow_rank_one P hP m
  obtain ⟨a, A, T_Z, ho, hn, hsat, hTZ, s, hnat, hinv, hnz⟩ :=
    exists_mixed_line_invariant_section Y Q k q t sq ht V C hV
      (stackLineNatPow P m) hpow B hB hd T_B hTB frame
  let r : {m : ℕ // 0 < m} × ℤ := (⟨m, hm⟩, a)
  have hL : ∀ (x : Q.X.toSchPseudofunctor.CoGrothendieck) (u : x.base),
      ((L r).pullback x).rank u = 1 :=
    stackFiniteLocallyFree_tensor_rank_one _ _ 1 hpow
      (stackFiniteLocallyFree_pullback_rank q _ 1
        (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ (-a))))
  obtain ⟨Z, hz, hzc, htriv⟩ :=
    exists_closed_trivializing_integral_tests_of_saturated_open_section Y Q k
      hs
      hu hop V.W T_Z C hC hV
      A ho hn hsat hTZ (L r) hL s hnat hinv hnz
  exact ⟨Z, r, hz, hzc, htriv⟩

end HodgeAtoms.Stack
