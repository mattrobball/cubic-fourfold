module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_word_excision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_trivial
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fppf_cover_of_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.spread_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.saturated_open_quotient
public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry TopologicalSpace
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Invariant vectors of positive powers at field points suffice for the two
alternative Chern vanishings on a common relatively open stratum. -/
theorem contact_infinite_spread
    (Y Q : StackOver (Spec (CommRingCat.of ℂ))) (k : StackInGroupoids.Hom Y.X Q.X)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) k)
    (hsur : IsRepresentableWith (HoldsViaSome @Surjective) k)
    (V : IntegralClosedSubstack Y)
    (C : Set (dmFiniteTypeProperStacks.points Q.X))
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (B : Set (dmFiniteTypeProperStacks.points V.W.toStack))
    (hB : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) B)
    (hd : @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) B)
    (T_B : ClosedSubstack V.W.toStack)
    (hTB : ∀ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
      T_B.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∉ B)
    (M : ℤ → StackFiniteLocallyFreeModule Q.X)
    (hM : ∀ a (x : Q.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((M a).pullback x).rank t = 1)
    (hop : @IsOpenMap _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
      (dmFiniteTypeProperStacks.pointsTopology Q.X) (stackPointsMap k))
    (hC : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Q.X) C)
    (χ L : StackFiniteLocallyFreeModule Q.X)
    (hχ : ∀ x t, (χ.pullback x).rank t = 1)
    (hL : ∀ x t, (L.pullback x).rank t = 1)
    (htype : ∀ a, (∃ m : ℕ, 0 < m ∧ M a = stackLineNatPow χ m) ∨
      (∃ m : ℕ, 0 < m ∧ M a = stackLineNatPow L m))
    (hv :
    let U := T_B.openComplement (V.W.toStackOver Y)
    let j := (U.2.left.vcomp (V.W.inclusionOver Y).left).vcomp k
    ∀ (K : Type) [Field K] (x : U.1.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      let y := (Pseudofunctor.CoGrothendieck.map j).obj ⟨Spec (CommRingCat.of K), x⟩
      ∃ (a : ℤ) (s : (M a).carrier.val.obj (op y)), s ≠ 0 ∧
        ∀ (F : Type) [Field F] (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
          let w : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
          ∀ f g : w ⟶ y, (M a).carrier.val.map f.op s = (M a).carrier.val.map g.op s) :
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
  let _ := dmFiniteTypeProperStacks.pointsTopology Q.X
  obtain ⟨a, A, T_Z, ho, hn, hsat, hTZ, s, hnat, hinv, hnz⟩ :=
    spread_generic_invariant_section Y Q k hs hsur V C hV B hB hd T_B hTB M hM hv
  obtain ⟨Z, hz, hzc, htriv⟩ :=
    exists_closed_trivializing_integral_tests_of_saturated_open_section Y Q k
      hs hsur hop V.W T_Z C hC hV A ho hn hsat hTZ (M a) (hM a) s hnat hinv hnz
  refine ⟨Z, hz, hzc, ?_⟩
  have kill (P : StackFiniteLocallyFreeModule Q.X)
      (hr : ∀ z t, (P.pullback z).rank t = 1)
      (m : ℕ) (hm : 0 < m) (e : M a = stackLineNatPow P m)
      (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
      (g : StackInGroupoids.Hom X.X Q.X) (hg : Set.range (stackPointsMap g) ⊆ C \ Z)
      [iM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g P))]
      (d : ℤ) (x : rationalChowGroup X.X d) :
      firstChernChowOperation X hX
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g P)) d x = 0 := by
    have hw := htriv X g hg
    rw [e] at hw
    have hrm := stackFiniteLocallyFree_pullback_rank g _ 1 (stackLineNatPow_rank_one P hr m)
    let := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 _ 1 hrm)
    have hz := firstChernChowOperation_stackLineNatPow X hX g P hr m d x
    rw [firstChernChowOperation_zero_of_integral_trivial X hX _ hrm hw d,
      LinearMap.zero_apply] at hz
    exact (smul_eq_zero.mp hz.symm).resolve_left (by exact_mod_cast hm.ne')
  rcases htype a with ⟨m, hm, e⟩ | ⟨m, hm, e⟩
  · left
    intro X hX g hg d x
    let := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 _ 1 (stackFiniteLocallyFree_pullback_rank g χ 1 hχ))
    exact kill χ hχ m hm e X hX g hg d x
  · right
    intro X hX g hg d x
    let := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hX.1 _ 1 (stackFiniteLocallyFree_pullback_rank g L 1 hL))
    exact kill L hL m hm e X hX g hg d x

end HodgeAtoms.Stack
