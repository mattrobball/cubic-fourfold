module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_general_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_push_basis_eq_image_cycle
import TauCeti.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

universe u

/-- Projection formula over any field: for a proper morphism `f : V ⟶ W` of schemes proper
over `K`, an invertible sheaf `M` on `W` and a one-cycle `z` on `V`,
`M · f_* z = f^* M · z`. -/
@[blueprint "proper_cycle_pairing_projection_formula"]
theorem properCyclePairing_projection_formula
    {K : Type u} [Field K] {V W : Scheme.{u}}
    {v : V ⟶ Spec (.of K)} {w : W ⟶ Spec (.of K)} [IsProper v] [IsProper w]
    (f : V ⟶ W) [IsProper f] (hbase : f ≫ w = v)
    (M : InvertibleSheaf W) (z : oneCycleGroup V) :
    letI : DecidableEq V := Classical.decEq _
    letI : DecidableEq W := Classical.decEq _
    oneCyclePairing w M
        ⟨AlgebraicCycle.map f (fun x : V => Order.height x) (fun y : W => Order.height y) z.1,
          properCycleMap_support f hbase z⟩ =
      oneCyclePairing v ((InvertibleSheaf.pullback f).obj M) z := by
  classical
  letI : DecidableEq V := Classical.decEq V
  letI : DecidableEq W := Classical.decEq W
  letI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace v
  letI : V.Over (Spec (CommRingCat.of K)) := ⟨v⟩
  letI : W.Over (Spec (CommRingCat.of K)) := ⟨w⟩
  haveI : IsProper (W ↘ Spec (CommRingCat.of K)) := inferInstanceAs (IsProper w)
  let pushHom :
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V →+
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup W := by
    refine {
      toFun := fun z => ⟨
        AlgebraicCycle.map f (fun x : V => Order.height x)
          (fun y : W => Order.height y) z.1,
        properCycleMap_support f hbase z⟩,
      map_zero' := by
        apply Subtype.ext
        ext y
        simp [AlgebraicCycle.map, Function.locallyFinsupp.map],
      map_add' := by
        intro z w
        apply Subtype.ext
        exact AlgebraicGeometry.AlgebraicCycle.map_add f
          (fun x : V => Order.height x) (fun y : W => Order.height y) z.1 w.1
    }
  have hbasis : ∀ (a : {y : V // Order.height y = 1}),
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing w M).comp pushHom
          ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm (Finsupp.single a 1)) =
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing v ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)
          ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm (Finsupp.single a 1)) := by
    intro a
    obtain ⟨C, hO, hC, i, hic, hf, hg⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.exists_integral_curve_representative v a.1 a.2
    letI : C.Over (Spec (CommRingCat.of K)) := hO
    letI : C.IsCurveOver K := hC
    letI : IsClosedImmersion i := hic
    haveI : IsNoetherian C := isNoetherian_of_finiteType (C ↘ Spec (CommRingCat.of K))
    have hg' : (i ≫ f) ≫ (W ↘ Spec (CommRingCat.of K)) = (C ↘ Spec (CommRingCat.of K)) := by
      show (i ≫ f) ≫ w = (C ↘ Spec (CommRingCat.of K))
      rw [Category.assoc, hbase, hf]
    have hpush : pushHom ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm (Finsupp.single a 1)) =
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle (i ≫ f) := by
      apply Subtype.ext
      exact properCyclePairing_pushBasis_eq_imageCycle (k := K) f a.1 a.2 C i hg
    have hdeg : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (i ≫ f)).obj M).eulerDegree K =
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)).eulerDegree K := by
      have hm : TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (i ≫ f)).obj M) =
          TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)) := by
        rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
          ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
          ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
          TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp]
      have hh := congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree K) hm
      simpa only [TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] using hh
    calc
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing w M).comp pushHom ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm (Finsupp.single a 1))
          = HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing w M (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle (i ≫ f)) := by
            rw [AddMonoidHom.comp_apply, hpush]
      _ = ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (i ≫ f)).obj M).eulerDegree K :=
            properCyclePairing_generalImageCyclePairing (k := K) (i ≫ f) hg' M
      _ = ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)).eulerDegree K :=
            hdeg
      _ = HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing v ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)
            ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm (Finsupp.single a 1)) :=
            (HodgeAtoms.oneCyclePairing_single_eq_eulerDegree v _ a.1 a.2 C i hf hg).symm
  have hkey : ∀ (g : {y : V // Order.height y = 1} →₀ ℤ),
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing w M).comp pushHom ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm g) =
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing v ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)
          ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V).symm g) := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | single a n =>
      have hsmul : Finsupp.single a n = n • (Finsupp.single a 1) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, AddMonoidHom.map_zsmul, AddMonoidHom.map_zsmul]
      exact congrArg (n • ·) (hbasis a)
  have hkey2 := hkey ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V) z)
  rw [LinearEquiv.symm_apply_apply] at hkey2
  show (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing w M).comp pushHom z =
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing v ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M) z
  exact hkey2

end HodgeAtoms.BlowupCoefficientRings
