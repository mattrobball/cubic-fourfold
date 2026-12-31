module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite
import Hironaka.AnalyticSpace.KSpace
import Oka.Algebra.Category.ModuleCat.Sheaf.Colimits

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

universe u

/-- The degree pairing of invertible sheaves with one-cycles on a scheme proper over a field
factors through an additive homomorphism from the Picard group. -/
@[blueprint "one_cycle_pairing_picard_hom"]
theorem oneCyclePairing_picardHom
    {k : Type u} [Field k] {V : Scheme.{u}} (f : V ⟶ Spec (.of k)) [IsProper f] :
    ∃ φ : Additive (LineBundleClass V) →+ (oneCycleGroup V →+ ℤ),
      ∀ L : InvertibleSheaf V, φ (Additive.ofMul (LineBundleClass.mk L)) = oneCyclePairing f L := by
  classical
  have hIso : ∀ L M : InvertibleSheaf V, Nonempty (L.obj ≅ M.obj) →
      oneCyclePairing f L = oneCyclePairing f M := by
    intro L M h
    haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace f
    have hclass : LineBundleClass.mk L = LineBundleClass.mk M :=
      LineBundleClass.mk_eq_mk_iff.mpr h
    have hbasis : ∀ y : {x : V // Order.height x = 1},
        oneCyclePairing f L ((curveEquivalence V).symm (Finsupp.single y 1)) =
        oneCyclePairing f M ((curveEquivalence V).symm (Finsupp.single y 1)) := by
      intro y
      obtain ⟨C, hO, hC, i, hi, hif, hg⟩ := exists_integral_curve_representative f y.1 y.2
      letI : C.Over (Spec (.of k)) := hO
      haveI : C.IsCurveOver k := hC
      haveI : IsClosedImmersion i := hi
      rw [HodgeAtoms.oneCyclePairing_single_eq_eulerDegree f L y.1 y.2 C i hif hg,
        HodgeAtoms.oneCyclePairing_single_eq_eulerDegree f M y.1 y.2 C i hif hg]
      have h1 : LineBundleClass.eulerDegree k (LineBundleClass.pullback i (LineBundleClass.mk L))
          = ((InvertibleSheaf.pullback i).obj L).eulerDegree k := by
        rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
      have h2 : LineBundleClass.eulerDegree k (LineBundleClass.pullback i (LineBundleClass.mk M))
          = ((InvertibleSheaf.pullback i).obj M).eulerDegree k := by
        rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
      rw [← h1, ← h2, hclass]
    apply AddMonoidHom.ext
    intro z
    obtain ⟨g, rfl⟩ := (curveEquivalence V).symm.surjective z
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single y n =>
      have hsn : Finsupp.single y n = n • Finsupp.single y (1 : ℤ) := by simp
      rw [hsn]
      simp only [map_smul, map_zsmul, hbasis y]
  have hZero : oneCyclePairing f (InvertibleSheaf.trivial V) = 0 := by
    haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace f
    have hbasis : ∀ y : {x : V // Order.height x = 1},
        oneCyclePairing f (InvertibleSheaf.trivial V)
          ((curveEquivalence V).symm (Finsupp.single y 1)) = (0 : ℤ) := by
      intro y
      obtain ⟨C, hO, hC, i, hi, hif, hg⟩ := exists_integral_curve_representative f y.1 y.2
      letI : C.Over (Spec (.of k)) := hO
      haveI : C.IsCurveOver k := hC
      haveI : IsClosedImmersion i := hi
      rw [HodgeAtoms.oneCyclePairing_single_eq_eulerDegree f _ y.1 y.2 C i hif hg]
      have h1 : LineBundleClass.eulerDegree k
          (LineBundleClass.pullback i (LineBundleClass.mk (InvertibleSheaf.trivial V)))
          = ((InvertibleSheaf.pullback i).obj (InvertibleSheaf.trivial V)).eulerDegree k := by
        rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
      rw [← h1, LineBundleClass.mk_trivial, LineBundleClass.pullback_one,
        LineBundleClass.eulerDegree_one]
    apply AddMonoidHom.ext
    intro z
    show oneCyclePairing f (InvertibleSheaf.trivial V) z = (0 : ℤ)
    obtain ⟨g, rfl⟩ := (curveEquivalence V).symm.surjective z
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, ha, hb]
      ring
    | single y n =>
      have hsn : Finsupp.single y n = n • Finsupp.single y (1 : ℤ) := by simp
      rw [hsn]
      simp only [map_smul, map_zsmul, hbasis y, smul_zero]
  have hAdd : ∀ L M : InvertibleSheaf V,
      oneCyclePairing f (InvertibleSheaf.tensorProduct L M) =
        oneCyclePairing f L + oneCyclePairing f M := by
    intro L M
    haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace f
    have hbasis : ∀ y : {x : V // Order.height x = 1},
        oneCyclePairing f (InvertibleSheaf.tensorProduct L M)
          ((curveEquivalence V).symm (Finsupp.single y 1)) =
        oneCyclePairing f L ((curveEquivalence V).symm (Finsupp.single y 1)) +
        oneCyclePairing f M ((curveEquivalence V).symm (Finsupp.single y 1)) := by
      intro y
      obtain ⟨C, hO, hC, i, hi, hif, hg⟩ := exists_integral_curve_representative f y.1 y.2
      letI : C.Over (Spec (.of k)) := hO
      haveI : C.IsCurveOver k := hC
      haveI : IsClosedImmersion i := hi
      rw [HodgeAtoms.oneCyclePairing_single_eq_eulerDegree f
          (InvertibleSheaf.tensorProduct L M) y.1 y.2 C i hif hg,
        HodgeAtoms.oneCyclePairing_single_eq_eulerDegree f L y.1 y.2 C i hif hg,
        HodgeAtoms.oneCyclePairing_single_eq_eulerDegree f M y.1 y.2 C i hif hg]
      haveI : AlgebraicGeometry.IsNoetherian C := Scheme.IsCurveOver.isNoetherian k C
      have hdim : topologicalKrullDim C = 1 := hC.topologicalKrullDim_eq_one
      haveI : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
        (relativeDimensionLE_iff_of_field _).mpr (by exact_mod_cast hdim.le)
      have hCoh : SheafOfModules.IsCoherent (InvertibleSheaf.trivial C).obj :=
        HodgeAtoms.qc_finite_type_is_coherent_module (InvertibleSheaf.trivial C).obj
      haveI : FiniteDimensional k
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) :=
        HodgeAtoms.proper_coherent_cohomology_finite k C (C ↘ Spec (.of k)) hdim.le
          _ hCoh 0
      haveI : FiniteDimensional k
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
        HodgeAtoms.proper_coherent_cohomology_finite k C (C ↘ Spec (.of k)) hdim.le
          _ hCoh 1
      have stepTensor : LineBundleClass.eulerDegree k
          (LineBundleClass.pullback i
            (LineBundleClass.mk (InvertibleSheaf.tensorProduct L M)))
          = ((InvertibleSheaf.pullback i).obj
            (InvertibleSheaf.tensorProduct L M)).eulerDegree k := by
        rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
      have stepL : LineBundleClass.eulerDegree k
          (LineBundleClass.pullback i (LineBundleClass.mk L))
          = ((InvertibleSheaf.pullback i).obj L).eulerDegree k := by
        rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
      have stepM : LineBundleClass.eulerDegree k
          (LineBundleClass.pullback i (LineBundleClass.mk M))
          = ((InvertibleSheaf.pullback i).obj M).eulerDegree k := by
        rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
      rw [← stepTensor, ← stepL, ← stepM, LineBundleClass.mk_tensorProduct,
        LineBundleClass.pullback_mul, LineBundleClass.eulerDegree_mul_of_isIntegral]
    apply AddMonoidHom.ext
    intro z
    show oneCyclePairing f (InvertibleSheaf.tensorProduct L M) z =
      oneCyclePairing f L z + oneCyclePairing f M z
    obtain ⟨g, rfl⟩ := (curveEquivalence V).symm.surjective z
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, ha, hb]
      ring
    | single y n =>
      have hsn : Finsupp.single y n = n • Finsupp.single y (1 : ℤ) := by simp
      rw [hsn]
      simp only [map_smul, map_zsmul, hbasis y, smul_add]
  let Pair : LineBundleClass V → (oneCycleGroup V →+ ℤ) :=
    LineBundleClass.lift (fun L => oneCyclePairing f L) (fun L M h => hIso L M h)
  have hPairMk : ∀ L, Pair (LineBundleClass.mk L) = oneCyclePairing f L :=
    fun L => LineBundleClass.lift_mk L
  have hPairOne : Pair (1 : LineBundleClass V) = 0 := by
    rw [← LineBundleClass.mk_trivial, hPairMk]
    exact hZero
  have hPairMul : ∀ a b : LineBundleClass V, Pair (a * b) = Pair a + Pair b := by
    intro a b
    obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective (X := V) a
    obtain ⟨M, rfl⟩ := LineBundleClass.mk_surjective (X := V) b
    rw [← LineBundleClass.mk_tensorProduct, hPairMk, hPairMk, hPairMk, hAdd]
  refine ⟨{
    toFun := fun a => Pair a.toMul
    map_zero' := by
      show Pair (1 : LineBundleClass V) = 0
      exact hPairOne
    map_add' := by
      intro a b
      show Pair ((a + b).toMul) = Pair a.toMul + Pair b.toMul
      rw [toMul_add, hPairMul]
  }, ?_⟩
  intro L
  exact hPairMk L

end HodgeAtoms.BlowupCoefficientRings
