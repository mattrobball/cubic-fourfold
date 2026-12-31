module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import StacksFrontier.AlgebraicGeometry.SheafInternalHom.Basic
public import StacksFrontier.AlgebraicGeometry.TensorPowers.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_euler_degree_tensor_add
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.normalization_h1_finite
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.proper_coherent_finite

public section

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open Stacks.TensorPowers (natTensorPow)

universe u

namespace HodgeAtoms

attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory

/-- The `m`-th tensor power of a line bundle, taken in the monoidal category of sheaves of
modules, is again a line bundle, with class the `m`-th power of the class. -/
@[blueprint "HodgeAtoms.exists_invertibleSheaf_natTensorPow"]
theorem exists_invertibleSheaf_natTensorPow {X : Scheme.{u}} (L : InvertibleSheaf X) (m : ℕ) :
    ∃ N : InvertibleSheaf X, Nonempty (natTensorPow L.obj m ≅ N.obj) ∧
      LineBundleClass.mk N = LineBundleClass.mk L ^ m := by
  induction m with
  | zero =>
    refine ⟨InvertibleSheaf.trivial X, ⟨?_⟩, by rw [LineBundleClass.mk_trivial, pow_zero]⟩
    exact (Stacks.SheafInternalHom.sheafifyCounitIso X.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)).app
        (SheafOfModules.unit _) ≪≫ (TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf).symm ≪≫
        eqToIso (InvertibleSheaf.trivial_obj X).symm
  | succ m ih =>
    obtain ⟨N, ⟨e⟩, hN⟩ := ih
    refine ⟨N.tensorProduct L, ⟨?_⟩, by
      rw [LineBundleClass.mk_tensorProduct, hN, pow_succ]⟩
    exact whiskerRightIso e L.obj ≪≫
      (Stacks.SheafInternalHom.tensorLeftIso X.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) N.obj).app L.obj ≪≫
      Stacks.SheafOfModules.Tensor.sheafTensorObjIso _ N.obj L.obj ≪≫
      (TauCeti.SheafOfModules.tensorProductIso X.sheaf N.obj L.obj).symm ≪≫
      eqToIso (InvertibleSheaf.tensorProduct_obj N L).symm

/-- On an integral proper curve, the degree of the pullback of a line bundle whose class is an
`m`-th power is `m` times the degree of the pullback of the base class. -/
@[blueprint "HodgeAtoms.eulerDegree_pullback_of_mk_eq_pow"]
theorem eulerDegree_pullback_of_mk_eq_pow (K : Type u) [Field K] {W X : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral W] [W.Over (Spec (.of K))] [IsProper (W ↘ Spec (.of K))]
    [RelativeDimensionLE 1 (W ↘ Spec (.of K))]
    [FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial W).obj 0)]
    [FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial W).obj 1)]
    (f : W ⟶ X) (L N : InvertibleSheaf X) (m : ℕ)
    (h : LineBundleClass.mk N = LineBundleClass.mk L ^ m) :
    InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback f).obj N) =
      (m : ℤ) * InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback f).obj L) := by
  have key : ∀ k : ℕ, LineBundleClass.eulerDegree K
      (LineBundleClass.pullback f (LineBundleClass.mk L ^ k)) =
      (k : ℤ) * LineBundleClass.eulerDegree K
        (LineBundleClass.pullback f (LineBundleClass.mk L)) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, LineBundleClass.pullback_one, LineBundleClass.eulerDegree_one]
      simp
    | succ k ih =>
      rw [pow_succ, LineBundleClass.pullback_mul,
        LineBundleClass.eulerDegree_mul_of_isIntegral K, ih]
      push_cast
      ring
  have := key m
  rwa [← h, LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
    LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk] at this

/-- On a prestable curve over a field, the degree of a line bundle whose class is an `m`-th power
is `m` times the degree of the base class. The curve may be reducible. -/
@[blueprint "HodgeAtoms.eulerDegree_of_mk_eq_pow_of_prestable"]
theorem eulerDegree_of_mk_eq_pow_of_prestable (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))]
    (L N : InvertibleSheaf X) (m : ℕ)
    (h : LineBundleClass.mk N = LineBundleClass.mk L ^ m) :
    InvertibleSheaf.eulerDegree K N = (m : ℤ) * InvertibleSheaf.eulerDegree K L := by
  let P : PointedPrestableFamily (Spec (.of K)) 0 :=
    { total := X
      toBase := X ↘ Spec (.of K)
      marking := Fin.elim0
      marking_comp_toBase := fun i => i.elim0
      pairwise_disjoint_range := fun i => i.elim0
      range_marking_subset_smoothLocus := fun i => i.elim0 }
  letI : P.total.Over (Spec (.of K)) := inferInstanceAs (X.Over (Spec (.of K)))
  have key : ∀ k : ℕ, ∀ M : InvertibleSheaf X,
      LineBundleClass.mk M = LineBundleClass.mk L ^ k →
      InvertibleSheaf.eulerDegree K M = (k : ℤ) * InvertibleSheaf.eulerDegree K L := by
    intro k
    induction k with
    | zero =>
      intro M hM
      rw [← LineBundleClass.eulerDegree_mk, hM, pow_zero, LineBundleClass.eulerDegree_one]
      simp
    | succ k ih =>
      intro M hM
      obtain ⟨N', -, hN'⟩ := exists_invertibleSheaf_natTensorPow L k
      have hM' : LineBundleClass.mk M = LineBundleClass.mk (N'.tensorProduct L) := by
        rw [LineBundleClass.mk_tensorProduct, hN', hM, pow_succ]
      obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hM'
      rw [InvertibleSheaf.eulerDegree_congr K e]
      have hadd : InvertibleSheaf.eulerDegree K (N'.tensorProduct L) =
          InvertibleSheaf.eulerDegree K N' + InvertibleSheaf.eulerDegree K L :=
        stableMapPolarization_eulerDegree_tensorAdd K 0 P N' L
      rw [hadd, ih N' hN']
      push_cast
      ring
  exact key m N h

/-- If a line bundle has nonnegative degree on the normalization of every irreducible component
of every geometric fibre of a prestable family, then so does every line bundle whose class is a
power of its class. -/
@[blueprint "HodgeAtoms.componentDegree_nonneg_of_mk_eq_pow"]
theorem componentDegree_nonneg_of_mk_eq_pow {C S : Scheme.{u}} (π : C ⟶ S) [PrestableFamily π]
    (L N : InvertibleSheaf C) (m : ℕ)
    (h : LineBundleClass.mk N = LineBundleClass.mk L ^ m)
    (hnonneg : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K
          ((InvertibleSheaf.pullback ν).obj ((InvertibleSheaf.pullback
            (pullback.fst π s)).obj L))) :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K
          ((InvertibleSheaf.pullback ν).obj ((InvertibleSheaf.pullback
            (pullback.fst π s)).obj N)) := by
  intro K _ _ s v hv
  dsimp only
  have h0 := hnonneg K s v hv
  dsimp only at h0
  set ν := ((pullback π s).fromSpecResidueField hv.1.genericPoint).fromNormalization with hνdef
  letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
  letI : ((pullback π s).fromSpecResidueField hv.1.genericPoint).normalization.Over
      (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
  haveI : IsFinite ν :=
    isFinite_fromNormalization_fromSpecResidueField K (pullback.snd π s) hv.1.genericPoint
  haveI : IsProper (((pullback π s).fromSpecResidueField hv.1.genericPoint).normalization ↘
      Spec (.of K)) :=
    inferInstanceAs (IsProper (ν ≫ (pullback.snd π s)))
  haveI : RelativeDimensionLE 0 ν := inferInstance
  haveI : RelativeDimensionLE 1 (pullback.snd π s) := inferInstance
  haveI : RelativeDimensionLE 1
      (((pullback π s).fromSpecResidueField hv.1.genericPoint).normalization ↘
        Spec (.of K)) :=
    RelativeDimensionLE.comp (d := 0) (e := 1) ν (pullback.snd π s)
  haveI : FiniteDimensional K (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial
        ((pullback π s).fromSpecResidueField hv.1.genericPoint).normalization).obj 1) :=
    finiteDimensional_cohomology_one_normalization_fromSpecResidueField K
      (pullback.snd π s) hv.1.genericPoint
  haveI : FiniteDimensional K (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial
        ((pullback π s).fromSpecResidueField hv.1.genericPoint).normalization).obj 0) :=
    finiteDimensional_cohomology_of_isProper K _ _ 0
  have h' : LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.fst π s)).obj N) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.fst π s)).obj L) ^ m := by
    have hpow : ∀ k : ℕ, LineBundleClass.pullback (pullback.fst π s)
        (LineBundleClass.mk L ^ k) =
        LineBundleClass.pullback (pullback.fst π s) (LineBundleClass.mk L) ^ k := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, LineBundleClass.pullback_one]
      | succ k ih => rw [pow_succ, pow_succ, LineBundleClass.pullback_mul, ih]
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, h, hpow]
  rw [eulerDegree_pullback_of_mk_eq_pow K ν _ _ m h']
  exact mul_nonneg (Int.natCast_nonneg m) h0

end HodgeAtoms
