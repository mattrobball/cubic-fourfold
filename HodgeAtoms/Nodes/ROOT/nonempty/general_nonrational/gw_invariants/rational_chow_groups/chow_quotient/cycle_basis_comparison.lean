module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_cycles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_unique_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_cycle_group_dm_stack
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TensorProduct

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

open Classical in
/-- Identify the two cycle spaces before imposing rational equivalence. -/
@[blueprint "stack_rational_cycle_basis_comparison"]
theorem rationalCycleBasisComparison {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (k : ℤ) :
    ∃ e : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ≃ₗ[ℚ] (ℚ ⊗[ℤ] cyclesOfDimension X.X k),
      ∀ (W : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.1.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t →
      IsRepresentableWith (HoldsViaSome @Surjective) t →
      ∃ (ξ : StackPoints X.X) (α : cyclesOfDimension X.X k),
        closure {ξ} = Set.range (StackPoints.ofScheme
          (t.vcomp (ClosedSubstack.inclusionOver X W.1.W).left)) ∧
        (∀ η : StackPoints X.X, closure {η} = closure {ξ} → η = ξ) ∧
        (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints X.X)) ℤ) =
          Function.locallyFinsuppWithin.single ξ 1 ∧
        e (Finsupp.single W 1) = (1 : ℚ) ⊗ₜ[ℤ] α := by
  classical
  let : CompactSpace (StackPoints X.X) :=
    ((finite_type_atlas_criterion X hX.1.isAlgebraicStack).2
      inferInstance inferInstance).1 hX.2.2 |>.2
  let gen : IntegralClosedSubstack X → StackPoints X.X :=
    fun W => Classical.choose (rationalCycleBasisGenericPoint X hX W)
  have hgen : ∀ (W : IntegralClosedSubstack X) (U : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t →
      IsRepresentableWith (HoldsViaSome @Surjective) t →
      closure {gen W} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)) :=
    fun W => Classical.choose_spec (rationalCycleBasisGenericPoint X hX W)
  let S := {W : IntegralClosedSubstack X //
    W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
  let P := {ξ : StackPoints X.X //
    ∃ m : ℕ, @Order.height _ (specializationPreorder (StackPoints X.X)) ξ = m ∧ (m : ℤ) = k}
  have hg_mem : ∀ W : S,
      ∃ m : ℕ, @Order.height _ (specializationPreorder (StackPoints X.X))
        (gen W.1) = m ∧ (m : ℤ) = k := by
    intro W
    obtain ⟨U, t, ht, hts⟩ := W.1.etaleAtlas_exists
    rw [pointHeight_iff_substackDimension X hX k]
    refine ⟨W.1, U, t, ?_, ht, hts, ?_⟩
    · simp [W.2.2, W.2.1]
    · exact hgen W.1 U t ht hts
  let g : S → P := fun W => ⟨gen W.1, hg_mem W⟩
  have hg_bij : Function.Bijective g := by
    constructor
    · intro W₁ W₂ h
      have hgen_eq : gen W₁.1 = gen W₂.1 := congrArg Subtype.val h
      have hW : W₁.1 = W₂.1 := by
        refine rationalCycleBasisUniqueSubstack X hX W₁.1 W₂.1 (gen W₁.1) (hgen W₁.1) ?_
        intro U t ht hts
        rw [hgen_eq]
        exact hgen W₂.1 U t ht hts
      exact Subtype.ext hW
    · rintro ⟨ξ, hξ⟩
      have hk0 : 0 ≤ k := by
        rcases hξ with ⟨m, _, rfl⟩
        exact Nat.cast_nonneg m
      obtain ⟨W, U, t, hWdim, ht, hts, hcl⟩ :=
        (pointHeight_iff_substackDimension X hX k ξ).1 hξ
      have hWdim' : W.dimension = WithBot.some (Int.toNat k : ℕ∞) := by
        simpa [hk0] using hWdim
      refine ⟨⟨W, hWdim', hk0⟩, Subtype.ext ?_⟩
      show gen W = ξ
      exact rationalCycleBasisT0 X hX ξ (gen W) ((hgen W U t ht hts).trans hcl.symm)
  let eIdx : S ≃ P := Equiv.ofBijective g hg_bij
  let singleCycle (p : P) : cyclesOfDimension X.X k :=
    ⟨Function.locallyFinsuppWithin.single p.1 1, by
      intro x hx
      have hxp : x = p.1 := by
        by_contra hne
        exact hx (by simp [Function.locallyFinsuppWithin.single_apply, hne])
      subst hxp
      exact p.2⟩
  let fInt : (P →₀ ℤ) →ₗ[ℤ] cyclesOfDimension X.X k :=
    Finsupp.linearCombination ℤ singleCycle
  have hfInt_single : ∀ (p : P) (n : ℤ),
      (fInt (Finsupp.single p n) :
        Function.locallyFinsuppWithin (Set.univ : Set (StackPoints X.X)) ℤ) =
        Function.locallyFinsuppWithin.single p.1 n := by
    intro p n
    ext x
    change ((Finsupp.linearCombination ℤ singleCycle (Finsupp.single p n) :
      cyclesOfDimension X.X k) :
      Function.locallyFinsuppWithin (Set.univ : Set (StackPoints X.X)) ℤ) x = _
    rw [Finsupp.linearCombination_single]
    simp [singleCycle, Function.locallyFinsuppWithin.single_apply, Pi.single_apply]
  have hfInt_apply : ∀ (α : P →₀ ℤ) (p : P),
      (fInt α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints X.X)) ℤ) p.1 = α p := by
    intro α p
    induction α using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single q n =>
      rw [hfInt_single]
      simp [Function.locallyFinsuppWithin.single_apply, Finsupp.single_apply,
        Subtype.coe_inj, eq_comm]
  have hfInt_bij : Function.Bijective fInt := by
    constructor
    · intro a b hab
      exact Finsupp.ext fun p =>
        (hfInt_apply a p).symm.trans ((congrArg (fun c : cyclesOfDimension X.X k =>
          (c : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints X.X)) ℤ) p.1) hab).trans
          (hfInt_apply b p))
    · rintro ⟨c, hc⟩
      have hfin : (Function.support c).Finite := Function.locallyFinsupp.finite_support c
      have hmem : ∀ x ∈ hfin.toFinset,
          ∃ m : ℕ, @Order.height _ (specializationPreorder (StackPoints X.X)) x = m ∧
            (m : ℤ) = k :=
        fun x hx => hc (by simpa using hx)
      refine ⟨∑ x ∈ hfin.toFinset.attach, Finsupp.single ⟨x.1, hmem x.1 x.2⟩ (c x.1), ?_⟩
      apply Subtype.ext
      rw [map_sum]
      ext y
      simp only [AddSubmonoidClass.coe_finsetSum, Function.locallyFinsuppWithin.coe_sum,
        Finset.sum_apply, hfInt_single, Function.locallyFinsuppWithin.single_apply]
      rw [Finset.sum_attach hfin.toFinset (fun x => if y = x then c x else 0), Finset.sum_ite_eq]
      split_ifs with hy
      · rfl
      · exact (by simpa using hy : c y = 0).symm
  let eInt : (P →₀ ℤ) ≃ₗ[ℤ] cyclesOfDimension X.X k :=
    LinearEquiv.ofBijective fInt ⟨hfInt_bij.1, hfInt_bij.2⟩
  let toTensor : (S →₀ ℚ) →ₗ[ℚ] (ℚ ⊗[ℤ] (P →₀ ℤ)) :=
    Finsupp.lsum ℚ fun W =>
      { toFun := fun q => q ⊗ₜ[ℤ] Finsupp.single (eIdx W) 1
        map_add' := fun q₁ q₂ => TensorProduct.add_tmul q₁ q₂ _
        map_smul' := fun r q => by simp [TensorProduct.smul_tmul'] }
  let fromTensor : (ℚ ⊗[ℤ] (P →₀ ℤ)) →ₗ[ℚ] (S →₀ ℚ) :=
    AlgebraTensorModule.lift
      { toFun := fun q =>
          { toFun := fun z => q • Finsupp.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero
              (z.equivMapDomain eIdx.symm)
            map_add' := fun a b => by
              ext W
              simp [mul_add]
            map_smul' := fun n a => by
              ext W
              simp [mul_left_comm] }
        map_add' := fun q₁ q₂ => by
          ext z W
          simp
        map_smul' := fun r q => by
          ext z W
          simp }
  let eTensor : (S →₀ ℚ) ≃ₗ[ℚ] (ℚ ⊗[ℤ] (P →₀ ℤ)) :=
    LinearEquiv.ofLinearMap toTensor fromTensor
      (by
        apply LinearMap.restrictScalars_injective ℤ
        apply TensorProduct.ext'
        intro q z
        change toTensor (fromTensor (q ⊗ₜ[ℤ] z)) = q ⊗ₜ[ℤ] z
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb =>
          rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]
        | single p n =>
          simp only [fromTensor, AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk]
          have hmap : Finsupp.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero
              ((Finsupp.single p n).equivMapDomain eIdx.symm) =
              Finsupp.single (eIdx.symm p) (n : ℚ) := by
            ext W
            simp [Finsupp.single_apply, Finsupp.equivMapDomain_apply]
          rw [hmap, Finsupp.smul_single]
          simp only [toTensor, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk,
            Equiv.apply_symm_apply]
          rw [smul_eq_mul, mul_comm, ← zsmul_eq_mul, TensorProduct.smul_tmul,
            Finsupp.smul_single, smul_eq_mul, mul_one])
      (by
        apply Finsupp.lhom_ext
        intro W q
        simp only [LinearMap.comp_apply, LinearMap.id_apply, toTensor, Finsupp.lsum_single,
          LinearMap.coe_mk, AddHom.coe_mk, fromTensor, AlgebraTensorModule.lift_tmul]
        ext W'
        simp [Finsupp.single_apply])
  let e : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] cyclesOfDimension X.X k) :=
    eTensor.trans (AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eInt)
  refine ⟨e, ?_⟩
  intro W U t ht hts
  refine ⟨(g W).1, singleCycle (g W), hgen W.1 U t ht hts,
    fun η hη => rationalCycleBasisT0 X hX (g W).1 η hη, rfl, ?_⟩
  · change AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eInt
      (toTensor (Finsupp.single W 1)) = (1 : ℚ) ⊗ₜ[ℤ] singleCycle (g W)
    simp only [toTensor, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk,
      AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
    congr 1
    change fInt (Finsupp.single (g W) 1) = singleCycle (g W)
    apply Subtype.ext
    exact hfInt_single (g W) 1

end HodgeAtoms.Stack
