module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.separated_of_stack_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.quasi_compact_of_stack_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.scheme_stack_cycle_pushforward_eq_map_height
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
public import TauCeti.AlgebraicGeometry.Chow.Pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Cycle-level form of the scheme-stack compatibility of proper pushforward: after the
rational cycle basis comparisons and the identification of stack cycles on `h_U` with scheme
cycles on `U`, the stack cycle pushforward along `h_p` is the scheme cycle pushforward along `p`,
tensored with `ℚ`. -/
@[blueprint "scheme_stack_cycle_pushforward_tensor"]
theorem schemeStack_cyclePushforward_tensor
    (K : Type u) [Field K] (X Z : Over (Spec (.of K)))
    [IsLocallyNoetherian X.left] [IsLocallyNoetherian Z.left]
    [hXft : LocallyOfFiniteType X.hom] [hZft : LocallyOfFiniteType Z.hom]
    (p : X ⟶ Z) [IsProper p.left] (k : ℤ) :
    letI : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
    letI : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of K)) := hXft
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
    letI : p.left.IsOver (Spec (.of K)) := ⟨Over.w p⟩
    let XS : StackOver (Spec (.of K)) := ⟨schemeStack X.left, schemeStackMap X.hom⟩
    let ZS : StackOver (Spec (.of K)) := ⟨schemeStack Z.left, schemeStackMap Z.hom⟩
    let cX := (exists_addEquiv_cyclesOfDimension_schemeStack X.left k).choose
    let cZ := (exists_addEquiv_cyclesOfDimension_schemeStack Z.left k).choose
    ∀ (hX : IsDeligneMumford XS.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack XS ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack XS)
      (hZ : IsDeligneMumford ZS.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack ZS ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack ZS)
      (q : StackOver.Hom XS ZS) (_ : q.left = schemeStackMap p.left)
      (hq : IsProperMorphismDMStacks hX hZ q)
      (z : rationalCycleGroupDMStack XS hX.1 hX.2.1 hX.2.2 k),
      LinearMap.lTensor ℚ cZ.toAddMonoidHom.toIntLinearMap
          ((rationalCycleBasisComparison ZS hZ k).choose (cyclePushforward hX hZ q hq k z)) =
        LinearMap.lTensor ℚ (TauCeti.AlgebraicGeometry.Chow.cyclesMap K p.left).toIntLinearMap
          (LinearMap.lTensor ℚ cX.toAddMonoidHom.toIntLinearMap
            ((rationalCycleBasisComparison XS hX k).choose z)) := by
  intro XS ZS cX cZ hX hZ q hq_eq hq z
  classical
  let _ : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
  let _ : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
  have : LocallyOfFiniteType (X.left ↘ Spec (.of K)) := hXft
  have : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
  have : p.left.IsOver (Spec (.of K)) := ⟨Over.w p⟩
  -- evaluation of a rationalized scheme cycle at the points of the scheme
  let g : ∀ S : Scheme.{u}, Chow.cyclesOfDimension S k →ₗ[ℤ] (S → ℚ) := fun S =>
    AddMonoidHom.toIntLinearMap
      { toFun := fun α x => ((α : AlgebraicCycle S ℤ) x : ℚ)
        map_zero' := by ext; simp
        map_add' := fun _ _ => by ext; simp }
  let ev : ∀ S : Scheme.{u}, (TensorProduct ℤ ℚ (Chow.cyclesOfDimension S k)) →ₗ[ℚ] (S → ℚ) := fun S =>
    LinearMap.liftBaseChange ℚ (g S)
  have ev_tmul : ∀ (S : Scheme.{u}) (r : ℚ) (α : Chow.cyclesOfDimension S k) (x : S),
      ev S (TensorProduct.tmul ℤ r α) x = r * ((α : AlgebraicCycle S ℤ) x : ℚ) := by
    intro S r α x
    simp [ev, g, LinearMap.liftBaseChange_tmul]
  -- the evaluation is injective (ℚ ⊗ Z_k(S) is the localization of the torsion-free Z_k(S))
  have inj : ∀ (S : Scheme.{u}) (v : TensorProduct ℤ ℚ (Chow.cyclesOfDimension S k)),
      ev S v = 0 → v = 0 := by
    intro S v hv
    have hloc : IsLocalizedModule (nonZeroDivisors ℤ)
        (TensorProduct.mk ℤ ℚ (Chow.cyclesOfDimension S k) 1) :=
      (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).2
        (TensorProduct.isBaseChange ℤ _ ℚ)
    obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ)
      (TensorProduct.mk ℤ ℚ (Chow.cyclesOfDimension S k) 1) v
    have hm : m = 0 := by
      have h1 : ev S ((s : ℤ) • v) = ev S (TensorProduct.tmul ℤ (1 : ℚ) m) :=
        congrArg (ev S) hms
      rw [map_zsmul, hv, smul_zero] at h1
      apply Subtype.ext
      ext x
      have h2 := congrFun h1 x
      rw [ev_tmul] at h2
      simpa using h2.symm
    have h3 : ((s : ℤ) : ℚ) • v = 0 := by
      rw [Int.cast_smul_eq_zsmul]
      have : (s : ℤ) • v = TensorProduct.tmul ℤ (1 : ℚ) m := hms
      rw [this, hm, TensorProduct.tmul_zero]
    exact (smul_eq_zero.1 h3).resolve_left (by exact_mod_cast nonZeroDivisors.coe_ne_zero s)
  -- every element of ℚ ⊗ Z_k(S) evaluates to a rational algebraic cycle
  have realize : ∀ (S : Scheme.{u}) (v : TensorProduct ℤ ℚ (Chow.cyclesOfDimension S k)),
      ∃ α : AlgebraicCycle S ℚ, ∀ x, α x = ev S v x := by
    intro S v
    induction v using TensorProduct.inductionOn with
    | tmul r m =>
      refine ⟨Function.locallyFinsuppWithin.mapRange (fun n : ℤ => r * (n : ℚ)) (by simp)
        (m : AlgebraicCycle S ℤ), fun x => ?_⟩
      rw [Function.locallyFinsuppWithin.mapRange_apply, ev_tmul]
    | add v w hv hw =>
      obtain ⟨α, hα⟩ := hv
      obtain ⟨β, hβ⟩ := hw
      exact ⟨α + β, fun x => by simp [hα, hβ]⟩
  -- the left identification `1 ⊗ c` followed by evaluation is the stack point coefficient
  have lhs : ∀ (S : Scheme.{u}) (c : cyclesOfDimension (schemeStack S) k ≃+ Chow.cyclesOfDimension S k),
      (∀ (α : cyclesOfDimension (schemeStack S) k) (y : S),
        (c α : AlgebraicCycle S ℤ) y =
          (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints (schemeStack S))) ℤ)
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) y)) →
      ∀ (w : TensorProduct ℤ ℚ (cyclesOfDimension (schemeStack S) k)) (y : S),
        ev S (LinearMap.lTensor ℚ c.toAddMonoidHom.toIntLinearMap w) y =
          rationalCyclePointCoefficient
            (StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) y) w := by
    intro S c hc w y
    induction w using TensorProduct.inductionOn with
    | tmul r α =>
      rw [LinearMap.lTensor_tmul, ev_tmul]
      simp only [rationalCyclePointCoefficient, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
        TensorProduct.AlgebraTensorModule.rid_tmul]
      have := hc α y
      change r * ((c α : AlgebraicCycle S ℤ) y : ℚ) = _
      rw [this, zsmul_eq_mul, mul_comm]
      rfl
    | add v w hv hw => rw [map_add, map_add, Pi.add_apply, hv, hw, map_add]
  -- scheme pushforward of rationalized cycles, pointwise
  have rhs : ∀ (v : TensorProduct ℤ ℚ (Chow.cyclesOfDimension X.left k)) (α : AlgebraicCycle X.left ℚ),
      (∀ x, α x = ev X.left v x) → ∀ y,
        ev Z.left (LinearMap.lTensor ℚ (Chow.cyclesMap K p.left).toIntLinearMap v) y =
          AlgebraicCycle.map p.left Order.height Order.height α y := by
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul r m =>
      intro α hα y
      rw [LinearMap.lTensor_tmul, ev_tmul]
      simp only [AddMonoidHom.coe_toIntLinearMap, Chow.coe_cyclesMap,
        AlgebraicCycle.map, Function.locallyFinsupp.map_apply, hα, ev_tmul]
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      let ψ : ℤ →+ ℚ := (AddMonoidHom.mulLeft r).comp (Int.castAddHom ℚ)
      have hψ : Function.Injective ψ := fun a b hab => by
        simpa [ψ, hr] using hab
      have hψa : ∀ a : ℤ, ψ a = r * (a : ℚ) := fun _ => rfl
      rw [← hψa, ψ.map_finsum_of_injective hψ]
      congr 1
      funext x
      rw [ψ.map_finsum_of_injective hψ]
      congr 1
      funext _
      rw [hψa]
      push_cast
      ring
    | add v w hv hw =>
      intro α hα y
      obtain ⟨β, hβ⟩ := realize X.left v
      obtain ⟨γ, hγ⟩ := realize X.left w
      have hαβγ : α = β + γ := by
        ext x
        simp [hα, hβ, hγ]
      rw [map_add, map_add, Pi.add_apply, hv β hβ, hw γ hγ, hαβγ, AlgebraicCycle.map_add]
      rfl
  have : IsSeparated (X.left ↘ Spec (.of K)) :=
    schemeStack_isSeparated_of_isSeparatedStack X hX.2.1
  have : QuasiCompact (X.left ↘ Spec (.of K)) :=
    schemeStack_quasiCompact_of_isFiniteTypeStack X hX.2.2
  have : IsSeparated (Z.left ↘ Spec (.of K)) :=
    schemeStack_isSeparated_of_isSeparatedStack Z hZ.2.1
  have : QuasiCompact (Z.left ↘ Spec (.of K)) :=
    schemeStack_quasiCompact_of_isFiniteTypeStack Z hZ.2.2
  obtain ⟨α, hα⟩ := realize X.left
    (LinearMap.lTensor ℚ cX.toAddMonoidHom.toIntLinearMap
      ((rationalCycleBasisComparison XS hX k).choose z))
  have hpt := schemeStack_cyclePushforward_pointCoefficient_eq_map_height k X.left Z.left p.left
    hX hZ q hq_eq hq _ (rationalCycleBasisComparison XS hX k).choose_spec
    _ (rationalCycleBasisComparison ZS hZ k).choose_spec z α
    (fun x => by
      rw [hα x, lhs X.left cX (exists_addEquiv_cyclesOfDimension_schemeStack X.left k).choose_spec]
      rfl)
  rw [← sub_eq_zero]
  apply inj
  funext y
  rw [map_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero,
    lhs Z.left cZ (exists_addEquiv_cyclesOfDimension_schemeStack Z.left k).choose_spec,
    rhs _ α hα y]
  exact hpt y

end HodgeAtoms.Stack
