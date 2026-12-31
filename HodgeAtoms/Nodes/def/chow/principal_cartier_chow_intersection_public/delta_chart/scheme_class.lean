module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.Pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api

/-! # Rational Chow classes on the stack of a scheme -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- The rational Chow class of a cycle on a separated finite-type Deligne–Mumford stack is computed by
the comparison of the basis of integral substacks with cycles on the space of points. -/
theorem rationalChowQuotientComparison_mk {K : Type u} [Field K]
    (Y : StackOver (Spec (.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y) (k : ℤ)
    (z : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k) :
    (rationalChowQuotientComparison Y hY k).exists.choose (Submodule.Quotient.mk z) =
      LinearMap.lTensor ℚ (ChowGroup.cycleClass (X := Y.X) (n := k)).toIntLinearMap
        ((rationalCycleBasisComparison Y hY k).choose z) := by
  classical
  let qY : cyclesOfDimension Y.X k →ₗ[ℤ] ChowGroup Y.X k :=
    ChowGroup.cycleClass.toIntLinearMap
  have key : (rationalChowQuotientComparison Y hY k).exists.choose.toLinearMap ∘ₗ
        (rationalEquivalenceSubspace K Y hY k).mkQ =
      qY.baseChange ℚ ∘ₗ (rationalCycleBasisComparison Y hY k).choose.toLinearMap := by
    refine Finsupp.lhom_ext' fun W => LinearMap.ext_ring ?_
    obtain ⟨U, t, ht, hts⟩ := W.1.etaleAtlas_exists
    obtain ⟨ξ, α, hξ, huni, hα, hgen⟩ :=
      (rationalCycleBasisComparison Y hY k).choose_spec W U t ht hts
    obtain ⟨ξ', α', hξ', hα', hgen'⟩ :=
      (rationalChowQuotientComparison Y hY k).exists.choose_spec.2 W U t ht hts
    have hpoint : ξ' = ξ := huni ξ' (hξ'.trans hξ.symm)
    subst ξ'
    have hcycle : α' = α := Subtype.ext (hα'.trans hα.symm)
    subst α'
    refine hgen'.trans ?_
    exact ((congrArg (qY.baseChange ℚ) hgen).trans
      (LinearMap.baseChange_tmul _ _ _)).symm
  exact (LinearMap.congr_fun key z).trans
    (congrFun (LinearMap.baseChange_eq_lTensor (A := ℚ) qY) _)

/-- The rational Chow class on the stack of a scheme attached to a cycle of the scheme corresponds to
the class of that cycle. -/
theorem schemeStack_chowClass_mk {K : Type u} [Field K] (Z : Over (Spec (.of K)))
    [IsLocallyNoetherian Z.left] [hZft : LocallyOfFiniteType Z.hom] (m : ℤ) :
    letI : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
    let X : StackOver (Spec (.of K)) := ⟨schemeStack Z.left, schemeStackMap Z.hom⟩
    ∀ (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (β : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z.left m),
      LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack K Z.left m).choose.toAddMonoidHom.toIntLinearMap
          ((rationalChowQuotientComparison X hX m).exists.choose
            (Submodule.Quotient.mk ((rationalCycleBasisComparison X hX m).choose.symm
              ((1 : ℚ) ⊗ₜ[ℤ]
                (exists_addEquiv_cyclesOfDimension_schemeStack Z.left m).choose.symm β)))) =
        (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass β := by
  letI : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
  letI : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
  intro X hX β
  rw [rationalChowQuotientComparison_mk, LinearEquiv.apply_symm_apply, LinearMap.lTensor_tmul,
    LinearMap.lTensor_tmul]
  refine congrArg (fun v => (1 : ℚ) ⊗ₜ[ℤ] v) ?_
  refine (exists_addEquiv_chowGroup_schemeStack K Z.left m).choose_spec _ β fun y => ?_
  refine Eq.trans ?_ ((exists_addEquiv_cyclesOfDimension_schemeStack Z.left m).choose_spec _ y)
  rw [AddEquiv.apply_symm_apply]

/-- Along a closed immersion of schemes, the class on the stack of the pushed-forward cycle is the
pushforward of the class on the stack. -/
theorem schemeStack_chowClass_closedPushforward {K : Type u} [Field K] (Y Z : Over (Spec (.of K)))
    [IsLocallyNoetherian Y.left] [IsLocallyNoetherian Z.left]
    [hYft : LocallyOfFiniteType Y.hom] [hZft : LocallyOfFiniteType Z.hom]
    (i : Y ⟶ Z) [IsProper i.left] (m : ℤ) :
    letI : Y.left.Over (Spec (.of K)) := ⟨Y.hom⟩
    letI : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Y.left ↘ Spec (.of K)) := hYft
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
    letI : i.left.IsOver (Spec (.of K)) := ⟨Over.w i⟩
    let YS : StackOver (Spec (.of K)) := ⟨schemeStack Y.left, schemeStackMap Y.hom⟩
    let ZS : StackOver (Spec (.of K)) := ⟨schemeStack Z.left, schemeStackMap Z.hom⟩
    ∀ (hY : IsDeligneMumford YS.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack YS ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack YS)
      (hZ : IsDeligneMumford ZS.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack ZS ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack ZS)
      (q : StackOver.Hom YS ZS) (_ : q.left = schemeStackMap i.left)
      (hq : IsProperMorphismDMStacks hY hZ q)
      (w : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Y.left m)
      (y : rationalChowGroup YS.X m) (x : rationalChowGroup ZS.X m),
      LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack K Y.left m).choose.toAddMonoidHom.toIntLinearMap y =
        (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass w →
      LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack K Z.left m).choose.toAddMonoidHom.toIntLinearMap x =
        (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (TauCeti.AlgebraicGeometry.Chow.cyclesMap K i.left w) →
      x = chowProperPushforward K m hY hZ q hq y := by
  letI : Y.left.Over (Spec (.of K)) := ⟨Y.hom⟩
  letI : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
  letI : LocallyOfFiniteType (Y.left ↘ Spec (.of K)) := hYft
  letI : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
  letI : i.left.IsOver (Spec (.of K)) := ⟨Over.w i⟩
  intro YS ZS hY hZ q hqi hq w y x hy hx
  apply ((exists_addEquiv_chowGroup_schemeStack K Z.left m).choose.toIntLinearEquiv.lTensor
    ℚ).injective
  refine hx.trans (Eq.trans ?_
    (schemeStack_chowProperPushforward K Y Z i m hY hZ q hqi hq y).symm)
  rw [hy, LinearMap.lTensor_tmul]
  exact congrArg (fun v => (1 : ℚ) ⊗ₜ[ℤ] v)
    (HodgeAtoms.Chow.ChowGroup.map_cycleClass (k := K) i.left w).symm

end HodgeAtoms.Stack
