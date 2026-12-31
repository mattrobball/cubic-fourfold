module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom.api
import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.LinearAlgebra.TensorProduct.Tower

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- The canonical scheme-stack comparison homomorphism is the additive homomorphism underlying
the chosen equivalence of `exists_addEquiv_chowGroup_schemeStack`. -/
theorem chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom
    (k : Type u) [Field k] (U : Scheme.{u})
    [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))] [IsLocallyNoetherian U]
    (n : ℤ) :
    chowGroupSchemeStackHom k U n =
      (exists_addEquiv_chowGroup_schemeStack k U n).choose.toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro x
  refine ChowGroup.induction_on x fun α => ?_
  have hcycEq : (exists_addEquiv_cyclesOfDimension_schemeStack U n).choose α =
      cyclesSchemeStackHom U n α := by
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro y
    rw [(exists_addEquiv_cyclesOfDimension_schemeStack U n).choose_spec α y]
    rfl
  rw [chowGroupSchemeStackHom_cycleClass]
  have h := (exists_addEquiv_chowGroup_schemeStack k U n).choose_spec α
    (cyclesSchemeStackHom U n α) fun y => by
      rw [← hcycEq]
      exact (exists_addEquiv_cyclesOfDimension_schemeStack U n).choose_spec α y
  exact h.symm

/-- Under the scheme-stack comparison, flat pullback of rational Chow classes along a flat
morphism of schemes of pure relative dimension `r` agrees with the scheme flat pullback. -/
theorem chowGroupSchemeStackHom_flatPullback
    (K : Type u) [Field K] {U V : Scheme.{u}}
    [U.Over (Spec (.of K))] [V.Over (Spec (.of K))]
    [LocallyOfFiniteType (U ↘ Spec (.of K))] [LocallyOfFiniteType (V ↘ Spec (.of K))]
    [IsLocallyNoetherian U] [IsLocallyNoetherian V]
    (p : U ⟶ V) [p.IsOver (Spec (.of K))] [Flat p] (r : ℕ) [PureRelativeDimension r p] (k : ℤ)
    (hX : IsDeligneMumford
        (⟨schemeStack U, ofPresheafHom (yoneda.map (U ↘ Spec (.of K)))⟩ :
          StackOver (Spec (.of K))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (⟨schemeStack U, ofPresheafHom (yoneda.map (U ↘ Spec (.of K)))⟩ :
          StackOver (Spec (.of K))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (⟨schemeStack U, ofPresheafHom (yoneda.map (U ↘ Spec (.of K)))⟩ :
          StackOver (Spec (.of K))))
    (hY : IsDeligneMumford
        (⟨schemeStack V, ofPresheafHom (yoneda.map (V ↘ Spec (.of K)))⟩ :
          StackOver (Spec (.of K))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (⟨schemeStack V, ofPresheafHom (yoneda.map (V ↘ Spec (.of K)))⟩ :
          StackOver (Spec (.of K))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (⟨schemeStack V, ofPresheafHom (yoneda.map (V ↘ Spec (.of K)))⟩ :
          StackOver (Spec (.of K))))
    (g : StackOver.Hom
        (⟨schemeStack U, ofPresheafHom (yoneda.map (U ↘ Spec (.of K)))⟩ :
          StackOver (Spec (.of K)))
        (⟨schemeStack V, ofPresheafHom (yoneda.map (V ↘ Spec (.of K)))⟩ :
          StackOver (Spec (.of K))))
    (hgl : g.left = ofPresheafHom (yoneda.map p))
    (hg : IsFlatMorphismDMStacks g.left) (hr : IsPureRelativeDimensionDMStacks g.left r)
    (x : rationalChowGroup (schemeStack V) k) :
    LinearMap.lTensor ℚ (chowGroupSchemeStackHom K U (k + (r : ℤ))).toIntLinearMap
        (rationalChowFlatPullback hX hY g hg r hr k x) =
      LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.flatPullback K p r (n := k)).toIntLinearMap
        (LinearMap.lTensor ℚ (chowGroupSchemeStackHom K V k).toIntLinearMap x) := by
  have h := rationalChowFlatPullback_scheme K p r k hX hY g hgl hg hr
  rw [chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom K U (k + (r : ℤ)),
    chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom K V k]
  dsimp only at h ⊢
  have hXeq :
      (exists_addEquiv_chowGroup_schemeStack K U (k + (r : ℤ))).choose.toIntLinearEquiv.toLinearMap =
        (exists_addEquiv_chowGroup_schemeStack K U (k + (r : ℤ))).choose.toAddMonoidHom.toIntLinearMap := by
    ext y
    rfl
  have hYeq :
      (exists_addEquiv_chowGroup_schemeStack K V k).choose.toIntLinearEquiv.toLinearMap =
        (exists_addEquiv_chowGroup_schemeStack K V k).choose.toAddMonoidHom.toIntLinearMap := by
    ext y
    rfl
  rw [hXeq, hYeq] at h
  simpa only [LinearMap.comp_apply, LinearMap.baseChange_eq_lTensor] using LinearMap.congr_fun h x

/-- Under the scheme-stack comparison, proper pushforward of rational Chow classes along a
proper morphism of schemes agrees with the scheme proper pushforward. -/
theorem chowGroupSchemeStackHom_properPushforward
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
    ∀ (hX : IsDeligneMumford XS.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack XS ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack XS)
      (hZ : IsDeligneMumford ZS.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack ZS ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack ZS)
      (q : StackOver.Hom XS ZS) (_hq : q.left = schemeStackMap p.left)
      (hp : IsProperMorphismDMStacks hX hZ q)
      (a : rationalChowGroup XS.X k),
      LinearMap.lTensor ℚ (chowGroupSchemeStackHom K Z.left k).toIntLinearMap
          (chowProperPushforward K k hX hZ q hp a) =
        LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map K p.left).toIntLinearMap
          (LinearMap.lTensor ℚ (chowGroupSchemeStackHom K X.left k).toIntLinearMap a) := by
  let _ : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
  let _ : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
  let _ : LocallyOfFiniteType (X.left ↘ Spec (.of K)) := hXft
  let _ : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
  let _ : p.left.IsOver (Spec (.of K)) := ⟨Over.w p⟩
  intro XS ZS hX hZ q _hq hp a
  have h := schemeStack_chowProperPushforward K X Z p k hX hZ q _hq hp a
  rw [chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom K Z.left k,
    chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom K X.left k]
  exact h

end HodgeAtoms.Stack
