module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.scheme_stack_pullback_equiv
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_projection_transport

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.instBicategory

local instance instCategoryStrongTransSchPseudofunctorSchemePullback {X Y : SchPseudofunctor.{u}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

/-- The strict pairing from the scheme-stack of a scheme pullback into the 2-fibre product of
the scheme-stack maps of the two legs is an equivalence on every scheme-valued fibre, and the
two projections of the 2-fibre product restrict to the scheme-stack maps of the pullback
projections. -/
theorem scheme_pullback_projection_pre
    {T W S0 : Scheme.{u}}
    {p : StackInGroupoids.Hom (schemeStack T) (schemeStack S0)}
    {k : StackInGroupoids.Hom (schemeStack W) (schemeStack S0)}
    (a : T ⟶ S0) (b : W ⟶ S0) (hp : schemeStackMap a = p) (hb : schemeStackMap b = k) :
    ∃ l : (schemeStack (Limits.pullback a b)).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} p k,
      (∀ c, (l.app c).toFunctor.IsEquivalence) ∧
      Nonempty (Pseudofunctor.StrongTrans.vcomp l
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p k) ≅
        schemeStackMap (Limits.pullback.fst a b)) ∧
      Nonempty (Pseudofunctor.StrongTrans.vcomp l
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p k) ≅
        schemeStackMap (Limits.pullback.snd a b)) := by
  subst hp hb
  have hA : Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.pullback.fst a b)) (schemeStackMap a)
      = Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.pullback.snd a b)) (schemeStackMap b) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq]
    exact congrArg schemeStackMap pullback.condition
  let l₀ := schemeStackPullbackPair (schemeStackMap (Limits.pullback.fst a b))
    (schemeStackMap (Limits.pullback.snd a b)) hA
  have hpair := schemeStackPullbackPair_isFiberwiseEquiv a b
  have hl0 : ∀ c : LocallyDiscrete Scheme.{u}ᵒᵖ, (l₀.app c).toFunctor.IsEquivalence := by
    intro c
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff l₀).mp hpair c.as.unop
  refine ⟨l₀, hl0, ⟨?_⟩, ⟨?_⟩⟩
  · exact eqToIso (schemeStackPullbackPair_fst _ _ _)
  · exact eqToIso (schemeStackPullbackPair_snd _ _ _)

/-- If `e : schemeStack T -> X` is a morphism from a scheme stack whose component on every
scheme-valued fibre is an equivalence, and `f : X -> schemeStack S0` and
`k : schemeStack W -> schemeStack S0` are morphisms of stacks, then for maps of schemes
`a : T -> S0` and `b : W -> S0` with `schemeStackMap a = e ≫ f` and `schemeStackMap b = k`,
the scheme stack of the fibre product `T ×_{S0} W` maps to the 2-fibre product of `f` and `k`
by an equivalence on every scheme-valued fibre, and the two projections of the
2-fibre product restrict to the projections of the scheme pullback, up to isomorphism. -/
theorem exists_scheme_pullback_projection_equiv
    {X : StackInGroupoids.{u}} {T W S0 : Scheme.{u}}
    (f : StackInGroupoids.Hom X (schemeStack S0))
    (k : StackInGroupoids.Hom (schemeStack W) (schemeStack S0))
    (e : StackInGroupoids.Hom (schemeStack T) X)
    (he : ∀ a, (e.app a).toFunctor.IsEquivalence)
    (a : T ⟶ S0) (b : W ⟶ S0)
    (ha : schemeStackMap a = Pseudofunctor.StrongTrans.vcomp e f)
    (hb : schemeStackMap b = k) :
    ∃ l : (schemeStack (Limits.pullback a b)).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} f k,
      (∀ c, (l.app c).toFunctor.IsEquivalence) ∧
      Nonempty (Pseudofunctor.StrongTrans.vcomp l
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k) ≅
        Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.pullback.fst a b)) e) ∧
      Nonempty (Pseudofunctor.StrongTrans.vcomp l
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k) ≅
        schemeStackMap (Limits.pullback.snd a b)) := by
  obtain ⟨l₀, h0, ⟨hFst⟩, ⟨hSnd⟩⟩ :=
    scheme_pullback_projection_pre a b ha hb
  let π := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (Pseudofunctor.StrongTrans.vcomp e f) k
  let ρ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
    (Pseudofunctor.StrongTrans.vcomp e f) k
  let hh' := (α_ π e f) ≪≫ TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
    (Pseudofunctor.StrongTrans.vcomp e f) k
  let τ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f k
    (Pseudofunctor.StrongTrans.vcomp π e) ρ hh'
  have hτ : ∀ c, (τ.app c).toFunctor.IsEquivalence :=
    projectionLift_isFiberwiseEquiv f k e he
  have hl : ∀ c, ((Pseudofunctor.StrongTrans.vcomp l₀ τ).app c).toFunctor.IsEquivalence := by
    intro c
    have hc0 := h0 c
    have hcτ := hτ c
    exact inferInstanceAs ((l₀.app c).toFunctor ⋙ (τ.app c).toFunctor).IsEquivalence
  have hf : Pseudofunctor.StrongTrans.vcomp τ
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k)
      ≅ (Pseudofunctor.StrongTrans.vcomp π e) :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f k (Pseudofunctor.StrongTrans.vcomp π e) ρ hh'
  have hs : Pseudofunctor.StrongTrans.vcomp τ
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k) ≅ ρ :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f k (Pseudofunctor.StrongTrans.vcomp π e) ρ hh'
  have step1 : (l₀ ≫ τ) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k
      ≅ l₀ ≫ (τ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k) :=
    α_ l₀ τ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k)
  have step2 : (l₀ ≫ τ) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k
      ≅ l₀ ≫ (τ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k) :=
    α_ l₀ τ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k)
  have step3 := Bicategory.whiskerLeftIso l₀ hf
  have step4 := Bicategory.whiskerLeftIso l₀ hs
  have step5 := (α_ l₀ π e).symm
  have hFst2 : @CategoryTheory.Iso
      ((schemeStack (Limits.pullback a b)).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
      (@CategoryTheory.Bicategory.homCategory
        (CategoryTheory.Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1})
        (CategoryTheory.Pseudofunctor.StrongTrans.instBicategory _ _)
        (schemeStack (Limits.pullback a b)).toSchPseudofunctor (schemeStack T).toSchPseudofunctor)
      (l₀ ≫ π)
      (schemeStackMap (Limits.pullback.fst a b)) := hFst
  have step6 : (l₀ ≫ π) ≫ e ≅ schemeStackMap (Limits.pullback.fst a b) ≫ e :=
    @Bicategory.whiskerRightIso _
      (CategoryTheory.Pseudofunctor.StrongTrans.instBicategory _ _) _ _ _ _ _ hFst2 e
  exact ⟨Pseudofunctor.StrongTrans.vcomp l₀ τ, hl,
    ⟨step1 ≪≫ step3 ≪≫ step5 ≪≫ step6⟩,
    ⟨step2 ≪≫ step4 ≪≫ hSnd⟩⟩

end HodgeAtoms.Stack
