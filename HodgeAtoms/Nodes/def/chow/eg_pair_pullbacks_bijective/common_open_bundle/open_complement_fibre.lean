module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.scheme_fibre

/-! # The open complement of a closed substack in a base change of a scheme

Let `E` be the base change of a scheme map `E' ⟶ B` along `M ⟶ h_B`. If the points of `E` that
avoid a closed substack are those whose image lies in an open `Ω ⊆ E'`, then the open complement is
the base change of `Ω ⟶ B`.
-/

public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `E` be the 2-fibre product of `π : M ⟶ h_B` and a scheme map `r : E' ⟶ B`, with
projections `p` and `τ`, and let `Z₀` be a closed substack of `E`. If an object of `E` avoids `Z₀`
exactly when its image in `E'` lies in the open `Ω`, then the open complement of `Z₀` is the
2-fibre product of `π` and `Ω ⟶ B`, as a stack over `M`. -/
theorem exists_openComplement_overEquiv {S : Scheme.{u}} (E : StackOver S)
    (Z₀ : ClosedSubstack E.X) {M : SchPseudofunctor.{u}} {B E' : Scheme.{u}}
    (π : M ⟶ (schemeStack B).toSchPseudofunctor) (r : E' ⟶ B) (p : E.X.toSchPseudofunctor ⟶ M)
    (τ : E.X.toSchPseudofunctor ⟶ (schemeStack E').toSchPseudofunctor)
    (θ : p ≫ π ≅ τ ≫ schemeStackMap r)
    (hL : ∀ X, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} π (schemeStackMap r) p τ θ).app
      X).toFunctor.IsEquivalence)
    (Ω : E'.Opens)
    (hΩ : ∀ (T : Scheme.{u}) (y : E.X.toSchPseudofunctor.obj ⟨op T⟩),
      (Z₀.openComplementObjects E.X).prop ⟨op T⟩ y ↔
        Set.range ((τ.app ⟨op T⟩).toFunctor.obj y).down.as.base ⊆ (Ω : Set E')) :
    ∃ G : (Z₀.openComplement E).1.X.toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} π (schemeStackMap (Ω.ι ≫ r)),
      (∀ X, (G.app X).toFunctor.IsEquivalence) ∧
      Nonempty (G ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π (schemeStackMap (Ω.ι ≫ r)) ≅
        (Z₀.openComplement E).2.left ≫ p) := by
  have hr : ∀ {T : Scheme.{u}} (g : T ⟶ E'),
      Set.range g.base ⊆ (Ω : Set E') → Set.range g.base ⊆ Set.range Ω.ι.base := fun g hg =>
    hg.trans (Scheme.Opens.range_ι Ω).symm.subset
  let j := (Z₀.openComplement E).2.left
  let pt : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ),
      (Z₀.openComplement E).1.X.toSchPseudofunctor.obj V → (V.as.unop ⟶ E') :=
    fun V y => ((τ.app V).toFunctor.obj ((j.app V).toFunctor.obj y)).down.as
  have hpt : ∀ V y, Set.range (pt V y).base ⊆ Set.range Ω.ι.base := fun V y =>
    hr _ ((hΩ V.as.unop ((j.app V).toFunctor.obj y)).1 y.property)
  have hmap : ∀ V {x y : (Z₀.openComplement E).1.X.toSchPseudofunctor.obj V}, (x ⟶ y) →
      pt V x = pt V y := fun V x y k =>
    hom_eq (yoneda.obj E') ((τ.app V).toFunctor.map ((j.app V).toFunctor.map k))
  have hpull : ∀ {V V' : LocallyDiscrete Scheme.{u}ᵒᵖ} (v : V ⟶ V')
      (x : (Z₀.openComplement E).1.X.toSchPseudofunctor.obj V),
      pt V' (((Z₀.openComplement E).1.X.toSchPseudofunctor.map v).toFunctor.obj x) =
        v.as.unop ≫ pt V x := fun v x => schemeStackHom_pt_map (j ≫ τ) v x
  let τU : (Z₀.openComplement E).1.X.toSchPseudofunctor ⟶
      (schemeStack (Ω : Scheme.{u})).toSchPseudofunctor :=
    HodgeAtoms.schemeStackHomOfPoints (K := (Z₀.openComplement E).1.X)
      (fun V y => IsOpenImmersion.lift Ω.ι (pt V y) (hpt V y))
      (fun V {x y} k => (cancel_mono Ω.ι).1 ((IsOpenImmersion.lift_fac _ _ _).trans
        ((hmap V k).trans (IsOpenImmersion.lift_fac _ _ _).symm)))
      (fun {V V'} v x => (cancel_mono Ω.ι).1 ((IsOpenImmersion.lift_fac _ _ _).trans
        ((hpull v x).trans ((Category.assoc _ _ _).trans
          (congrArg (v.as.unop ≫ ·) (IsOpenImmersion.lift_fac _ _ _))).symm)))
  refine exists_openPart_overEquiv π r p τ θ hL Ω.ι j
    (fun X => inferInstanceAs ((Z₀.openComplementObjects E.X).prop X).ι.Full)
    (fun X => inferInstanceAs ((Z₀.openComplementObjects E.X).prop X).ι.Faithful) τU
    (fun X y => IsOpenImmersion.lift_fac _ _ _) (fun X y g hg => ?_)
  refine ⟨⟨y, (hΩ X.as.unop y).2 ?_⟩, ⟨Iso.refl _⟩⟩
  rw [← hg]
  rintro _ ⟨x, rfl⟩
  exact (g.base x).2

end HodgeAtoms.Stack
