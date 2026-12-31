module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.fibres
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_lift_of_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_lift_of_fully_faithful.two_cell
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import Mathlib.AlgebraicGeometry.Limits
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-! # Maps into the product of a pseudofunctor and a scheme

Maps `b : X ⟶ G` and `s : X ⟶ S`, with `S` a scheme, present `X` as the product `G × S` when over
every test scheme the functor given by `b` and `s` is an equivalence. Maps into `X` are then the
same as pairs of maps to `G` and to `S`, up to isomorphism. -/

public section

open CategoryTheory Limits Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "h[" S "]" => StackInGroupoids.toSchPseudofunctor (schemeStack S)
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

set_option quotPrecheck false in
/-- The one-point scheme used as the base of the product. -/
local notation "pt" => Spec (CommRingCat.of (ULift.{0} ℤ))

/-- Every pseudofunctor maps to the terminal scheme. -/
private noncomputable def toPt (K : SchPseudofunctor.{0}) : K ⟶ h[pt] :=
  strongTransToOfPresheaf (fun _ _ => specULiftZIsTerminal.from _) (fun _ _ _ _ => rfl)
    (fun _ _ => specULiftZIsTerminal.hom_ext _ _)

/-- Two maps to the terminal scheme are equal. -/
private theorem hom_pt_eq {K : SchPseudofunctor.{0}} (a b : K ⟶ h[pt]) : a = b :=
  strongTrans_ofPresheaf_ext a b (fun _ _ => specULiftZIsTerminal.hom_ext _ _)

/-- Two 2-cells between maps to a scheme are equal. -/
private theorem cell_scheme_eq {K : SchPseudofunctor.{0}} {S : Scheme.{0}} {a b : K ⟶ h[S]}
    (m n : a ⟶ b) : m = n := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro V
  apply Cat.Hom₂.ext
  ext w
  exact hom_schemeFibre_eq _ _

/-- The functors to a product over the one-point scheme are equivalences. -/
private theorem lift_isEquivalence {X G : SchPseudofunctor.{0}} {S : Scheme.{0}} (b : X ⟶ G)
    (s : X ⟶ h[S])
    (h : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b,T].prod' fib[s,T]).IsEquivalence)
    (e : b ≫ toPt G ≅ s ≫ toPt h[S]) (T : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    fib[TauCeti.Stack.twoFiberProduct.lift.{1, 0} (toPt G) (toPt h[S]) b s e,T].IsEquivalence := by
  have H := squareComparison_isEquivalence_of_prod' fib[b,T] fib[s,T] fib[toPt G,T]
    fib[toPt h[S],T] cell[e,T] (fun _ _ => ⟨fun _ _ => hom_schemeFibre_eq _ _⟩) (h T)
  rw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
  exact Functor.isEquivalence_of_iso (F := squareComparison fib[b,T] fib[s,T] fib[toPt G,T]
    fib[toPt h[S],T] cell[e,T]) (NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (Iso.refl (fib[b,T].obj x)) (Iso.refl (fib[s,T].obj x))
      (hom_schemeFibre_eq _ _))
    (fun f => CategoricalPullback.hom_ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- If `X` is the product of `G` and the scheme `S`, and two maps to `X` are isomorphic after
composition with `X ⟶ S`, then every isomorphism between their composites with `X ⟶ G` comes from
an isomorphism of the two maps. -/
theorem exists_iso_of_product_over_scheme {K X G : SchPseudofunctor.{0}} {S : Scheme.{0}}
    (b : X ⟶ G) (s : X ⟶ h[S])
    (h : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b,T].prod' fib[s,T]).IsEquivalence)
    (α β : K ⟶ X) (eb : α ≫ b ≅ β ≫ b) (hs : Nonempty (α ≫ s ≅ β ≫ s)) :
    ∃ ε : α ≅ β, ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : K.obj T),
      fib[b,T].map ((ε.hom.as.app T).toNatTrans.app x) = (eb.hom.as.app T).toNatTrans.app x := by
  obtain ⟨es⟩ := hs
  let e : b ≫ toPt G ≅ s ≫ toPt h[S] := eqToIso (hom_pt_eq _ _)
  let L := TauCeti.Stack.twoFiberProduct.lift.{1, 0} (toPt G) (toPt h[S]) b s e
  have hL : ∀ T, fib[L,T].IsEquivalence := lift_isEquivalence b s h e
  let f := TauCeti.Stack.twoFiberProduct.liftCompFst.{1, 0} (toPt G) (toPt h[S]) b s e
  let g := TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} (toPt G) (toPt h[S]) b s e
  obtain ⟨ε, hε⟩ := exists_iso_of_postcomp_iso L
    (fun T => have := hL T; Functor.FullyFaithful.ofFullyFaithful fib[L,T]) α β
    (TauCeti.Stack.twoFiberProduct.isoMk (toPt G) (toPt h[S])
      (α_ α L _ ≪≫ whiskerLeftIso α f ≪≫ eb ≪≫ whiskerLeftIso β f.symm ≪≫ (α_ β L _).symm)
      (α_ α L _ ≪≫ whiskerLeftIso α g ≪≫ es ≪≫ whiskerLeftIso β g.symm ≪≫ (α_ β L _).symm)
      (cell_scheme_eq _ _))
  refine ⟨ε, fun T x => ?_⟩
  refine (congrArg CategoricalPullback.Hom.fst (hε T x)).trans ?_
  change 𝟙 _ ≫ 𝟙 _ ≫ (eb.hom.as.app T).toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- If `X` is the product of `G` and the scheme `S`, then a map to `G` and a map to `S` come from
a map to `X`. -/
theorem exists_hom_of_product_over_scheme {K X G : SchPseudofunctor.{0}} {S : Scheme.{0}}
    (b : X ⟶ G) (s : X ⟶ h[S])
    (h : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b,T].prod' fib[s,T]).IsEquivalence)
    (u : K ⟶ G) (v : K ⟶ h[S]) :
    ∃ a : K ⟶ X, Nonempty (a ≫ b ≅ u) ∧ Nonempty (a ≫ s ≅ v) := by
  let e : b ≫ toPt G ≅ s ≫ toPt h[S] := eqToIso (hom_pt_eq _ _)
  let e' : u ≫ toPt G ≅ v ≫ toPt h[S] := eqToIso (hom_pt_eq _ _)
  let L := TauCeti.Stack.twoFiberProduct.lift.{1, 0} (toPt G) (toPt h[S]) b s e
  let L' := TauCeti.Stack.twoFiberProduct.lift.{1, 0} (toPt G) (toPt h[S]) u v e'
  have hL : ∀ T, fib[L,T].IsEquivalence := lift_isEquivalence b s h e
  obtain ⟨a, ⟨ε⟩⟩ := exists_strongTrans_lift_of_fullyFaithful L' L
    (fun T => have := hL T; Functor.FullyFaithful.ofFullyFaithful fib[L,T])
    (fun T x => have := hL T; Functor.EssSurj.mem_essImage fib[L,T] _)
  refine ⟨a, ⟨?_⟩, ⟨?_⟩⟩
  · exact whiskerLeftIso a (TauCeti.Stack.twoFiberProduct.liftCompFst.{1, 0} (toPt G) (toPt h[S])
      b s e).symm ≪≫ (α_ a L _).symm ≪≫ whiskerRightIso ε _ ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompFst.{1, 0} (toPt G) (toPt h[S]) u v e'
  · exact whiskerLeftIso a (TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} (toPt G) (toPt h[S])
      b s e).symm ≪≫ (α_ a L _).symm ≪≫ whiskerRightIso ε _ ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} (toPt G) (toPt h[S]) u v e'

/-- Let `B₁` and `B₂` be the products of `G` with the schemes `S₁` and `S₂`, and `i : B₂ ⟶ B₁` the
map given by a map `g` from `S₂` to `S₁`. Then `B₂` is the 2-fibre product of `B₁` and `S₂` over
`S₁`. -/
theorem product_over_scheme_baseChange {B₁ B₂ G : SchPseudofunctor.{0}} {S₁ S₂ : Scheme.{0}}
    (b₁ : B₁ ⟶ G) (s₁ : B₁ ⟶ h[S₁]) (b₂ : B₂ ⟶ G) (s₂ : B₂ ⟶ h[S₂])
    (h₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₁,T].prod' fib[s₁,T]).IsEquivalence)
    (h₂ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₂,T].prod' fib[s₂,T]).IsEquivalence)
    (g : h[S₂] ⟶ h[S₁]) (i : B₂ ⟶ B₁) (e : Nonempty (i ≫ b₁ ≅ b₂)) (σ : i ≫ s₁ ≅ s₂ ≫ g)
    (T : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    (squareComparison fib[i,T] fib[s₂,T] fib[s₁,T] fib[g,T] cell[σ,T]).IsEquivalence := by
  obtain ⟨e⟩ := e
  exact squareComparison_isEquivalence_of_prod'_baseChange fib[b₁,T] fib[s₁,T] fib[b₂,T] fib[s₂,T]
    fib[i,T] fib[g,T] cell[e,T] cell[σ,T] (fun _ _ => ⟨fun _ _ => hom_schemeFibre_eq _ _⟩)
    (fun _ _ => ⟨fun _ _ => hom_schemeFibre_eq _ _⟩) (h₁ T) (h₂ T)

/-- Let `B₁` and `B₂` be the products of `G` with the schemes `S₁` and `S₂`, and `i : B₂ ⟶ B₁` the
map given by `g : S₂ ⟶ S₁`. If `M₂` is the 2-fibre product of `M₁` and `S₂` over `S₁`, and `w` is
an isomorphism between the maps from `M₂` to `G` through `B₁` and through `B₂`, then `M₂` is the
2-fibre product of `M₁` and `B₂` over `B₁`, by an isomorphism which gives `w`. -/
theorem exists_cartesian_of_product_over_scheme {B₁ B₂ M₁ M₂ G : SchPseudofunctor.{0}}
    {S₁ S₂ : Scheme.{0}} (b₁ : B₁ ⟶ G) (s₁ : B₁ ⟶ h[S₁]) (b₂ : B₂ ⟶ G) (s₂ : B₂ ⟶ h[S₂])
    (h₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₁,T].prod' fib[s₁,T]).IsEquivalence)
    (h₂ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₂,T].prod' fib[s₂,T]).IsEquivalence)
    (g : h[S₂] ⟶ h[S₁]) (i : B₂ ⟶ B₁) (e : i ≫ b₁ ≅ b₂) (σ : i ≫ s₁ ≅ s₂ ≫ g)
    (p₁ : M₁ ⟶ B₁) (p₂ : M₂ ⟶ B₂) (τ : M₂ ⟶ M₁)
    (w : τ ≫ p₁ ≫ b₁ ≅ p₂ ≫ b₂) (ρ : τ ≫ p₁ ≫ s₁ ≅ (p₂ ≫ s₂) ≫ g)
    (hM : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[τ,T] fib[p₂ ≫ s₂,T]
      fib[p₁ ≫ s₁,T] fib[g,T] cell[ρ,T]).IsEquivalence) :
    ∃ c : τ ≫ p₁ ≅ p₂ ≫ i,
      (∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : M₂.obj T),
        fib[b₁,T].map ((c.hom.as.app T).toNatTrans.app x) ≫
            (e.hom.as.app T).toNatTrans.app (fib[p₂,T].obj x) =
          (w.hom.as.app T).toNatTrans.app x) ∧
      ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (squareComparison fib[τ,T] fib[p₂,T] fib[p₁,T] fib[i,T] cell[c,T]).IsEquivalence := by
  obtain ⟨c, hc⟩ := exists_iso_of_product_over_scheme b₁ s₁ h₁ (τ ≫ p₁) (p₂ ≫ i)
    (α_ τ p₁ b₁ ≪≫ w ≪≫ whiskerLeftIso p₂ e.symm ≪≫ (α_ p₂ i b₁).symm)
    ⟨α_ τ p₁ s₁ ≪≫ ρ ≪≫ α_ p₂ s₂ g ≪≫ whiskerLeftIso p₂ σ.symm ≪≫ (α_ p₂ i s₁).symm⟩
  refine ⟨c, fun T x => ?_, fun T => squareComparison_isEquivalence_of_baseChange cell[c,T]
    cell[σ,T] cell[ρ,T] (fun _ _ => ⟨fun _ _ => hom_schemeFibre_eq _ _⟩)
    (product_over_scheme_baseChange b₁ s₁ b₂ s₂ h₁ h₂ g i ⟨e⟩ σ T) (hM T)⟩
  have he : (e.inv.as.app T).toNatTrans.app (fib[p₂,T].obj x) ≫
      (e.hom.as.app T).toNatTrans.app (fib[p₂,T].obj x) = 𝟙 _ :=
    congrArg (fun t => (t.as.app T).toNatTrans.app (fib[p₂,T].obj x)) e.inv_hom_id
  refine (congrArg (· ≫ (e.hom.as.app T).toNatTrans.app (fib[p₂,T].obj x)) (hc T x)).trans ?_
  change (𝟙 _ ≫ (w.hom.as.app T).toNatTrans.app x ≫
    (e.inv.as.app T).toNatTrans.app (fib[p₂,T].obj x) ≫ 𝟙 _) ≫ _ = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  exact (congrArg (_ ≫ ·) he).trans (Category.comp_id _)

end HodgeAtoms.Stack
