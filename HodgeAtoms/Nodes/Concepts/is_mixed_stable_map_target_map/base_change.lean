module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.maps
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.square
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.cube
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat

/-! # Base change of a family of maps from curves along a flat map of base schemes

Let `M₁` be a stack with a family of curves over a base scheme `S₁`, and let `P` be its base change
along a flat map `S₂ ⟶ S₁`. Then `P` is also the base change of `M₁` along the map of the stacks of
curves over `S₂` and over `S₁`, and the target map of the family has the same values after the base
change. -/

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

/-- The inverse of a composite, when the inverse of the composite is known. -/
private theorem inv_comp_inv_eq {V : Type*} [Category* V] {a b c : V} {f : a ⟶ b} {f' : b ⟶ a}
    {g : b ⟶ c} {g' : c ⟶ b} {v : c ⟶ a} {v' : a ⟶ c} (hf : f' ≫ f = 𝟙 _) (hg : g' ≫ g = 𝟙 _)
    (hv : v' ≫ v = 𝟙 _) (h : f ≫ g = v') : g' ≫ f' = v := by
  have h1 : g' ≫ f' ≫ v' = 𝟙 _ := by rw [← h, reassoc_of% hf, hg]
  have h2 : (g' ≫ f' ≫ v') ≫ v = g' ≫ f' := by simp [hv]
  exact h2.symm.trans ((congrArg (· ≫ v) h1).trans (Category.id_comp _))

/-- Let `B₁`, `C₁` be the stack of curves over `S₁` and its universal curve, and `B₂`, `C₂` those
over `S₂`, for a flat map `g : S₂ ⟶ S₁`. Let `M₁` have a family of curves given by `p₁`, let `P` be
the base change of `M₁` along `g`, and let `p₂` be a family of curves over `P` with an isomorphism
`v` to the pulled back family. Then `P` is the base change of `M₁` along a flat map `B₂ ⟶ B₁` which
fits in a 2-Cartesian square with the universal curves. Let `F` be a map from the universal curve
over `M₁` to `Y` whose value at a point is the section defined by the point, carried to `Z` by `τ`,
followed by `f`. Then the same holds for the induced map on the universal curve over `P`. -/
theorem exists_targetMap_baseChange {n : ℕ} {S₁ S₂ : Scheme.{0}} (g : S₂ ⟶ S₁) [Flat g]
    {B₁ B₂ C₁ C₂ M₁ P : StackInGroupoids.{0}}
    (b₁ : B₁.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (s₁ : StackInGroupoids.Hom B₁ (schemeStack S₁))
    (b₂ : B₂.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (s₂ : StackInGroupoids.Hom B₂ (schemeStack S₂))
    (hB₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₁,T].prod' fib[s₁,T]).IsEquivalence)
    (hB₂ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₂,T].prod' fib[s₂,T]).IsEquivalence)
    (c₁ : C₁.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (t₁ : StackInGroupoids.Hom C₁ (schemeStack S₁))
    (c₂ : C₂.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (t₂ : StackInGroupoids.Hom C₂ (schemeStack S₂))
    (hC₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c₁,T].prod' fib[t₁,T]).IsEquivalence)
    (hC₂ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c₂,T].prod' fib[t₂,T]).IsEquivalence)
    (q₁ : StackInGroupoids.Hom C₁ B₁) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (e₁ : q₁ ≫ b₁ ≅ c₁ ≫ (universalPrestableCurve.{0} n).data.projection)
    (f₁ : Nonempty (Cell(C₁, schemeStack S₁; q₁ ≫ s₁, t₁)))
    (e₂ : q₂ ≫ b₂ ≅ c₂ ≫ (universalPrestableCurve.{0} n).data.projection)
    (f₂ : Nonempty (Cell(C₂, schemeStack S₂; q₂ ≫ s₂, t₂)))
    (p₁ : StackInGroupoids.Hom M₁ B₁) (p₂ : StackInGroupoids.Hom P B₂)
    (m : StackInGroupoids.Hom P M₁) (v : p₂ ≫ b₂ ≅ m ≫ p₁ ≫ b₁)
    (ρ : Cell(P, schemeStack S₁; m ≫ p₁ ≫ s₁, (p₂ ≫ s₂) ≫ schemeStackMap g))
    (hM : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m,T]
      fib[(p₂ ≫ s₂ : P.toSchPseudofunctor ⟶ (schemeStack S₂).toSchPseudofunctor),T]
      fib[(p₁ ≫ s₁ : M₁.toSchPseudofunctor ⟶ (schemeStack S₁).toSchPseudofunctor),T]
      fib[schemeStackMap g,T] cell[ρ,T]).IsEquivalence) {Y : Scheme.{0}}
    (F : StackInGroupoids.Hom (twoFibreProductStack p₁ q₁) (schemeStack Y))
    (Z : ∀ T : Scheme.{0}, M₁.toSchPseudofunctor.obj ⟨op T⟩ → Scheme.{0})
    (τ : ∀ (T : Scheme.{0}) (a : M₁.toSchPseudofunctor.obj ⟨op T⟩),
      (MarkedCurveSections.familyOf (T := T)
        (fib[b₁,⟨op T⟩].obj (fib[p₁,⟨op T⟩].obj a))).space.left.obj ⟶ yoneda.obj (Z T a))
    (f : ∀ (T : Scheme.{0}) (a : M₁.toSchPseudofunctor.obj ⟨op T⟩), Z T a ⟶ Y)
    (hF : ∀ (T : Scheme.{0}) (a : M₁.toSchPseudofunctor.obj ⟨op T⟩)
      (c : C₁.toSchPseudofunctor.obj ⟨op T⟩)
      (j : fib[p₁,⟨op T⟩].obj a ≅ fib[q₁,⟨op T⟩].obj c),
      (fib[F,⟨op T⟩].obj ⟨a, c, j⟩).down.as =
        yoneda.preimage ((fib[c₁,⟨op T⟩].obj c).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T) ((e₁.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
            fib[b₁,⟨op T⟩].map j.inv)).left.hom ≫ τ T a) ≫ f T a) :
    ∃ (i : StackInGroupoids.Hom B₂ B₁) (k : StackInGroupoids.Hom C₂ C₁)
      (z : Cell(P, B₁; m ≫ p₁, p₂ ≫ i)) (d : Cell(C₂, B₁; k ≫ q₁, q₂ ≫ i)),
      IsRepresentableWith (HoldsViaSome @Flat) i ∧ IsRepresentableWith (HoldsViaSome @Flat) k ∧
      Nonempty (Cell(C₂, schemeStack S₁; k ≫ t₁, t₂ ≫ schemeStackMap g)) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (squareComparison fib[m,T] fib[p₂,T] fib[p₁,T] fib[i,T] cell[z,T]).IsEquivalence) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (squareComparison fib[k,T] fib[q₂,T] fib[q₁,T] fib[i,T] cell[d,T]).IsEquivalence) ∧
      ∀ (T : Scheme.{0}) (x : (twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨op T⟩),
        (fib[twoFiberProductCubeMap p₁ q₁ p₂ q₂ m k i z d ≫ F,⟨op T⟩].obj x).down.as =
          yoneda.preimage (((fib[c₂,⟨op T⟩].obj x.snd).val.section_.hom ≫
            (MarkedCurveSections.familyHom (T := T) ((e₂.inv.as.app ⟨op T⟩).toNatTrans.app x.snd ≫
              fib[b₂,⟨op T⟩].map x.iso.inv)).left.hom) ≫
            (MarkedCurveSections.familyHom (T := T)
              ((v.hom.as.app ⟨op T⟩).toNatTrans.app x.fst)).left.hom ≫
              τ T (fib[m,⟨op T⟩].obj x.fst)) ≫ f T (fib[m,⟨op T⟩].obj x.fst) := by
  let π := (universalPrestableCurve.{0} n).data.projection
  obtain ⟨i, k, d, ib, kc, ⟨is⟩, ⟨kt⟩, hdw, hd⟩ := exists_product_over_scheme_square
    (B₁ := B₁.toSchPseudofunctor) (B₂ := B₂.toSchPseudofunctor)
    (C₁ := C₁.toSchPseudofunctor) (C₂ := C₂.toSchPseudofunctor)
    π (schemeStackMap g) b₁ s₁ b₂ s₂ hB₁ hB₂ c₁ t₁ c₂ t₂ hC₁ hC₂ q₁ q₂ e₁ f₁ e₂ f₂
  obtain ⟨z, hz, hzc⟩ := exists_cartesian_of_product_over_scheme
    (M₁ := M₁.toSchPseudofunctor) (M₂ := P.toSchPseudofunctor) b₁ s₁ b₂ s₂ hB₁ hB₂
    (schemeStackMap g) i ib is p₁ p₂ m v.symm ρ hM
  refine ⟨i, k, z, d, ?_, ?_, ⟨kt⟩, hzc, hd, fun T x => ?_⟩
  · exact isRepresentableWith_of_squareComparison i s₂ s₁ (schemeStackMap g) is
      (product_over_scheme_baseChange b₁ s₁ b₂ s₂ hB₁ hB₂ (schemeStackMap g) i ⟨ib⟩ is)
      (schemeStackMap_representableFlat g)
  · exact isRepresentableWith_of_squareComparison k t₂ t₁ (schemeStackMap g) kt
      (product_over_scheme_baseChange c₁ t₁ c₂ t₂ hC₁ hC₂ (schemeStackMap g) k ⟨kc⟩ kt)
      (schemeStackMap_representableFlat g)
  · refine (targetMap_cubeMap (M₁ := M₁.toSchPseudofunctor) (P := P.toSchPseudofunctor)
      q₁ b₁ c₁ e₁ q₂ b₂ c₂ e₂ i k d ib kc hdw p₁ p₂ m z F Z τ f hF T x).trans ?_
    refine congrArg (fun r => yoneda.preimage (_ ≫ r ≫ τ T (fib[m,⟨op T⟩].obj x.fst)) ≫
      f T (fib[m,⟨op T⟩].obj x.fst)) ?_
    refine congrArg (fun r => (MarkedCurveSections.familyHom (T := T) r).left.hom) ?_
    have h1 : fib[b₁,⟨op T⟩].map ((z.inv.as.app ⟨op T⟩).toNatTrans.app x.fst) ≫
        fib[b₁,⟨op T⟩].map ((z.hom.as.app ⟨op T⟩).toNatTrans.app x.fst) = 𝟙 _ :=
      (fib[b₁,⟨op T⟩].map_comp _ _).symm.trans ((congrArg fib[b₁,⟨op T⟩].map
        (congrArg (fun r => (r.as.app ⟨op T⟩).toNatTrans.app x.fst) z.inv_hom_id)).trans
          (CategoryTheory.Functor.map_id _ _))
    have h2 : (ib.inv.as.app ⟨op T⟩).toNatTrans.app (fib[p₂,⟨op T⟩].obj x.fst) ≫
        (ib.hom.as.app ⟨op T⟩).toNatTrans.app (fib[p₂,⟨op T⟩].obj x.fst) = 𝟙 _ :=
      congrArg (fun r => (r.as.app ⟨op T⟩).toNatTrans.app (fib[p₂,⟨op T⟩].obj x.fst)) ib.inv_hom_id
    have h3 : (v.inv.as.app ⟨op T⟩).toNatTrans.app x.fst ≫
        (v.hom.as.app ⟨op T⟩).toNatTrans.app x.fst = 𝟙 _ :=
      congrArg (fun r => (r.as.app ⟨op T⟩).toNatTrans.app x.fst) v.inv_hom_id
    exact inv_comp_inv_eq h1 h2 h3 (hz ⟨op T⟩ x.fst)

end HodgeAtoms
