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
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.base_change
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.common_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

/-! # Two families of maps with the same curves

Two stacks `M₁` and `M₃` carry families of maps from curves to `X` and to `Y`. They have a common
flat base change `P`, over which the curves are the same and the two maps come from one map to a
scheme `W`. Then the target maps of the two families come from one map to `W` over `P`. -/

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

/-- Two factorizations of the same map, compared by `w`, give two descriptions of a map isomorphic to
it, with the brackets moved, which are still compared by `w`. -/
private theorem exists_isos_of_two_factorizations {P M₁ B₁ M₃ B₃ G : SchPseudofunctor.{0}}
    (m₁ : P ⟶ M₁) (p₁ : M₁ ⟶ B₁) (b₁ : B₁ ⟶ G) (m₃ : P ⟶ M₃) (p₃ : M₃ ⟶ B₃) (b₃ : B₃ ⟶ G)
    {a : P ⟶ G} (v : a ≅ (m₁ ≫ p₁) ≫ b₁) (w : (m₃ ≫ p₃) ≫ b₃ ≅ (m₁ ≫ p₁) ≫ b₁) :
    ∃ (v₁ : a ≅ m₁ ≫ p₁ ≫ b₁) (v₃ : a ≅ m₃ ≫ p₃ ≫ b₃),
      ∀ (T : Scheme.{0}) (y : P.obj ⟨op T⟩),
        (v₃.hom.as.app ⟨op T⟩).toNatTrans.app y ≫ (w.hom.as.app ⟨op T⟩).toNatTrans.app y =
          (v₁.hom.as.app ⟨op T⟩).toNatTrans.app y := by
  refine ⟨v ≪≫ α_ m₁ p₁ b₁, v ≪≫ w.symm ≪≫ α_ m₃ p₃ b₃, fun T y => ?_⟩
  have h1 : ((v ≪≫ w.symm ≪≫ α_ m₃ p₃ b₃).hom.as.app ⟨op T⟩).toNatTrans.app y =
      (v.hom.as.app ⟨op T⟩).toNatTrans.app y ≫ (w.inv.as.app ⟨op T⟩).toNatTrans.app y :=
    congrArg (_ ≫ ·) (Category.comp_id _)
  have h2 : (w.inv.as.app ⟨op T⟩).toNatTrans.app y ≫ (w.hom.as.app ⟨op T⟩).toNatTrans.app y =
      𝟙 _ := congrArg (fun r => (r.as.app ⟨op T⟩).toNatTrans.app y) w.inv_hom_id
  have h3 : ((v ≪≫ α_ m₁ p₁ b₁).hom.as.app ⟨op T⟩).toNatTrans.app y =
      (v.hom.as.app ⟨op T⟩).toNatTrans.app y := Category.comp_id _
  rw [h1, h3]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.comp_id _))

set_option cleanup.letToHave false in
/-- Let `B_a`, `C_a` be the stack of curves over `S_a` and its universal curve, for `a = 1, 2, 3`,
and let `g₁`, `g₃` be flat maps from `S₂` to `S₁` and `S₃`. Let `M₁` and `M₃` have families of
curves, with maps from their universal curves to `X` and `Y`. Let `P` be the base change of both
along `g₁` and `g₃`, such that the two families of curves are isomorphic over `P` by `w`, given by
`κ`. Suppose the two maps come from maps `j` to `W` which lie over `S₂` by `r : W ⟶ S₂`. Then `P`
is the base change of `M₁` and of `M₃` along flat maps of the stacks of curves, and the target maps
of the two families come from one map to `W` on the universal curve over `P`, which lies over
`S₂`. -/
theorem exists_common_targetMap_baseChange {n : ℕ} {S₁ S₂ S₃ : Scheme.{0}} (g₁ : S₂ ⟶ S₁)
    (g₃ : S₂ ⟶ S₃) [Flat g₁] [Flat g₃] {B₁ B₂ B₃ C₁ C₂ C₃ M₁ M₃ P : StackInGroupoids.{0}}
    (b₁ : B₁.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (s₁ : StackInGroupoids.Hom B₁ (schemeStack S₁))
    (hB₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₁,T].prod' fib[s₁,T]).IsEquivalence)
    (c₁ : C₁.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (t₁ : StackInGroupoids.Hom C₁ (schemeStack S₁))
    (hC₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c₁,T].prod' fib[t₁,T]).IsEquivalence)
    (q₁ : StackInGroupoids.Hom C₁ B₁)
    (e₁ : q₁ ≫ b₁ ≅ c₁ ≫ (universalPrestableCurve.{0} n).data.projection)
    (f₁ : Nonempty (Cell(C₁, schemeStack S₁; q₁ ≫ s₁, t₁)))
    (b₂ : B₂.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (s₂ : StackInGroupoids.Hom B₂ (schemeStack S₂))
    (hB₂ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₂,T].prod' fib[s₂,T]).IsEquivalence)
    (c₂ : C₂.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (t₂ : StackInGroupoids.Hom C₂ (schemeStack S₂))
    (hC₂ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c₂,T].prod' fib[t₂,T]).IsEquivalence)
    (q₂ : StackInGroupoids.Hom C₂ B₂)
    (e₂ : q₂ ≫ b₂ ≅ c₂ ≫ (universalPrestableCurve.{0} n).data.projection)
    (f₂ : Nonempty (Cell(C₂, schemeStack S₂; q₂ ≫ s₂, t₂)))
    (b₃ : B₃.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (s₃ : StackInGroupoids.Hom B₃ (schemeStack S₃))
    (hB₃ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₃,T].prod' fib[s₃,T]).IsEquivalence)
    (c₃ : C₃.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (t₃ : StackInGroupoids.Hom C₃ (schemeStack S₃))
    (hC₃ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c₃,T].prod' fib[t₃,T]).IsEquivalence)
    (q₃ : StackInGroupoids.Hom C₃ B₃)
    (e₃ : q₃ ≫ b₃ ≅ c₃ ≫ (universalPrestableCurve.{0} n).data.projection)
    (f₃ : Nonempty (Cell(C₃, schemeStack S₃; q₃ ≫ s₃, t₃)))
    {X Y W : Scheme.{0}} (u : StackInGroupoids.Hom P (schemeStack S₂))
    (p₁ : StackInGroupoids.Hom M₁ B₁) (m₁ : StackInGroupoids.Hom P M₁)
    (ρ₁ : Cell(P, schemeStack S₁; m₁ ≫ p₁ ≫ s₁, u ≫ schemeStackMap g₁))
    (hM₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m₁,T] fib[u,T]
      fib[(p₁ ≫ s₁ : M₁.toSchPseudofunctor ⟶ (schemeStack S₁).toSchPseudofunctor),T]
      fib[schemeStackMap g₁,T] cell[ρ₁,T]).IsEquivalence)
    (F₁ : StackInGroupoids.Hom (twoFibreProductStack p₁ q₁) (schemeStack X))
    (Z₁ : ∀ T : Scheme.{0}, M₁.toSchPseudofunctor.obj ⟨op T⟩ → Scheme.{0})
    (τ₁ : ∀ (T : Scheme.{0}) (a : M₁.toSchPseudofunctor.obj ⟨op T⟩),
      (MarkedCurveSections.familyOf (T := T)
        (fib[b₁,⟨op T⟩].obj (fib[p₁,⟨op T⟩].obj a))).space.left.obj ⟶ yoneda.obj (Z₁ T a))
    (v₁ : ∀ (T : Scheme.{0}) (a : M₁.toSchPseudofunctor.obj ⟨op T⟩), Z₁ T a ⟶ X)
    (hF₁ : ∀ (T : Scheme.{0}) (a : M₁.toSchPseudofunctor.obj ⟨op T⟩)
      (c : C₁.toSchPseudofunctor.obj ⟨op T⟩)
      (j : fib[p₁,⟨op T⟩].obj a ≅ fib[q₁,⟨op T⟩].obj c),
      (fib[F₁,⟨op T⟩].obj ⟨a, c, j⟩).down.as =
        yoneda.preimage ((fib[c₁,⟨op T⟩].obj c).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T) ((e₁.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
            fib[b₁,⟨op T⟩].map j.inv)).left.hom ≫ τ₁ T a) ≫ v₁ T a)
    (p₃ : StackInGroupoids.Hom M₃ B₃) (m₃ : StackInGroupoids.Hom P M₃)
    (ρ₃ : Cell(P, schemeStack S₃; m₃ ≫ p₃ ≫ s₃, u ≫ schemeStackMap g₃))
    (hM₃ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m₃,T] fib[u,T]
      fib[(p₃ ≫ s₃ : M₃.toSchPseudofunctor ⟶ (schemeStack S₃).toSchPseudofunctor),T]
      fib[schemeStackMap g₃,T] cell[ρ₃,T]).IsEquivalence)
    (F₃ : StackInGroupoids.Hom (twoFibreProductStack p₃ q₃) (schemeStack Y))
    (Z₃ : ∀ T : Scheme.{0}, M₃.toSchPseudofunctor.obj ⟨op T⟩ → Scheme.{0})
    (τ₃ : ∀ (T : Scheme.{0}) (a : M₃.toSchPseudofunctor.obj ⟨op T⟩),
      (MarkedCurveSections.familyOf (T := T)
        (fib[b₃,⟨op T⟩].obj (fib[p₃,⟨op T⟩].obj a))).space.left.obj ⟶ yoneda.obj (Z₃ T a))
    (v₃ : ∀ (T : Scheme.{0}) (a : M₃.toSchPseudofunctor.obj ⟨op T⟩), Z₃ T a ⟶ Y)
    (hF₃ : ∀ (T : Scheme.{0}) (a : M₃.toSchPseudofunctor.obj ⟨op T⟩)
      (c : C₃.toSchPseudofunctor.obj ⟨op T⟩)
      (j : fib[p₃,⟨op T⟩].obj a ≅ fib[q₃,⟨op T⟩].obj c),
      (fib[F₃,⟨op T⟩].obj ⟨a, c, j⟩).down.as =
        yoneda.preimage ((fib[c₃,⟨op T⟩].obj c).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T) ((e₃.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
            fib[b₃,⟨op T⟩].map j.inv)).left.hom ≫ τ₃ T a) ≫ v₃ T a)
    (w : (m₃ ≫ p₃ : P.toSchPseudofunctor ⟶ B₃.toSchPseudofunctor) ≫ b₃ ≅
      (m₁ ≫ p₁ : P.toSchPseudofunctor ⟶ B₁.toSchPseudofunctor) ≫ b₁)
    (κ : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩),
      Z₃ T (fib[m₃,⟨op T⟩].obj y) ⟶ Z₁ T (fib[m₁,⟨op T⟩].obj y))
    (hκ : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩),
      (MarkedCurveSections.familyHom (T := T) ((w.hom.as.app ⟨op T⟩).toNatTrans.app y)).left.hom ≫
        τ₁ T (fib[m₁,⟨op T⟩].obj y) = τ₃ T (fib[m₃,⟨op T⟩].obj y) ≫ yoneda.map (κ T y))
    (π₁ : ∀ (T : Scheme.{0}) (a : M₁.toSchPseudofunctor.obj ⟨op T⟩), Z₁ T a ⟶ T)
    (hπ : ∀ (T : Scheme.{0}) (a : M₁.toSchPseudofunctor.obj ⟨op T⟩),
      τ₁ T a ≫ yoneda.map (π₁ T a) = (MarkedCurveSections.familyOf (T := T)
        (fib[b₁,⟨op T⟩].obj (fib[p₁,⟨op T⟩].obj a))).space.hom.hom)
    (r : W ⟶ S₂) (s : W ⟶ X) (t : W ⟶ Y)
    (hW : ∀ {T : Scheme.{0}} (a a' : T ⟶ W), a ≫ r = a' ≫ r → a ≫ s = a' ≫ s → a = a')
    (j : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩),
      Z₁ T (fib[m₁,⟨op T⟩].obj y) ⟶ W)
    (hjr : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩),
      j T y ≫ r = π₁ T (fib[m₁,⟨op T⟩].obj y) ≫ (fib[u,⟨op T⟩].obj y).down.as)
    (hjs : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩),
      v₁ T (fib[m₁,⟨op T⟩].obj y) = j T y ≫ s)
    (hjt : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩),
      v₃ T (fib[m₃,⟨op T⟩].obj y) = κ T y ≫ j T y ≫ t) :
    ∃ (p₂ : StackInGroupoids.Hom P B₂)
      (i₁ : StackInGroupoids.Hom B₂ B₁) (k₁ : StackInGroupoids.Hom C₂ C₁)
      (z₁ : Cell(P, B₁; m₁ ≫ p₁, p₂ ≫ i₁)) (d₁ : Cell(C₂, B₁; k₁ ≫ q₁, q₂ ≫ i₁))
      (i₃ : StackInGroupoids.Hom B₂ B₃) (k₃ : StackInGroupoids.Hom C₂ C₃)
      (z₃ : Cell(P, B₃; m₃ ≫ p₃, p₂ ≫ i₃)) (d₃ : Cell(C₂, B₃; k₃ ≫ q₃, q₂ ≫ i₃))
      (F : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (schemeStack W)),
      Nonempty (Cell(P, schemeStack S₂; p₂ ≫ s₂, u)) ∧
      (IsRepresentableWith (HoldsViaSome @Flat) i₁ ∧
        IsRepresentableWith (HoldsViaSome @Flat) k₁ ∧
        Nonempty (Cell(C₂, schemeStack S₁; k₁ ≫ t₁, t₂ ≫ schemeStackMap g₁)) ∧
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
          (squareComparison fib[m₁,T] fib[p₂,T] fib[p₁,T] fib[i₁,T] cell[z₁,T]).IsEquivalence) ∧
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
          (squareComparison fib[k₁,T] fib[q₂,T] fib[q₁,T] fib[i₁,T] cell[d₁,T]).IsEquivalence) ∧
        Nonempty (Cell(twoFibreProductStack p₂ q₂, schemeStack X;
          twoFiberProductCubeMap p₁ q₁ p₂ q₂ m₁ k₁ i₁ z₁ d₁ ≫ F₁, F ≫ schemeStackMap s))) ∧
      (IsRepresentableWith (HoldsViaSome @Flat) i₃ ∧
        IsRepresentableWith (HoldsViaSome @Flat) k₃ ∧
        Nonempty (Cell(C₂, schemeStack S₃; k₃ ≫ t₃, t₂ ≫ schemeStackMap g₃)) ∧
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
          (squareComparison fib[m₃,T] fib[p₂,T] fib[p₃,T] fib[i₃,T] cell[z₃,T]).IsEquivalence) ∧
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
          (squareComparison fib[k₃,T] fib[q₂,T] fib[q₃,T] fib[i₃,T] cell[d₃,T]).IsEquivalence) ∧
        Nonempty (Cell(twoFibreProductStack p₂ q₂, schemeStack Y;
          twoFiberProductCubeMap p₃ q₃ p₂ q₂ m₃ k₃ i₃ z₃ d₃ ≫ F₃, F ≫ schemeStackMap t))) ∧
      Nonempty (Cell(twoFibreProductStack p₂ q₂, schemeStack S₂; F ≫ schemeStackMap r,
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₂ q₂ : (twoFibreProductStack
          p₂ q₂).toSchPseudofunctor ⟶ C₂.toSchPseudofunctor) ≫ t₂)) := by
  -- The family of curves over `P`, as a map to the stack of curves over `S₂`.
  obtain ⟨p₂, ⟨v⟩, ⟨σ⟩⟩ := exists_hom_of_product_over_scheme (K := P.toSchPseudofunctor)
    (X := B₂.toSchPseudofunctor) b₂ s₂ hB₂
    ((m₁ ≫ p₁ : P.toSchPseudofunctor ⟶ B₁.toSchPseudofunctor) ≫ b₁) u
  -- The two squares stay Cartesian when `u` is replaced by `p₂ ≫ s₂`, which equals it.
  have sq₁ : ∀ f : StackInGroupoids.Hom P (schemeStack S₂), f = u →
      ∃ ρ : Cell(P, schemeStack S₁; m₁ ≫ p₁ ≫ s₁, f ≫ schemeStackMap g₁),
        ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m₁,T] fib[f,T]
          fib[(p₁ ≫ s₁ : M₁.toSchPseudofunctor ⟶ (schemeStack S₁).toSchPseudofunctor),T]
          fib[schemeStackMap g₁,T] cell[ρ,T]).IsEquivalence := by
    rintro f rfl
    exact ⟨ρ₁, hM₁⟩
  have sq₃ : ∀ f : StackInGroupoids.Hom P (schemeStack S₂), f = u →
      ∃ ρ : Cell(P, schemeStack S₃; m₃ ≫ p₃ ≫ s₃, f ≫ schemeStackMap g₃),
        ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[m₃,T] fib[f,T]
          fib[(p₃ ≫ s₃ : M₃.toSchPseudofunctor ⟶ (schemeStack S₃).toSchPseudofunctor),T]
          fib[schemeStackMap g₃,T] cell[ρ,T]).IsEquivalence := by
    rintro f rfl
    exact ⟨ρ₃, hM₃⟩
  have hu : (p₂ ≫ s₂ : P.toSchPseudofunctor ⟶ (schemeStack S₂).toSchPseudofunctor) = u :=
    hom_schemeStack_eq_of_iso σ
  obtain ⟨ρ₁', hM₁'⟩ := sq₁ (p₂ ≫ s₂) hu
  obtain ⟨ρ₃', hM₃'⟩ := sq₃ (p₂ ≫ s₂) hu
  obtain ⟨v₁', v₃', hv⟩ := exists_isos_of_two_factorizations (P := P.toSchPseudofunctor)
    (M₁ := M₁.toSchPseudofunctor) (B₁ := B₁.toSchPseudofunctor) (M₃ := M₃.toSchPseudofunctor)
    (B₃ := B₃.toSchPseudofunctor) m₁ p₁ b₁ m₃ p₃ b₃ v w
  obtain ⟨i₁, k₁, z₁, d₁, hi₁, hk₁, ht₁, hz₁, hd₁, hG₁⟩ := exists_targetMap_baseChange g₁
    b₁ s₁ b₂ s₂ hB₁ hB₂ c₁ t₁ c₂ t₂ hC₁ hC₂ q₁ q₂ e₁ f₁ e₂ f₂ p₁ p₂ m₁ v₁' ρ₁' hM₁'
    F₁ Z₁ τ₁ v₁ hF₁
  obtain ⟨i₃, k₃, z₃, d₃, hi₃, hk₃, ht₃, hz₃, hd₃, hG₃⟩ := exists_targetMap_baseChange g₃
    b₃ s₃ b₂ s₂ hB₃ hB₂ c₃ t₃ c₂ t₂ hC₃ hC₂ q₃ q₂ e₃ f₃ e₂ f₂ p₃ p₂ m₃ v₃' ρ₃' hM₃'
    F₃ Z₃ τ₃ v₃ hF₃
  -- Composites of maps of total spaces, for families over a fixed scheme.
  have hcomp {T : Scheme.{0}} {A B C : MarkedCurveSections.Family n T} (a : A ⟶ B) (c : A ⟶ C)
      (k : B ⟶ C) (h : a ≫ k = c) {Z Z' : Scheme.{0}}
      (ζ : (MarkedCurveSections.familyOf C).space.left.obj ⟶ yoneda.obj Z')
      (ζ' : (MarkedCurveSections.familyOf B).space.left.obj ⟶ yoneda.obj Z) (l : Z ⟶ Z')
      (hl : (MarkedCurveSections.familyHom k).left.hom ≫ ζ = ζ' ≫ yoneda.map l) :
      ((MarkedCurveSections.familyHom a).left.hom ≫ ζ') ≫ yoneda.map l =
        (MarkedCurveSections.familyHom c).left.hom ≫ ζ := by
    subst h
    rw [familyHom_comp_left_hom, Category.assoc, Category.assoc, hl]
  have hbase {T : Scheme.{0}} {A B : MarkedCurveSections.Family n T} (a : A ⟶ B) {Z : Scheme.{0}}
      (ζ : (MarkedCurveSections.familyOf B).space.left.obj ⟶ yoneda.obj Z) (l : Z ⟶ T)
      (hl : ζ ≫ yoneda.map l = (MarkedCurveSections.familyOf B).space.hom.hom) :
      ((MarkedCurveSections.familyHom a).left.hom ≫ ζ) ≫ yoneda.map l =
        (MarkedCurveSections.familyOf A).space.hom.hom := by
    rw [Category.assoc, hl]
    exact congrArg (fun k => k.hom) (Over.w (MarkedCurveSections.familyHom a))
  have hκ' (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩) :
      ((MarkedCurveSections.familyHom (T := T)
        ((v₃'.hom.as.app ⟨op T⟩).toNatTrans.app y)).left.hom ≫ τ₃ T (fib[m₃,⟨op T⟩].obj y)) ≫
          yoneda.map (κ T y) =
        (MarkedCurveSections.familyHom (T := T)
          ((v₁'.hom.as.app ⟨op T⟩).toNatTrans.app y)).left.hom ≫ τ₁ T (fib[m₁,⟨op T⟩].obj y) :=
    hcomp _ _ ((w.hom.as.app ⟨op T⟩).toNatTrans.app y) (hv T y)
      (τ₁ T (fib[m₁,⟨op T⟩].obj y)) (τ₃ T (fib[m₃,⟨op T⟩].obj y)) (κ T y) (hκ T y)
  have hπ' (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩) :
      ((MarkedCurveSections.familyHom (T := T)
        ((v₁'.hom.as.app ⟨op T⟩).toNatTrans.app y)).left.hom ≫ τ₁ T (fib[m₁,⟨op T⟩].obj y)) ≫
          yoneda.map (π₁ T (fib[m₁,⟨op T⟩].obj y)) = (MarkedCurveSections.familyOf (T := T)
        (fib[b₂,⟨op T⟩].obj (fib[p₂,⟨op T⟩].obj y))).space.hom.hom :=
    hbase _ (τ₁ T (fib[m₁,⟨op T⟩].obj y)) (π₁ T (fib[m₁,⟨op T⟩].obj y))
      (hπ T (fib[m₁,⟨op T⟩].obj y))
  -- The two target maps on the points of the universal curve over `P`.
  have hG₁' (T : Scheme.{0}) (x : (twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨op T⟩) :=
    (hG₁ T x).trans (congrArg (_ ≫ ·) (hjs T x.fst))
  have hG₃' (T : Scheme.{0}) (x : (twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨op T⟩) :=
    (hG₃ T x).trans (congrArg (_ ≫ ·) (hjt T x.fst))
  have hF := exists_targetMap_of_common_curve p₂ q₂ b₂ c₂ e₂ r s t hW u
    (twoFiberProductCubeMap p₁ q₁ p₂ q₂ m₁ k₁ i₁ z₁ d₁ ≫ F₁)
    (twoFiberProductCubeMap p₃ q₃ p₂ q₂ m₃ k₃ i₃ z₃ d₃ ≫ F₃)
    (fun T y => Z₁ T (fib[m₁,⟨op T⟩].obj y)) (fun T y => Z₃ T (fib[m₃,⟨op T⟩].obj y))
    (fun T y => (MarkedCurveSections.familyHom (T := T)
      ((v₁'.hom.as.app ⟨op T⟩).toNatTrans.app y)).left.hom ≫ τ₁ T (fib[m₁,⟨op T⟩].obj y))
    (fun T y => (MarkedCurveSections.familyHom (T := T)
      ((v₃'.hom.as.app ⟨op T⟩).toNatTrans.app y)).left.hom ≫ τ₃ T (fib[m₃,⟨op T⟩].obj y))
    κ hκ' (fun T y => π₁ T (fib[m₁,⟨op T⟩].obj y)) hπ' j hjr hG₁' hG₃'
  obtain ⟨F, ⟨φ₁⟩, ⟨φ₃⟩, ⟨φ⟩⟩ := hF
  -- The map to `W` lies over `S₂`.
  have hr : Nonempty (Cell(twoFibreProductStack p₂ q₂, schemeStack S₂; F ≫ schemeStackMap r,
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₂ q₂ : (twoFibreProductStack
        p₂ q₂).toSchPseudofunctor ⟶ C₂.toSchPseudofunctor) ≫ t₂)) := by
    obtain ⟨f₂⟩ := f₂
    exact ⟨φ.symm ≪≫ whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₂ q₂) σ.symm ≪≫
      (α_ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₂ q₂) p₂ s₂).symm ≪≫
      whiskerRightIso (twoFibreProductComm p₂ q₂) s₂ ≪≫
      α_ (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₂ q₂) q₂ s₂ ≪≫
      whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₂ q₂) f₂⟩
  have h₁ := And.intro hi₁ (And.intro hk₁ (And.intro ht₁ (And.intro hz₁ (And.intro hd₁
    (Nonempty.intro φ₁)))))
  have h₃ := And.intro hi₃ (And.intro hk₃ (And.intro ht₃ (And.intro hz₃ (And.intro hd₃
    (Nonempty.intro φ₃)))))
  exact ⟨p₂, i₁, k₁, z₁, d₁, i₃, k₃, z₃, d₃, F, ⟨σ⟩, h₁, h₃, hr⟩

end HodgeAtoms
