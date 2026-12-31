module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.target_base
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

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

/-- Comparison with the ordinary target for a vertical subfamily. Only
the universal curve is pulled back. The map into the moduli stack may
factor through an open locus. -/
theorem verticalTargetEvaluation {n : ℕ} {S₁ S₂ : Scheme.{0}} (g : S₂ ⟶ S₁) [Smooth g]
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
    (m : StackInGroupoids.Hom P M₁) (v : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := P.toSchPseudofunctor) (G := markedCurveStack.{0} n)) (p₂.vcomp b₂) (m.vcomp (p₁.vcomp b₁)))
    (ρ : Cell(P, schemeStack S₁; m ≫ p₁ ≫ s₁, (p₂ ≫ s₂) ≫ schemeStackMap g))
    {Y : Scheme.{0}}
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
            fib[b₁,⟨op T⟩].map j.inv)).left.hom ≫ τ T a) ≫ f T a)
    (Ξ : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (schemeStack Y))
    (W : ∀ T : Scheme.{0}, P.toSchPseudofunctor.obj ⟨op T⟩ → Scheme.{0})
    (σ : ∀ (T : Scheme.{0}) (a : P.toSchPseudofunctor.obj ⟨op T⟩),
      (MarkedCurveSections.familyOf (T := T)
        (fib[b₂,⟨op T⟩].obj (fib[p₂,⟨op T⟩].obj a))).space.left.obj ⟶ yoneda.obj (W T a))
    (l : ∀ (T : Scheme.{0}) (a : P.toSchPseudofunctor.obj ⟨op T⟩), W T a ⟶ Y)
    (hΞ : ∀ (T : Scheme.{0}) (a : P.toSchPseudofunctor.obj ⟨op T⟩)
      (c : C₂.toSchPseudofunctor.obj ⟨op T⟩)
      (j : fib[p₂,⟨op T⟩].obj a ≅ fib[q₂,⟨op T⟩].obj c),
      (fib[Ξ,⟨op T⟩].obj ⟨a, c, j⟩).down.as =
        yoneda.preimage ((fib[c₂,⟨op T⟩].obj c).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T) ((e₂.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
            fib[b₂,⟨op T⟩].map j.inv)).left.hom ≫ σ T a) ≫ l T a)
    (κ : ∀ (T : Scheme.{0}) (x : P.toSchPseudofunctor.obj ⟨op T⟩),
      W T x ⟶ Z T (fib[m,⟨op T⟩].obj x))
    (hw : ∀ (T : Scheme.{0}) (x : P.toSchPseudofunctor.obj ⟨op T⟩), (MarkedCurveSections.familyHom (T := T)
        (show fib[b₂,⟨op T⟩].obj (fib[p₂,⟨op T⟩].obj x) ⟶
          fib[b₁,⟨op T⟩].obj (fib[p₁,⟨op T⟩].obj (fib[m,⟨op T⟩].obj x)) from
          (v.hom.as.app ⟨op T⟩).toNatTrans.app x)).left.hom ≫ τ T (fib[m,⟨op T⟩].obj x) =
          σ T x ≫ yoneda.map (κ T x))
    (hl : ∀ T x, κ T x ≫ f T (fib[m,⟨op T⟩].obj x) = l T x) :
    ∃ (i : StackInGroupoids.Hom B₂ B₁) (k : StackInGroupoids.Hom C₂ C₁)
      (z : Cell(P, B₁; m ≫ p₁, p₂ ≫ i)) (d : Cell(C₂, B₁; k ≫ q₁, q₂ ≫ i)),
      IsRepresentableWith (HoldsViaSome @Smooth) i ∧
      IsTwoCartesian i s₂ s₁ (schemeStackMap g) ∧
      Nonempty (Cell(B₂, schemeStack S₁; i ≫ s₁, s₂ ≫ schemeStackMap g)) ∧
      Nonempty (Cell(C₂, schemeStack S₁; k ≫ t₁, t₂ ≫ schemeStackMap g)) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (squareComparison fib[k,T] fib[q₂,T] fib[q₁,T] fib[i,T] cell[d,T]).IsEquivalence) ∧
      Nonempty (Cell(twoFibreProductStack p₂ q₂, schemeStack Y;
        twoFiberProductCubeMap p₁ q₁ p₂ q₂ m k i z d ≫ F, Ξ)) := by
  obtain ⟨i, k, z, d, hi, hcart, hs, ht, hd, h⟩ := verticalTarget_baseChange g
    b₁ s₁ b₂ s₂ hB₁ hB₂ c₁ t₁ c₂ t₂ hC₁ hC₂ q₁ q₂ e₁ f₁ e₂ f₂ p₁ p₂ m v ρ F Z τ f hF
  refine ⟨i, k, z, d, hi, hcart, hs, ht, hd, ⟨eqToIso ?_⟩⟩
  apply strongTrans_eq_of_pt
  intro T x
  refine (h T x).trans (Eq.trans ?_ (hΞ T x.fst x.snd x.iso).symm)
  rw [hw, ← Category.assoc _ (σ T x.fst), Functor.preimage_comp, Functor.preimage_map,
    Category.assoc, hl, Category.assoc]

end HodgeAtoms
