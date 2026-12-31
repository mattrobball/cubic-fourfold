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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.section_cube
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat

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

/-- A section comparison on the base change cube also computes the target map. -/
theorem targetMap_of_sectionCube {n : ℕ} {S₁ S₂ : Scheme.{0}} (g : S₂ ⟶ S₁) [Flat g]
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
      Nonempty (Cell(B₂, schemeStack S₁; i ≫ s₁, s₂ ≫ schemeStackMap g)) ∧
      (∀ (T : Scheme.{0}) (x : (twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨op T⟩),
        let j := (cell[z,⟨op T⟩]).app x.fst ≪≫ fib[i,⟨op T⟩].mapIso x.iso ≪≫
          ((cell[d,⟨op T⟩]).app x.snd).symm
        (fib[c₁,⟨op T⟩].obj (fib[k,⟨op T⟩].obj x.snd)).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T)
            ((e₁.inv.as.app ⟨op T⟩).toNatTrans.app (fib[k,⟨op T⟩].obj x.snd) ≫
              fib[b₁,⟨op T⟩].map j.inv)).left.hom =
          ((fib[c₂,⟨op T⟩].obj x.snd).val.section_.hom ≫
            (MarkedCurveSections.familyHom (T := T) ((e₂.inv.as.app ⟨op T⟩).toNatTrans.app x.snd ≫
              fib[b₂,⟨op T⟩].map x.iso.inv)).left.hom) ≫
            (MarkedCurveSections.familyHom (T := T)
              ((v.hom.as.app ⟨op T⟩).toNatTrans.app x.fst)).left.hom) ∧
      ∀ (T : Scheme.{0}) (x : (twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨op T⟩),
        (fib[twoFiberProductCubeMap p₁ q₁ p₂ q₂ m k i z d ≫ F,⟨op T⟩].obj x).down.as =
          yoneda.preimage (((fib[c₂,⟨op T⟩].obj x.snd).val.section_.hom ≫
            (MarkedCurveSections.familyHom (T := T) ((e₂.inv.as.app ⟨op T⟩).toNatTrans.app x.snd ≫
              fib[b₂,⟨op T⟩].map x.iso.inv)).left.hom) ≫
            (MarkedCurveSections.familyHom (T := T)
              ((v.hom.as.app ⟨op T⟩).toNatTrans.app x.fst)).left.hom ≫
              τ T (fib[m,⟨op T⟩].obj x.fst)) ≫ f T (fib[m,⟨op T⟩].obj x.fst) := by
  obtain ⟨i, k, z, d, hi, hk, ht, hz, hd, hbase, hs⟩ := exists_sectionCube_baseChange
    g b₁ s₁ b₂ s₂ hB₁ hB₂ c₁ t₁ c₂ t₂ hC₁ hC₂ q₁ q₂ e₁ f₁ e₂ f₂ p₁ p₂ m v ρ hM
  refine ⟨i, k, z, d, hi, hk, ht, hz, hd, hbase, hs, fun T x => ?_⟩
  refine (congrArg (fun y => (fib[F,⟨op T⟩].obj y).down.as)
    (twoFiberProductCubeMap_obj p₁ q₁ p₂ q₂ m k i z d ⟨op T⟩ x)).trans ((hF T _ _ _).trans ?_)
  refine congrArg (fun r => yoneda.preimage r ≫ f T (fib[m,⟨op T⟩].obj x.fst)) ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ τ T (fib[m,⟨op T⟩].obj x.fst)) (hs T x)).trans (Category.assoc _ _ _))

end HodgeAtoms
