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
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cube_geometry
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.square
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.cube
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement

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

local notation "h[" S "]" => StackInGroupoids.toSchPseudofunctor (schemeStack S)

private theorem verticalProductCell {B₁ B₂ M₁ M₂ G : SchPseudofunctor.{0}}
    {S₁ S₂ : Scheme.{0}} (b₁ : B₁ ⟶ G) (s₁ : B₁ ⟶ h[S₁]) (b₂ : B₂ ⟶ G) (s₂ : B₂ ⟶ h[S₂])
    (h₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₁,T].prod' fib[s₁,T]).IsEquivalence)
    (g : h[S₂] ⟶ h[S₁]) (i : B₂ ⟶ B₁) (e : i ≫ b₁ ≅ b₂) (σ : i ≫ s₁ ≅ s₂ ≫ g)
    (p₁ : M₁ ⟶ B₁) (p₂ : M₂ ⟶ B₂) (τ : M₂ ⟶ M₁)
    (w : p₂ ≫ b₂ ≅ τ ≫ p₁ ≫ b₁) (ρ : τ ≫ p₁ ≫ s₁ ≅ (p₂ ≫ s₂) ≫ g) :
    ∃ c : τ ≫ p₁ ≅ p₂ ≫ i, ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : M₂.obj T),
      (e.inv.as.app T).toNatTrans.app (fib[p₂,T].obj x) ≫
        fib[b₁,T].map ((c.inv.as.app T).toNatTrans.app x) =
        (w.hom.as.app T).toNatTrans.app x := by
  obtain ⟨c, hc⟩ := exists_iso_of_product_over_scheme b₁ s₁ h₁ (p₂ ≫ i) (τ ≫ p₁)
    (α_ p₂ i b₁ ≪≫ whiskerLeftIso p₂ e ≪≫ w ≪≫ (α_ τ p₁ b₁).symm)
    ⟨(α_ τ p₁ s₁ ≪≫ ρ ≪≫ α_ p₂ s₂ g ≪≫ whiskerLeftIso p₂ σ.symm ≪≫ (α_ p₂ i s₁).symm).symm⟩
  refine ⟨c.symm, fun T x => ?_⟩
  have he : (e.inv.as.app T).toNatTrans.app (fib[p₂,T].obj x) ≫
      (e.hom.as.app T).toNatTrans.app (fib[p₂,T].obj x) = 𝟙 _ :=
    congrArg (fun t => (t.as.app T).toNatTrans.app (fib[p₂,T].obj x)) e.inv_hom_id
  refine (congrArg ((e.inv.as.app T).toNatTrans.app (fib[p₂,T].obj x) ≫ ·) (hc T x)).trans ?_
  change _ ≫ (𝟙 _ ≫ (e.hom.as.app T).toNatTrans.app (fib[p₂,T].obj x) ≫
    (w.hom.as.app T).toNatTrans.app x ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id, reassoc_of% he]

/-- Comparison with the ordinary target for a vertical subfamily. Only
the universal curve is pulled back. The map into the moduli stack may
factor through an open locus. -/
theorem verticalTarget_baseChange {n : ℕ} {S₁ S₂ : Scheme.{0}} (g : S₂ ⟶ S₁) [Smooth g]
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
            fib[b₁,⟨op T⟩].map j.inv)).left.hom ≫ τ T a) ≫ f T a) :
    ∃ (i : StackInGroupoids.Hom B₂ B₁) (k : StackInGroupoids.Hom C₂ C₁)
      (z : Cell(P, B₁; m ≫ p₁, p₂ ≫ i)) (d : Cell(C₂, B₁; k ≫ q₁, q₂ ≫ i)),
      IsRepresentableWith (HoldsViaSome @Smooth) i ∧
      IsTwoCartesian i s₂ s₁ (schemeStackMap g) ∧
      Nonempty (Cell(B₂, schemeStack S₁; i ≫ s₁, s₂ ≫ schemeStackMap g)) ∧
      Nonempty (Cell(C₂, schemeStack S₁; k ≫ t₁, t₂ ≫ schemeStackMap g)) ∧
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
  obtain ⟨z, hz⟩ := verticalProductCell b₁ s₁ b₂ s₂ hB₁ (schemeStackMap g) i ib is p₁ p₂ m v ρ
  have hsq := product_over_scheme_baseChange b₁ s₁ b₂ s₂ hB₁ hB₂ (schemeStackMap g) i ⟨ib⟩ is
  obtain ⟨sq, -⟩ := exists_squareAt_of_squareComparison (M₁ := B₁) (M₂ := B₂) s₁ s₂ i (schemeStackMap g) is hsq
  refine ⟨i, k, z, d, ?_, ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩, ⟨is⟩, ⟨kt⟩, hd,
    fun T x => ?_⟩
  · exact isRepresentableWith_of_squareComparison i s₂ s₁ (schemeStackMap g) is hsq
      (schemeMap_isRepresentableWith (P := @Smooth) g inferInstance)
  · refine (targetMap_cubeMap (M₁ := M₁.toSchPseudofunctor) (P := P.toSchPseudofunctor)
      q₁ b₁ c₁ e₁ q₂ b₂ c₂ e₂ i k d ib kc hdw p₁ p₂ m z F Z τ f hF T x).trans ?_
    rw [hz ⟨op T⟩ x.fst]

end HodgeAtoms
