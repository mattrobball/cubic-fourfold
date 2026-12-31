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
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.curve_point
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

/-- A flat base change of the product charts can be chosen so the induced cube
carries the universal section by the prescribed comparison of families. -/
theorem exists_sectionCube_baseChange {n : ℕ} {S₁ S₂ : Scheme.{0}} (g : S₂ ⟶ S₁) [Flat g]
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
      fib[schemeStackMap g,T] cell[ρ,T]).IsEquivalence) :
    ∃ (i : StackInGroupoids.Hom B₂ B₁) (k : StackInGroupoids.Hom C₂ C₁)
      (z : Cell(P, B₁; m ≫ p₁, p₂ ≫ i)) (d : Cell(C₂, B₁; k ≫ q₁, q₂ ≫ i)),
      IsRepresentableWith (HoldsViaSome @Flat) i ∧ IsRepresentableWith (HoldsViaSome @Flat) k ∧
      Nonempty (Cell(C₂, schemeStack S₁; k ≫ t₁, t₂ ≫ schemeStackMap g)) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (squareComparison fib[m,T] fib[p₂,T] fib[p₁,T] fib[i,T] cell[z,T]).IsEquivalence) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (squareComparison fib[k,T] fib[q₂,T] fib[q₁,T] fib[i,T] cell[d,T]).IsEquivalence) ∧
      Nonempty (Cell(B₂, schemeStack S₁; i ≫ s₁, s₂ ≫ schemeStackMap g)) ∧
      ∀ (T : Scheme.{0}) (x : (twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨op T⟩),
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
              ((v.hom.as.app ⟨op T⟩).toNatTrans.app x.fst)).left.hom := by
  let π := (universalPrestableCurve.{0} n).data.projection
  obtain ⟨i, k, d, ib, kc, ⟨is⟩, ⟨kt⟩, hdw, hd⟩ := exists_product_over_scheme_square
    (B₁ := B₁.toSchPseudofunctor) (B₂ := B₂.toSchPseudofunctor)
    (C₁ := C₁.toSchPseudofunctor) (C₂ := C₂.toSchPseudofunctor)
    π (schemeStackMap g) b₁ s₁ b₂ s₂ hB₁ hB₂ c₁ t₁ c₂ t₂ hC₁ hC₂ q₁ q₂ e₁ f₁ e₂ f₂
  obtain ⟨z, hz, hzc⟩ := exists_cartesian_of_product_over_scheme
    (M₁ := M₁.toSchPseudofunctor) (M₂ := P.toSchPseudofunctor) b₁ s₁ b₂ s₂ hB₁ hB₂
    (schemeStackMap g) i ib is p₁ p₂ m v.symm ρ hM
  refine ⟨i, k, z, d, ?_, ?_, ⟨kt⟩, hzc, hd, ⟨is⟩, fun T x => ?_⟩
  · exact isRepresentableWith_of_squareComparison i s₂ s₁ (schemeStackMap g) is
      (product_over_scheme_baseChange b₁ s₁ b₂ s₂ hB₁ hB₂ (schemeStackMap g) i ⟨ib⟩ is)
      (schemeStackMap_representableFlat g)
  · exact isRepresentableWith_of_squareComparison k t₂ t₁ (schemeStackMap g) kt
      (product_over_scheme_baseChange c₁ t₁ c₂ t₂ hC₁ hC₂ (schemeStackMap g) k ⟨kc⟩ kt)
      (schemeStackMap_representableFlat g)
  · intro j
    have hj : j.inv = (d.hom.as.app ⟨op T⟩).toNatTrans.app x.snd ≫
        fib[i,⟨op T⟩].map x.iso.inv ≫ (z.inv.as.app ⟨op T⟩).toNatTrans.app x.fst := by
      simp only [j, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
        Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
        Pseudofunctor.StrongTrans.isoApp_inv, Category.assoc]
    refine (curveSection_baseChange q₁ b₁ c₁ e₁ q₂ b₂ c₂ e₂ i k d ib kc hdw
      (m ≫ p₁) p₂ z T x.fst x.snd x.iso j hj).trans ?_
    refine congrArg (_ ≫ ·) ?_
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
    have h := hz ⟨op T⟩ x.fst
    have aux {V : Type 1} [Category.{0} V] {a b c : V} {f : a ⟶ b} {f' : b ⟶ a}
        {g : b ⟶ c} {g' : c ⟶ b} {v : c ⟶ a} {v' : a ⟶ c} (hf : f' ≫ f = 𝟙 _)
        (hg : g' ≫ g = 𝟙 _) (hv : v' ≫ v = 𝟙 _) (he : f ≫ g = v') : g' ≫ f' = v := by
      have ha : g' ≫ f' ≫ v' = 𝟙 _ := by rw [← he, reassoc_of% hf, hg]
      have hb : (g' ≫ f' ≫ v') ≫ v = g' ≫ f' := by simp [hv]
      exact hb.symm.trans ((congrArg (· ≫ v) ha).trans (Category.id_comp _))
    exact aux h1 h2 h3 h

end HodgeAtoms
