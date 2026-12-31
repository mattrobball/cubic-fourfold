module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.curve_point
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.obj

/-! # The target map after a change of base

The target map of a family of maps from curves sends a point of the universal curve to the value of
the map at the section defined by the point. This rule is kept by a change of base of the family,
of the stack of prestable curves and of the universal curve. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- The value of the target map `F` at the image of a point of the universal curve under a change
of base: the section over the new base, carried to the curve of the family of maps by the comparison
of the two families of curves, followed by the family of maps. -/
theorem targetMap_cubeMap {n : ℕ} {M₁ B₁ B₂ C₁ C₂ P : SchPseudofunctor.{0}}
    (q₁ : C₁ ⟶ B₁) (b₁ : B₁ ⟶ markedCurveStack.{0} n)
    (c₁ : C₁ ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e₁ : q₁ ≫ b₁ ≅ c₁ ≫ (universalPrestableCurve.{0} n).data.projection)
    (q₂ : C₂ ⟶ B₂) (b₂ : B₂ ⟶ markedCurveStack.{0} n)
    (c₂ : C₂ ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e₂ : q₂ ≫ b₂ ≅ c₂ ≫ (universalPrestableCurve.{0} n).data.projection)
    (i : B₂ ⟶ B₁) (k : C₂ ⟶ C₁) (d : k ≫ q₁ ≅ q₂ ≫ i) (ib : i ≫ b₁ ≅ b₂) (kc : k ≫ c₁ ≅ c₂)
    (hd : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : C₂.obj T),
      (fib[b₁,T].map ((d.hom.as.app T).toNatTrans.app x) ≫
          (ib.hom.as.app T).toNatTrans.app (fib[q₂,T].obj x)) ≫ (e₂.hom.as.app T).toNatTrans.app x =
        (e₁.hom.as.app T).toNatTrans.app (fib[k,T].obj x) ≫
          fib[(universalPrestableCurve.{0} n).data.projection,T].map
            ((kc.hom.as.app T).toNatTrans.app x))
    (p₁ : M₁ ⟶ B₁) (p₂ : P ⟶ B₂) (m : P ⟶ M₁) (z : m ≫ p₁ ≅ p₂ ≫ i) {Y : Scheme.{0}}
    (F : TauCeti.Stack.twoFiberProduct.{1, 0} p₁ q₁ ⟶ (schemeStack Y).toSchPseudofunctor)
    (Z : ∀ T : Scheme.{0}, M₁.obj ⟨op T⟩ → Scheme.{0})
    (τ : ∀ (T : Scheme.{0}) (a : M₁.obj ⟨op T⟩),
      (MarkedCurveSections.familyOf (T := T)
        (fib[b₁,⟨op T⟩].obj (fib[p₁,⟨op T⟩].obj a))).space.left.obj ⟶ yoneda.obj (Z T a))
    (f : ∀ (T : Scheme.{0}) (a : M₁.obj ⟨op T⟩), Z T a ⟶ Y)
    (hF : ∀ (T : Scheme.{0}) (a : M₁.obj ⟨op T⟩) (c : C₁.obj ⟨op T⟩)
      (j : fib[p₁,⟨op T⟩].obj a ≅ fib[q₁,⟨op T⟩].obj c),
      (fib[F,⟨op T⟩].obj ⟨a, c, j⟩).down.as =
        yoneda.preimage ((fib[c₁,⟨op T⟩].obj c).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T) ((e₁.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
            fib[b₁,⟨op T⟩].map j.inv)).left.hom ≫ τ T a) ≫ f T a)
    (T : Scheme.{0}) (x : (TauCeti.Stack.twoFiberProduct.{1, 0} p₂ q₂).obj ⟨op T⟩) :
    (fib[twoFiberProductCubeMap p₁ q₁ p₂ q₂ m k i z d ≫ F,⟨op T⟩].obj x).down.as =
      yoneda.preimage (((fib[c₂,⟨op T⟩].obj x.snd).val.section_.hom ≫
        (MarkedCurveSections.familyHom (T := T) ((e₂.inv.as.app ⟨op T⟩).toNatTrans.app x.snd ≫
          fib[b₂,⟨op T⟩].map x.iso.inv)).left.hom) ≫
        (MarkedCurveSections.familyHom (T := T)
          ((ib.inv.as.app ⟨op T⟩).toNatTrans.app (fib[p₂,⟨op T⟩].obj x.fst) ≫
            fib[b₁,⟨op T⟩].map ((z.inv.as.app ⟨op T⟩).toNatTrans.app x.fst))).left.hom ≫
          τ T (fib[m,⟨op T⟩].obj x.fst)) ≫ f T (fib[m,⟨op T⟩].obj x.fst) := by
  refine (congrArg (fun y => (fib[F,⟨op T⟩].obj y).down.as)
    (twoFiberProductCubeMap_obj p₁ q₁ p₂ q₂ m k i z d ⟨op T⟩ x)).trans ((hF T _ _ _).trans ?_)
  refine congrArg (fun r => yoneda.preimage r ≫ f T (fib[m,⟨op T⟩].obj x.fst)) ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ τ T (fib[m,⟨op T⟩].obj x.fst)) ?_
  refine curveSection_baseChange q₁ b₁ c₁ e₁ q₂ b₂ c₂ e₂ i k d ib kc hd (m ≫ p₁) p₂ z T x.fst x.snd
    x.iso _ ?_
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
    Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
    Pseudofunctor.StrongTrans.isoApp_inv, Category.assoc]

end HodgeAtoms
