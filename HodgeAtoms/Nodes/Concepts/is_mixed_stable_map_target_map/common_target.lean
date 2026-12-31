module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_of_common_points

/-! # Two target maps on the same universal curve

Let a family of curves carry two maps, to schemes `X` and `Y`, which come from one map to a scheme
`W`. Then the two target maps on the pullback of the universal curve come from one map to `W`. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Let `P` be a stack with a family of curves, given by `p` and `b`, and let the total spaces of
its curves map to schemes `Z₁` and `Z₃`, compatibly with `κ : Z₃ ⟶ Z₁`. Let `j : Z₁ ⟶ W` be maps
such that `j` followed by `W ⟶ U` is the structure map followed by `u`. If `G₁` and `G₃` send a
point of the pulled back universal curve to the section it defines followed by `j` and `W ⟶ X`, and
by `κ`, `j` and `W ⟶ Y`, then they come from one map to `W`, which lies over `u`. -/
theorem exists_targetMap_of_common_curve {n : ℕ} {P B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom P B) (q : StackInGroupoids.Hom C B)
    (b : B.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (c₁ : C.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e : q ≫ b ≅ c₁ ≫ (universalPrestableCurve.{0} n).data.projection)
    {W U X Y : Scheme.{0}} (r : W ⟶ U) (s : W ⟶ X) (t : W ⟶ Y)
    (hW : ∀ {T : Scheme.{0}} (a a' : T ⟶ W), a ≫ r = a' ≫ r → a ≫ s = a' ≫ s → a = a')
    (u : StackInGroupoids.Hom P (schemeStack U))
    (G₁ : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack X))
    (G₃ : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (Z₁ Z₃ : ∀ T : Scheme.{0}, P.toSchPseudofunctor.obj ⟨op T⟩ → Scheme.{0})
    (τ₁ : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩),
      (MarkedCurveSections.familyOf (T := T)
        (fib[b,⟨op T⟩].obj (fib[p,⟨op T⟩].obj y))).space.left.obj ⟶ yoneda.obj (Z₁ T y))
    (τ₃ : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩),
      (MarkedCurveSections.familyOf (T := T)
        (fib[b,⟨op T⟩].obj (fib[p,⟨op T⟩].obj y))).space.left.obj ⟶ yoneda.obj (Z₃ T y))
    (κ : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩), Z₃ T y ⟶ Z₁ T y)
    (hκ : ∀ T y, τ₃ T y ≫ yoneda.map (κ T y) = τ₁ T y)
    (π₁ : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩), Z₁ T y ⟶ T)
    (hπ : ∀ T y, τ₁ T y ≫ yoneda.map (π₁ T y) = (MarkedCurveSections.familyOf (T := T)
      (fib[b,⟨op T⟩].obj (fib[p,⟨op T⟩].obj y))).space.hom.hom)
    (j : ∀ (T : Scheme.{0}) (y : P.toSchPseudofunctor.obj ⟨op T⟩), Z₁ T y ⟶ W)
    (hj : ∀ T y, j T y ≫ r = π₁ T y ≫ (fib[u,⟨op T⟩].obj y).down.as)
    (hG₁ : ∀ (T : Scheme.{0}) (x : (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op T⟩),
      (fib[G₁,⟨op T⟩].obj x).down.as =
        yoneda.preimage (((fib[c₁,⟨op T⟩].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T) ((e.inv.as.app ⟨op T⟩).toNatTrans.app x.snd ≫
            fib[b,⟨op T⟩].map x.iso.inv)).left.hom) ≫ τ₁ T x.fst) ≫ j T x.fst ≫ s)
    (hG₃ : ∀ (T : Scheme.{0}) (x : (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op T⟩),
      (fib[G₃,⟨op T⟩].obj x).down.as =
        yoneda.preimage (((fib[c₁,⟨op T⟩].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T) ((e.inv.as.app ⟨op T⟩).toNatTrans.app x.snd ≫
            fib[b,⟨op T⟩].map x.iso.inv)).left.hom) ≫ τ₃ T x.fst) ≫
          κ T x.fst ≫ j T x.fst ≫ t) :
    ∃ F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack W),
      Nonempty (Cell(twoFibreProductStack p q, schemeStack X; G₁, F ≫ schemeStackMap s)) ∧
      Nonempty (Cell(twoFibreProductStack p q, schemeStack Y; G₃, F ≫ schemeStackMap t)) ∧
      Nonempty (Cell(twoFibreProductStack p q, schemeStack U;
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q ≫ u, F ≫ schemeStackMap r)) := by
  -- The section of the curve defined by a point of the universal curve.
  let σ (T : Scheme.{0}) (x : (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op T⟩) :=
    (fib[c₁,⟨op T⟩].obj x.snd).val.section_.hom ≫
      (MarkedCurveSections.familyHom (T := T) ((e.inv.as.app ⟨op T⟩).toNatTrans.app x.snd ≫
        fib[b,⟨op T⟩].map x.iso.inv)).left.hom
  have hσ (T : Scheme.{0}) (x : (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op T⟩) :
      σ T x ≫ (MarkedCurveSections.familyOf (T := T)
        (fib[b,⟨op T⟩].obj (fib[p,⟨op T⟩].obj x.fst))).space.hom.hom = 𝟙 (yoneda.obj T) := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (congrArg (fun k => k.hom) (Over.w (MarkedCurveSections.familyHom
      (T := T) ((e.inv.as.app ⟨op T⟩).toNatTrans.app x.snd ≫
        fib[b,⟨op T⟩].map x.iso.inv))))).trans ?_
    exact congrArg (fun k => k.hom) (fib[c₁,⟨op T⟩].obj x.snd).val.id
  let g (T : Scheme.{0}) (x : (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op T⟩) : T ⟶ W :=
    yoneda.preimage (σ T x ≫ τ₁ T x.fst) ≫ j T x.fst
  have hgr (T : Scheme.{0}) (x : (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op T⟩) :
      (fib[TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q ≫ u,⟨op T⟩].obj x).down.as =
        g T x ≫ r := by
    have h1 : yoneda.preimage (σ T x ≫ τ₁ T x.fst) ≫ π₁ T x.fst = 𝟙 T := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_preimage]
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hπ T x.fst)).trans ?_)
      exact (hσ T x).trans (yoneda.map_id T).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (hj T x.fst)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact ((congrArg (· ≫ (fib[u,⟨op T⟩].obj x.fst).down.as) h1).trans (Category.id_comp _)).symm
  have hgs (T : Scheme.{0}) (x : (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op T⟩) :
      (fib[G₁,⟨op T⟩].obj x).down.as = g T x ≫ s :=
    (hG₁ T x).trans (Category.assoc _ _ _).symm
  have hgt (T : Scheme.{0}) (x : (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op T⟩) :
      (fib[G₃,⟨op T⟩].obj x).down.as = g T x ≫ t := by
    have h1 : yoneda.preimage (σ T x ≫ τ₃ T x.fst) ≫ κ T x.fst =
        yoneda.preimage (σ T x ≫ τ₁ T x.fst) := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage]
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hκ T x.fst))
    refine (hG₃ T x).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ j T x.fst ≫ t) h1).trans (Category.assoc _ _ _).symm
  obtain ⟨F, hF⟩ := exists_schemeStack_hom_of_common_points
    (K := twoFibreProductStack p q) r s hW
    (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q ≫ u) G₁ g hgr hgs
  exact ⟨F, hF s G₁ hgs, hF t G₃ hgt, hF r _ hgr⟩

end HodgeAtoms
