module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Ring.Rat
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u



set_option backward.isDefEq.respectTransparency false
/-- An isomorphism between schemes gives an equivalence on all fibres. -/
theorem schemeStackMap_isFiberwiseEquiv_of_isIso {X Y : Scheme.{u}} (α : X ≅ Y) :
    (schemeStackMap α.hom).IsFiberwiseEquiv := by
  refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => ?_
  let F := ((schemeStackMap α.hom).app ⟨op T⟩).toFunctor
  let G := ((schemeStackMap α.inv).app ⟨op T⟩).toFunctor
  have hFG : F ⋙ G ≅ 𝟭 _ := NatIso.ofComponents
    (fun x => eqToIso (by
      rcases x with ⟨⟨f⟩⟩
      change ((schemeStackMap α.inv).app ⟨op T⟩).toFunctor.obj
        (((schemeStackMap α.hom).app ⟨op T⟩).toFunctor.obj ⟨⟨f⟩⟩) = ⟨⟨f⟩⟩
      rw [schemeStackMap_def, schemeStackMap_def]
      apply ULift.ext; apply Discrete.ext
      change (f ≫ α.hom) ≫ α.inv = f
      rw [Category.assoc, α.hom_inv_id, Category.comp_id]))
    (fun {x y} _ =>
      (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (T := T) (F := yoneda.obj X) _ _).elim _ _)
  have hGF : G ⋙ F ≅ 𝟭 _ := NatIso.ofComponents
    (fun x => eqToIso (by
      rcases x with ⟨⟨f⟩⟩
      change ((schemeStackMap α.hom).app ⟨op T⟩).toFunctor.obj
        (((schemeStackMap α.inv).app ⟨op T⟩).toFunctor.obj ⟨⟨f⟩⟩) = ⟨⟨f⟩⟩
      rw [schemeStackMap_def, schemeStackMap_def]
      apply ULift.ext; apply Discrete.ext
      change (f ≫ α.inv) ≫ α.hom = f
      rw [Category.assoc, α.inv_hom_id, Category.comp_id]))
    (fun {x y} _ =>
      (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (T := T) (F := yoneda.obj Y) _ _).elim _ _)
  exact CategoryTheory.Functor.IsEquivalence.mk' G hFG.symm hGF


open scoped TensorProduct

/-- A nonzero natural multiple of a rationalized element comes from an integral element. -/
theorem rationalTensorMultiple {A : Type*} [AddCommGroup A] (z : ℚ ⊗[ℤ] A) :
    ∃ (N : ℕ) (_ : N ≠ 0) (a : A), (1 : ℚ) ⊗ₜ[ℤ] a = N • z := by
  induction z using TensorProduct.inductionOn with
  | tmul q a =>
    refine ⟨q.den, q.den_ne_zero, q.num • a, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', zsmul_eq_mul,
      nsmul_eq_mul, Rat.den_mul_eq_num, mul_one]
  | add x y hx hy =>
    obtain ⟨m, hm, a, ha⟩ := hx
    obtain ⟨n, hn, b, hb⟩ := hy
    refine ⟨m*n, mul_ne_zero hm hn, n • a + m • b, ?_⟩
    rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      ha, hb, smul_add,
      ← mul_smul, ← mul_smul, Nat.mul_comm n m]

end HodgeAtoms.Stack
