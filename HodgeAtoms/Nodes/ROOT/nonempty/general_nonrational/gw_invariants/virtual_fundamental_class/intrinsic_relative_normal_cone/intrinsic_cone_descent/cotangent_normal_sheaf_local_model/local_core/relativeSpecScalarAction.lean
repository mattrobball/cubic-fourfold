module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_scaling
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.scheme_scalar_action

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- The cone of any quasi-coherent module carries its pointwise scaling action. -/
theorem exists_relativeSpecScalarAction {U B : Scheme.{0}} (ground : U ⟶ B)
    (F : QuasicoherentSheaf U) :
    let V := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op F)).X
    ∃ A : PointedContractingA1Action (schemeStack U) (schemeStack V.left)
        (schemeStackMap V.hom) (schemeStackMap ground),
      ∀ (T : Over U) (s : Γ(T.left, ⊤)) (x : T ⟶ V),
        (A.m T.left s).obj ⟨⟨x.left⟩⟩ = ⟨⟨(conormalScalePoint F T s x).left⟩⟩ := by
  intro V
  let z := conormalZeroPoint F (Over.mk (𝟙 U))
  let a (R : Scheme.{0}) (x : R ⟶ V.left) (s : Γ(R, ⊤)) : R ⟶ V.left :=
    (conormalScalePoint F (Over.mk (x ≫ V.hom)) s (Over.homMk x rfl)).left
  have point (R : Scheme.{0}) (x : R ⟶ V.left) (s : Γ(R, ⊤)) (c : R ⟶ U)
      (e : x ≫ V.hom = c) :
      a R x s = (conormalScalePoint F (Over.mk c) s (Over.homMk x e)).left := by
    subst c
    rfl
  have ev (T : Over U) (w : T ⟶ V) (s : Γ(T.left, ⊤)) :
      a T.left w.left s = (conormalScalePoint F T s w).left :=
    point T.left w.left s T.hom (Over.w w)
  have over (R : Scheme.{0}) (x : R ⟶ V.left) (s : Γ(R, ⊤)) : a R x s ≫ V.hom = x ≫ V.hom :=
    Over.w (conormalScalePoint F (Over.mk (x ≫ V.hom)) s (Over.homMk x rfl))
  have nat {R' R : Scheme.{0}} (f : R' ⟶ R) (x : R ⟶ V.left) (s : Γ(R, ⊤)) :
      a R' (f ≫ x) (f.appTop s) = f ≫ a R x s := by
    let T := Over.mk (x ≫ V.hom)
    let T' := Over.mk (f ≫ T.hom)
    let g : T' ⟶ T := Over.homMk f rfl
    let w : T ⟶ V := Over.homMk x rfl
    exact (ev T' (g ≫ w) (g.left.appTop s)).trans
      (congrArg CommaMorphism.left (conormalScalePoint_restrict F g s w))
  have unit (R : Scheme.{0}) (x : R ⟶ V.left) : a R x 1 = x :=
    congrArg CommaMorphism.left (conormalScalePoint_one F (Over.mk (x ≫ V.hom))
      (Over.homMk x rfl))
  have zero (R : Scheme.{0}) (x : R ⟶ V.left) : a R x 0 = x ≫ V.hom ≫ z.left := by
    let T := Over.mk (x ≫ V.hom)
    let w : T ⟶ V := Over.homMk x rfl
    let g : T ⟶ Over.mk (𝟙 U) := Over.homMk T.hom (Category.comp_id _)
    have hz := conormalScalePoint_restrict F g 0 z
    rw [map_zero, conormalScalePoint_zero, conormalScalePoint_zero] at hz
    exact (ev T w 0).trans ((congrArg CommaMorphism.left
      ((conormalScalePoint_zero F T w).trans hz)).trans (Category.assoc x V.hom z.left))
  have mul (R : Scheme.{0}) (x : R ⟶ V.left) (s t : Γ(R, ⊤)) :
      a R x (s * t) = a R (a R x t) s := by
    let T := Over.mk (x ≫ V.hom)
    let w : T ⟶ V := Over.homMk x rfl
    exact (ev T w (s * t)).trans ((congrArg CommaMorphism.left
      (conormalScalePoint_mul F T s t w)).trans (ev T (conormalScalePoint F T t w) s).symm)
  obtain ⟨A, -, ha⟩ := exists_schemeScalarAction ground V.hom z.left (Over.w z)
    a over nat unit zero mul
  exact ⟨A, fun T s x => ULift.ext (Discrete.ext ((ha T.left x.left s).trans (ev T x s)))⟩

end HodgeAtoms.Stack.CotangentLocal
