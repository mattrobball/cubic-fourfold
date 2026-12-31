module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitsNatural
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u






/-- Scalar multiplication on the geometric quotient is characterized by the
units of the extensions of structure group, with both the acting group and the
cone scaled by the restriction of the same scalar. -/
structure NormalQuotientScalarPushforward {S U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C] [IsAffineHom A.hom]
    {p : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (B : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U) (quotientStackOver A C).X
      (quotientStackOver A C).toBase p)
    (Q : (quotientStackOver A C).X.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice A C).CoGrothendieck)
    (scaleA : ∀ W : Over U, Γ(W.left, ⊤) → (W ⟶ A) → (W ⟶ A))
    (scaleC : ∀ W : Over U, Γ(W.left, ⊤) → (W ⟶ C) → (W ⟶ C)) where
  testScheme : ∀ x, (Q.obj x).base.left = x.base
  unit : ∀ (x : (quotientStackOver A C).X.toSchPseudofunctor.CoGrothendieck)
      (s : Γ(x.base, ⊤)),
    (Q.obj x).fiber.E ⟶ (Q.obj ⟨x.base, (B.m x.base s).obj x.fiber⟩).fiber.E
  overTest : ∀ (x : (quotientStackOver A C).X.toSchPseudofunctor.CoGrothendieck)
      (s : Γ(x.base, ⊤)),
    (Q.obj ⟨x.base, (B.m x.base s).obj x.fiber⟩).base = (Q.obj x).base
  overProjection : ∀ (x : (quotientStackOver A C).X.toSchPseudofunctor.CoGrothendieck)
      (s : Γ(x.base, ⊤)),
    let y := Q.obj ⟨x.base, (B.m x.base s).obj x.fiber⟩
    unit x s ≫ y.fiber.π ≫ eqToHom (overTest x s) = (Q.obj x).fiber.π
  equivariance : ∀ (x : (quotientStackOver A C).X.toSchPseudofunctor.CoGrothendieck)
      (s : Γ(x.base, ⊤)),
    let z := Q.obj x
    let y := Q.obj ⟨x.base, (B.m x.base s).obj x.fiber⟩
    letI := z.fiber.act
    letI := y.fiber.act
    ∀ (W : Over U) (v : W ⟶ A) (e : W ⟶ z.fiber.E),
      let sW := ((e ≫ z.fiber.π).left ≫ eqToHom (testScheme x)).appTop s
      e ≫ unit x s ≫ y.fiber.eps = scaleC W sW (e ≫ z.fiber.eps) ∧
      (CartesianMonoidalCategory.lift v e ≫ γ[A, z.fiber.E]) ≫ unit x s =
        CartesianMonoidalCategory.lift (scaleA W sW v) (e ≫ unit x s) ≫ γ[A, y.fiber.E]
  naturality : ∀ {x y : (quotientStackOver A C).X.toSchPseudofunctor.CoGrothendieck}
      (f : x ⟶ y) (s : Γ(y.base, ⊤)),
    let xₛ : (quotientStackOver A C).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨x.base, (B.m x.base (f.base.appTop s)).obj x.fiber⟩
    let yₛ : (quotientStackOver A C).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨y.base, (B.m y.base s).obj y.fiber⟩
    let fₛ : xₛ ⟶ yₛ := normalActionScaledArrow B f s
    normalQuotientUnitsNatural Q f fₛ (unit x (f.base.appTop s)) (unit y s)

universe v












end HodgeAtoms.Stack

