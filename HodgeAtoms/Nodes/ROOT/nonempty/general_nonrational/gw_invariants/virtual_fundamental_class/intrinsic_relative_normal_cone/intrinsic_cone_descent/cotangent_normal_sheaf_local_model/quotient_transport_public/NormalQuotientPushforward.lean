module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientCarrierMap
public import Mathlib.CategoryTheory.Groupoid.Discrete

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u


/-- The extension-of-structure-group maps for the geometric quotient morphism.
An equivariant map between the two torsors over the same test is the unit of
the extension of structure group, and determines the extension uniquely.
Naturality includes arrows over a change of test. -/
structure NormalQuotientPushforward {U' U : Scheme.{0}}
    {A' C' : Over U'} {A C : Over U} [GrpObj A'] [ModObj A' C']
    [GrpObj A] [ModObj A C]
    {D : Type*} [Category* D]
    (h : U' ⟶ U) (a : A'.left ⟶ A.left) (c : C'.left ⟶ C.left)
    (source : D ⥤ (quotientSlice A' C').CoGrothendieck)
    (target : D ⥤ (quotientSlice A C).CoGrothendieck) where
  unit : ∀ x, (source.obj x).fiber.E.left ⟶ (target.obj x).fiber.E.left
  overTest : ∀ x, (target.obj x).base.left = (source.obj x).base.left
  overChart : ∀ x, (target.obj x).base.hom = eqToHom (overTest x) ≫ (source.obj x).base.hom ≫ h
  overProjection : ∀ x, unit x ≫ (target.obj x).fiber.π.left =
    (source.obj x).fiber.π.left ≫ eqToHom (overTest x).symm
  overCone : ∀ x, unit x ≫ (target.obj x).fiber.eps.left = (source.obj x).fiber.eps.left ≫ c
  equivariant : ∀ x (T : Over U') (v : T ⟶ A') (e : T ⟶ (source.obj x).fiber.E),
    letI := (source.obj x).fiber.act
    letI := (target.obj x).fiber.act
    let W := Over.mk (T.hom ≫ h)
    ∃ (v₀ : W ⟶ A) (e₀ : W ⟶ (target.obj x).fiber.E),
      v₀.left = v.left ≫ a ∧ e₀.left = e.left ≫ unit x ∧
      (CartesianMonoidalCategory.lift v e ≫ γ[A', (source.obj x).fiber.E]).left ≫ unit x =
        (CartesianMonoidalCategory.lift v₀ e₀ ≫ γ[A, (target.obj x).fiber.E]).left
  naturality : ∀ {x y} (f : x ⟶ y),
    (normalQuotientCarrierMap (source.map f)).left ≫ unit y =
      unit x ≫ (normalQuotientCarrierMap (target.map f)).left





universe v












end HodgeAtoms.Stack

