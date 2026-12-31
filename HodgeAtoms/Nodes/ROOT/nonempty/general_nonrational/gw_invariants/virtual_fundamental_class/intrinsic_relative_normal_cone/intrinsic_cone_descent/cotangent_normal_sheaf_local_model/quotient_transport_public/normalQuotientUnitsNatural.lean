module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientCarrierMap

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u





/-- Naturality on the two arrows of the total category, expressed on their
underlying torsor schemes. -/
def normalQuotientUnitsNatural {U : Scheme.{schemeLevel}} {A C : Over U} [GrpObj A] [ModObj A C]
    {D : Type*} [Category* D] (Q : D ⥤ (quotientSlice A C).CoGrothendieck)
    {x y xₛ yₛ : D} (f : x ⟶ y) (fₛ : xₛ ⟶ yₛ)
    (u : (Q.obj x).fiber.E ⟶ (Q.obj xₛ).fiber.E)
    (v : (Q.obj y).fiber.E ⟶ (Q.obj yₛ).fiber.E) : Prop :=
  CategoryTheory.CommSq (normalQuotientCarrierMap (Q.map f)) u v
    (normalQuotientCarrierMap (Q.map fₛ))


universe v












end HodgeAtoms.Stack

