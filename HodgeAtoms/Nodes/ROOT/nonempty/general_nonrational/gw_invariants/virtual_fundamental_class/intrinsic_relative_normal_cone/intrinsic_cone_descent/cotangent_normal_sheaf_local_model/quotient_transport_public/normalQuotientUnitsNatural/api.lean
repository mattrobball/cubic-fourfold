module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitsNatural
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitsNatural

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u





/-- Naturality on the two arrows of the total category, expressed on their
underlying torsor schemes. -/
theorem normalQuotientUnitsNatural_intro {U : Scheme.{schemeLevel}} {A C : Over U} [GrpObj A] [ModObj A C]
    {D : Type*} [Category* D] (Q : D ⥤ (quotientSlice A C).CoGrothendieck)
    {x y xₛ yₛ : D} (f : x ⟶ y) (fₛ : xₛ ⟶ yₛ)
    (u : (Q.obj x).fiber.E ⟶ (Q.obj xₛ).fiber.E)
    (v : (Q.obj y).fiber.E ⟶ (Q.obj yₛ).fiber.E)
    (h : normalQuotientCarrierMap (Q.map f) ≫ v = u ≫ normalQuotientCarrierMap (Q.map fₛ)) :
    normalQuotientUnitsNatural Q f fₛ u v := ⟨h⟩

/-- The unit naturality equation on the underlying torsor schemes. -/
theorem normalQuotientUnitsNatural_eq {U : Scheme.{schemeLevel}} {A C : Over U} [GrpObj A] [ModObj A C]
    {D : Type*} [Category* D] (Q : D ⥤ (quotientSlice A C).CoGrothendieck)
    {x y xₛ yₛ : D} (f : x ⟶ y) (fₛ : xₛ ⟶ yₛ)
    (u : (Q.obj x).fiber.E ⟶ (Q.obj xₛ).fiber.E)
    (v : (Q.obj y).fiber.E ⟶ (Q.obj yₛ).fiber.E)
    (h : normalQuotientUnitsNatural Q f fₛ u v) :
    normalQuotientCarrierMap (Q.map f) ≫ v = u ≫ normalQuotientCarrierMap (Q.map fₛ) := h.w

end HodgeAtoms.Stack
