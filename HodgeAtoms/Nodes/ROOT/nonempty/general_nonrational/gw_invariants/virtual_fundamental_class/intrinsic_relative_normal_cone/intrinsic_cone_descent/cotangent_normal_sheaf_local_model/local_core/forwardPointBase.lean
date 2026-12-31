module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack.CotangentLocal

universe schemeLevel sheafLevel u

universe v

set_option backward.isDefEq.respectTransparency false in
theorem normalPointBaseIso {U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C]
    {δ : A ⟶ C} {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {K : Type*} [Category* K] {tests : D ⥤ Over U}
    {geom : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    [tests.Full] [tests.Faithful] (P : NormalQuotientPointModel δ d tests geom picard) (z w : K)
    (unit : (geom.obj z).fiber.E ⟶ (geom.obj w).fiber.E)
    (e : (geom.obj w).base = (geom.obj z).base)
    (hu : unit ≫ (geom.obj w).fiber.π ≫ eqToHom e = (geom.obj z).fiber.π) :
    ∃ j : (picard.obj w).base ≅ (picard.obj z).base,
      tests.map j.hom ≫ P.base.inv.app z = P.base.inv.app w ≫ eqToHom e ∧
      (geom.obj z).fiber.π ≫ P.base.hom.app z ≫ tests.map j.inv =
        unit ≫ (geom.obj w).fiber.π ≫ P.base.hom.app w := by
  let b : tests.obj (picard.obj w).base ≅ tests.obj (picard.obj z).base :=
    (P.base.app w).symm ≪≫ eqToIso e ≪≫ P.base.app z
  refine ⟨tests.preimageIso b, ?_, ?_⟩
  · erw [Functor.preimageIso_hom, Functor.map_preimage]
    simp [b]
    exact Category.comp_id _
  · erw [Functor.preimageIso_inv, Functor.map_preimage]
    rw [← hu]
    simp [b]

end HodgeAtoms.Stack.CotangentLocal
