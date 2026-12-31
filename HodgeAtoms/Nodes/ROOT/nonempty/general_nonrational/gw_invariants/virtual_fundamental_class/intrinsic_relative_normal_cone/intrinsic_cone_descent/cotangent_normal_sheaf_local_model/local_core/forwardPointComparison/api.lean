module
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPointBase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitOnSections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitOnSections

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPointPushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_lift

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack.CotangentLocal

universe schemeLevel sheafLevel u

universe v

set_option backward.isDefEq.respectTransparency false in
theorem normalPointScalarComparison {U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C]
    {δ : A ⟶ C} {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {K : Type*} [Category* K] {tests : D ⥤ Over U}
    {geom : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (P : NormalQuotientPointModel δ d tests geom picard) (z w : K)
    (unit : (geom.obj z).fiber.E ⟶ (geom.obj w).fiber.E)
    [tests.Full] [tests.Faithful]
    (e : (geom.obj w).base = (geom.obj z).base)
    (hu : unit ≫ (geom.obj w).fiber.π ≫ eqToHom e = (geom.obj z).fiber.π)
    [HasWeakSheafify (J.over (picard.obj z).base) (Type (max schemeLevel sheafLevel))]
    [(J.over (picard.obj z).base).WEqualsLocallyBijective (Type (max schemeLevel sheafLevel))]
    (a : B₀.over (picard.obj z).base ⟶ B₀.over (picard.obj z).base)
    (b : B₁.over (picard.obj z).base ⟶ B₁.over (picard.obj z).base)
    (comm : (J.overPullback AddCommGrpCat (picard.obj z).base).map d ≫ b =
      a ≫ (J.overPullback AddCommGrpCat (picard.obj z).base).map d)
    (hB : ∀ (W : Over (picard.obj z).base)
      (e : (Over.post tests ⋙ Over.map (P.base.inv.app z)).obj W ⟶ Over.mk (geom.obj z).fiber.π),
      P.conePoints.hom.app (op W.left) (ULift.up ((e.left ≫ unit) ≫ (geom.obj w).fiber.eps)) =
        b.hom.app (op W) (P.conePoints.hom.app (op W.left)
          (ULift.up (e.left ≫ (geom.obj z).fiber.eps))))
    (hA : letI := (geom.obj z).fiber.act
          letI := (geom.obj w).fiber.act
          ∀ (W : Over (picard.obj z).base) (v : tests.obj W.left ⟶ A)
            (e : (Over.post tests ⋙ Over.map (P.base.inv.app z)).obj W ⟶ Over.mk (geom.obj z).fiber.π),
            ∃ v' : tests.obj W.left ⟶ A,
              P.groupPoints.hom.app (op W.left) (ULift.up v') =
                a.hom.app (op W) (P.groupPoints.hom.app (op W.left) (ULift.up v)) ∧
              (CartesianMonoidalCategory.lift v e.left ≫ γ[A, (geom.obj z).fiber.E]) ≫ unit =
                CartesianMonoidalCategory.lift v' (e.left ≫ unit) ≫ γ[A, (geom.obj w).fiber.E]) 
    (y : sliceQuotientObjects J B₀ B₁ d (picard.obj z).base)
    (χ : y ≅ (QuotientObject.pushforward a b comm).obj (picard.obj z).fiber) :
    ∃ c : picard.obj w ≅
        (⟨(picard.obj z).base, y⟩ : (abelianQuotientStack J B₀ B₁ d).CoGrothendieck),
      tests.map c.hom.base ≫ P.base.inv.app z = P.base.inv.app w ≫ eqToHom e ∧
      normalQuotientUnitOnSections P z w unit c.inv (fun W p =>
        χ.inv.toIso.hom.hom.hom.app (op W)
          (((picard.obj z).fiber.torsor.toMap ((abelianSheafToGrpSheaf _).map a)).hom.app (op W) p)) := by
  obtain ⟨j, hj, hf⟩ := normalPointBaseIso P z w unit e hu
  obtain ⟨c, hc⟩ := normalPointPushforward P z w unit j.inv hf a b comm hB hA
  let Y : (abelianQuotientStack J B₀ B₁ d).CoGrothendieck := ⟨(picard.obj z).base, y⟩
  let i : Y ⟶ picard.obj w := ⟨j.inv, χ.hom ≫ c⟩
  have : IsIso i :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber i
      (by change IsIso j.inv; infer_instance)
      (by change IsIso (χ.hom ≫ c); exact IsGroupoid.all_isIso _)
  refine ⟨(asIso i).symm, ?_, ?_⟩
  · have h : (inv i).base = j.hom := by
      refine (cancel_mono j.inv).1 ?_
      exact (congrArg Pseudofunctor.CoGrothendieck.Hom.base (IsIso.inv_hom_id i)).trans
        j.hom_inv_id.symm
    change tests.map (inv i).base ≫ _ = _
    rw [h]
    exact hj
  · intro W u
    obtain ⟨v, hv, hv'⟩ := hc W u
    refine ⟨v, hv, hv'.trans ?_⟩
    let p := ((picard.obj z).fiber.torsor.toMap
      ((abelianSheafToGrpSheaf _).map a)).hom.app (op W) ((P.sections z).hom.app (op W) (ULift.up u))
    have h := congrArg (fun k => k.toIso.hom.hom.hom.app (op W) p) χ.inv_hom_id
    exact congrArg (fun v => c.toIso.hom.hom.hom.app (op W) v) h.symm

end HodgeAtoms.Stack.CotangentLocal
