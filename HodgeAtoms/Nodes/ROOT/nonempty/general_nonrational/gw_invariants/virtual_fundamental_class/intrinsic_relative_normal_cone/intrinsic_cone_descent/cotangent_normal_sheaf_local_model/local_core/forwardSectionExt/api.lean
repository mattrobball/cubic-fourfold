module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTotalSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitOnSections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitOnSections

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
theorem normalPointSection_ext {U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C]
    {δ : A ⟶ C} {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {K : Type*} [Category* K] {tests : D ⥤ Over U}
    {geom : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    [∀ V : D, HasWeakSheafify (J.over V) (Type (max schemeLevel sheafLevel))]
    [∀ V : D, (J.over V).WEqualsLocallyBijective (Type (max schemeLevel sheafLevel))]
    (P : NormalQuotientPointModel δ d tests geom picard) (z w : K)
    (unit : (geom.obj z).fiber.E ⟶ (geom.obj w).fiber.E)
    {pushed : (abelianQuotientStack J B₀ B₁ d).obj ⟨op (picard.obj z).base⟩}
    (cell cell' : (⟨(picard.obj z).base, pushed⟩ :
      (abelianQuotientStack J B₀ B₁ d).CoGrothendieck) ⟶ picard.obj w)
    (extend : ∀ W : Over (picard.obj z).base,
      (picard.obj z).fiber.torsor.sheaf.obj.obj (op W) → pushed.torsor.sheaf.obj.obj (op W))
    (hb : cell.base = cell'.base)
    (h : normalQuotientUnitOnSections P z w unit cell extend)
    (h' : normalQuotientUnitOnSections P z w unit cell' extend) :
    cell = cell' := by
  obtain ⟨b, f⟩ := cell
  obtain ⟨b', g⟩ := cell'
  change b = b' at hb
  subst b'
  refine quotientTotalSection_ext _ _ rfl (picard.obj z).fiber extend ?_
  intro W p
  let e := ((P.sections z).inv.app (op W) p).down
  have hp : (P.sections z).hom.app (op W) (ULift.up e) = p :=
    ((P.sections z).app (op W)).toEquiv.apply_symm_apply p
  obtain ⟨u,hu,hf⟩ := h W e
  obtain ⟨v,hv,hg⟩ := h' W e
  have he : u = v := Over.OverMorphism.ext (hu.trans hv.symm)
  subst v
  rw [hp] at hf hg
  exact heq_of_eq (hf.symm.trans hg)

set_option backward.isDefEq.respectTransparency false in
theorem normalQuotientUnitOnSections_post {U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C]
    {δ : A ⟶ C} {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {K : Type*} [Category* K] {tests : D ⥤ Over U}
    {geom : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (P : NormalQuotientPointModel δ d tests geom picard) (z w : K)
    (unit : (geom.obj z).fiber.E ⟶ (geom.obj w).fiber.E)
    {pushed : (abelianQuotientStack J B₀ B₁ d).obj ⟨op (picard.obj z).base⟩}
    (cell : (⟨(picard.obj z).base, pushed⟩ :
      (abelianQuotientStack J B₀ B₁ d).CoGrothendieck) ⟶ picard.obj w)
    (extend : ∀ W : Over (picard.obj z).base,
      (picard.obj z).fiber.torsor.sheaf.obj.obj (op W) → pushed.torsor.sheaf.obj.obj (op W))
    (h : normalQuotientUnitOnSections P z w unit cell extend)
    {w' : K} (f : w ⟶ w') :
    normalQuotientUnitOnSections P z w' (unit ≫ normalQuotientCarrierMap (geom.map f))
      (cell ≫ picard.map f) extend := by
  intro W e
  obtain ⟨u, hu, h₁⟩ := h W e
  obtain ⟨v, hv, h₂⟩ := P.naturality f _ u
  let W₁ := (Over.map (cell ≫ picard.map f).base).obj W
  let W₂ := (Over.map (picard.map f).base).obj ((Over.map cell.base).obj W)
  have he : W₁ = W₂ := Functor.congr_obj (Over.mapComp_eq cell.base (picard.map f).base) W
  let p := extend W ((P.sections z).hom.app (op W) (ULift.up e))
  let q := (cell ≫ picard.map f).fiber.toIso.hom.hom.hom.app (op W) p
  have hq : HEq q ((P.sections w').hom.app (op W₂) (ULift.up v)) := by
    refine (quotientTotalSection_comp cell (picard.map f) W p).trans (heq_of_eq ?_)
    exact (congrArg (fun t => (picard.map f).fiber.toIso.hom.hom.hom.app
      (op ((Over.map cell.base).obj W)) t) h₁.symm).trans h₂.symm
  have aux : ∀ (X : Over (picard.obj w').base) (l : W₁ = X)
      (b : (Over.post tests ⋙ Over.map (P.base.inv.app w')).obj X ⟶ Over.mk (geom.obj w').fiber.π),
      HEq q ((P.sections w').hom.app (op X) (ULift.up b)) →
      ∃ b' : (Over.post tests ⋙ Over.map (P.base.inv.app w')).obj W₁ ⟶ Over.mk (geom.obj w').fiber.π,
        HEq b'.left b.left ∧ (P.sections w').hom.app (op W₁) (ULift.up b') = q := by
    rintro _ rfl b hb
    exact ⟨b, HEq.rfl, (eq_of_heq hb).symm⟩
  obtain ⟨b, hb, hb'⟩ := aux W₂ he v hq
  refine ⟨b, (eq_of_heq hb).trans (hv.trans ?_), hb'⟩
  erw [hu, Category.assoc]

end HodgeAtoms.Stack.CotangentLocal
