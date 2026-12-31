module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPointUnit
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_lift

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack.CotangentLocal

universe schemeLevel sheafLevel u

universe v

set_option backward.isDefEq.respectTransparency false in
theorem normalPointPushforward {U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C]
    {δ : A ⟶ C} {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {K : Type*} [Category* K] {tests : D ⥤ Over U}
    {geom : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (P : NormalQuotientPointModel δ d tests geom picard) (z w : K)
    (unit : (geom.obj z).fiber.E ⟶ (geom.obj w).fiber.E)
    (f : (picard.obj z).base ⟶ (picard.obj w).base)
    (hf : (geom.obj z).fiber.π ≫ P.base.hom.app z ≫ tests.map f =
      unit ≫ (geom.obj w).fiber.π ≫ P.base.hom.app w)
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
                CartesianMonoidalCategory.lift v' (e.left ≫ unit) ≫ γ[A, (geom.obj w).fiber.E]) :
    ∃ c : (QuotientObject.pushforward a b comm).obj (picard.obj z).fiber ⟶
        QuotientObject.pullback J B₀ B₁ d f (picard.obj w).fiber,
      ∀ (W : Over (picard.obj z).base)
        (e : (Over.post tests ⋙ Over.map (P.base.inv.app z)).obj W ⟶ Over.mk (geom.obj z).fiber.π),
        let W' := (Over.map f).obj W
        ∃ e' : (Over.post tests ⋙ Over.map (P.base.inv.app w)).obj W' ⟶
            Over.mk (geom.obj w).fiber.π,
          e'.left = e.left ≫ unit ∧
          (P.sections w).hom.app (op W') (ULift.up e') =
            c.toIso.hom.hom.hom.app (op W)
              (((picard.obj z).fiber.torsor.toMap ((abelianSheafToGrpSheaf _).map a)).hom.app
                (op W) ((P.sections z).hom.app (op W) (ULift.up e))) := by
  obtain ⟨t, ht⟩ := normalPointUnit P z w unit f hf
  let X := (picard.obj z).fiber
  let Y := QuotientObject.pullback J B₀ B₁ d f (picard.obj w).fiber
  let S := (Functor.const (Discrete Unit)).obj X
  let T := (Functor.const (Discrete Unit)).obj Y
  have hs (W : Over (picard.obj z).base) (p : X.torsor.sheaf.obj.obj (op W)) :
      ∃ e : (Over.post tests ⋙ Over.map (P.base.inv.app z)).obj W ⟶ Over.mk (geom.obj z).fiber.π,
        (P.sections z).hom.app (op W) (ULift.up e) = p :=
    ⟨((P.sections z).inv.app (op W) p).down,
      ((P.sections z).app (op W)).toEquiv.apply_symm_apply p⟩
  suffices ∃ c : S ⋙ QuotientObject.pushforward a b comm ≅ T,
      ∀ (x : Discrete Unit) W (p : X.torsor.sheaf.obj.obj (op W)),
        (c.hom.app x).toIso.hom.hom.hom.app (op W)
          ((X.torsor.toMap ((abelianSheafToGrpSheaf _).map a)).hom.app (op W) p) =
          t.app (op W) p by
    obtain ⟨c,hc⟩ := this
    refine ⟨c.hom.app ⟨()⟩, fun W e => ?_⟩
    obtain ⟨e',h,h'⟩ := ht W e
    exact ⟨e', h, h'.trans (hc ⟨()⟩ W _).symm⟩
  refine QuotientObject.exists_pushforward_iso_of_sections a b comm S T
    (fun _ W p => t.app (op W) p) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · intro x W V i p
    exact (congrArg (fun k => k p) (t.naturality i.op)).symm
  · intro x W r p
    obtain ⟨e,he⟩ := hs W p
    obtain ⟨v,hv⟩ : ∃ v : tests.obj W.left ⟶ A,
        P.groupPoints.hom.app (op W.left) (ULift.up v) = r :=
      ⟨(P.groupPoints.inv.app (op W.left) r).down,
        (P.groupPoints.app (op W.left)).toEquiv.apply_symm_apply r⟩
    subst p r
    obtain ⟨v',hv',hu⟩ := hA W v e
    obtain ⟨ve,hve,hact⟩ := P.equivariant z W v e
    obtain ⟨e',he',ht'⟩ := ht W e
    obtain ⟨ve',hve',htv⟩ := ht W ve
    obtain ⟨u,hu',huact⟩ := P.equivariant w ((Over.map f).obj W) v' e'
    have heq : ve' = u := by
      apply Over.OverMorphism.ext
      erw [hve', hve, hu, hu', he']
    subst ve'
    refine (congrArg (fun y => t.app (op W) y) hact.symm).trans
      (htv.symm.trans (huact.trans ?_))
    exact congrArg₂ (fun (r : B₀.obj.obj (op W.left)) (p : Y.torsor.sheaf.obj.obj (op W)) =>
      @SMul.smul _ _ (Y.torsor.mulAction (op W)).toSMul
        (abelianSheafToGrpSheafObjEquiv (B₀.over (picard.obj z).base) (op W)
          (Multiplicative.ofAdd r)) p) hv' ht'
  · intro x W p
    obtain ⟨e,he⟩ := hs W p
    subst p
    obtain ⟨e',he',ht'⟩ := ht W e
    erw [← ht', P.overCone z W e]
    refine (P.overCone w ((Over.map f).obj W) e').trans ?_
    erw [he']
    exact hB W e

end HodgeAtoms.Stack.CotangentLocal
