module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientScalarModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarExtensionData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.marked
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_scaling

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarExtensionUnits

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitsNatural.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalScalarObject
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalScalarFactor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalScalarZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_scaling.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarFactor

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarExtensionUnits.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped MonObj CartesianMonoidalCategory
variable {U B : Scheme.{0}} (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (d : M ⟶ G) (hG : Scheme.Modules.isFiniteLocallyFree U G.obj)


set_option backward.isDefEq.respectTransparency false in
def conormalCarrierFunctor :
    (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ⥤ Over U := by
  letI := conormalTranslationGrpObjAdapter G
  letI := conormalTranslationAction d
  let Q := conormalQuotientTotal d
  exact {
    obj := fun x => (Q.obj x).fiber.E
    map := fun f => normalQuotientCarrierMap (Q.map f)
    map_id := by
      intro x
      rw [Q.map_id]
      exact congrArg (fun f => f.u) ((QuotientStack.pullbackIdIso (G := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X) (P := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X) (Q.obj x).base).app (Q.obj x).fiber).inv_hom_id
    map_comp := by
      intro x y z f g
      rw [Q.map_comp, normalQuotientCarrierMap_comp] }

set_option backward.isDefEq.respectTransparency false in
def scalarZeroCompatible
    (z : (schemeStack U).toSchPseudofunctor ⟶ (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (v : ∀ x, (conormalCarrierFunctor d).obj x ⟶ (conormalCarrierFunctor d).obj
      ((Pseudofunctor.CoGrothendieck.map ((conormalTranslationQuotient d).toBase ≫ z)).obj x)) :
    Prop := conormalZeroCompatible d z v

set_option backward.isDefEq.respectTransparency false in
include hG in
theorem exists_conormalScalarExtensions :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    let Q := conormalQuotientTotal d
    let P := conormalCarrierFunctor d
    let Z := (conormalTranslationQuotient d).X
    let scale (F : QuasicoherentSheaf U) (T : Over U) (s : Γ(T.left, ⊤))
        (x : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op F)).X) :=
      CartesianMonoidalCategory.lift ((AffineSpace.homAsOverEquiv T).symm (fun _ => s)) x ≫
        relativeSpecSymmetricAlgebraSMul F
    ∃ (E : ScalarExtensionData Z (conormalTranslationQuotient d).toBase P)
      (test : ∀ x, (Q.obj x).base.left = x.base),
    scalarZeroCompatible d E.zeroSec (fun x => E.unit x 0 ≫ P.map (E.o x)) ∧
    ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤))
      (z : Z.toSchPseudofunctor.obj ⟨op x.base⟩) (f : E.m x s ⟶ z),
      let y := Q.obj ⟨x.base, z⟩
      ∀ u : (Q.obj x).fiber.E ⟶ y.fiber.E,
      HEq u (E.unit x s ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map f)) →
      ∃ hb : y.base = (Q.obj x).base,
        u ≫ y.fiber.π ≫ eqToHom hb = (Q.obj x).fiber.π ∧
        letI := (Q.obj x).fiber.act
        letI := y.fiber.act
        ∀ (W : Over U) (v : W ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X)
          (e : W ⟶ (Q.obj x).fiber.E),
          let t := ((e ≫ (Q.obj x).fiber.π).left ≫ eqToHom (test x)).appTop s
          e ≫ u ≫ y.fiber.eps = scale M W t (e ≫ (Q.obj x).fiber.eps) ∧
          (CartesianMonoidalCategory.lift v e ≫ γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X, (Q.obj x).fiber.E]) ≫ u =
            CartesianMonoidalCategory.lift (scale G W t v) (e ≫ u) ≫ γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X, y.fiber.E] := by
  intro Q P Z scale
  letI := conormalTranslationGrpObjAdapter G
  letI := conormalTranslationAction d
  obtain ⟨E, hu, hL⟩ := scalarExtensionData_of_factor (P := P)
    (π := (conormalTranslationQuotient d).toBase)
    (conormalScalarMap d) (@conormalScalarMap_arrow _ _ _ d)
    (@conormalScalarMap_comp _ _ _ d)
    (conormalScalarObject d hG) (conormalScalarFactor d hG) (scalarZeroCompatible d) (conormalScalarZero d hG)
  refine ⟨E, fun x => x.fiber.2, hL, ?_⟩
  intro x s y f Y u he
  have h : u = E.unit x s ≫ normalQuotientCarrierMap
      (Q.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map f)) :=
    eq_of_heq he
  rw [h]
  have w := conormalScalarMap_post d (hu x s)
    ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map f)
  rw [Category.id_comp, conormalScalarMap_iff] at w
  obtain ⟨⟨a, ha, hp⟩, wh⟩ := w
  obtain ⟨hb, hb'⟩ := conormalScalarMap_over a x.fiber.2 y.2 ha
  refine ⟨hb, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom hb) hp).trans
      ((Category.assoc _ _ _).trans ((congrArg ((Q.obj x).fiber.π ≫ ·) hb').trans (Category.comp_id _))))
  · intro W b e t
    have g := wh W b e
    dsimp only at g
    rw [conormalScalePoint_apply, conormalScalePoint_apply] at g
    exact g

set_option backward.isDefEq.respectTransparency false in
/-- The torsor maps respect one and multiplication and have a common zero mark. -/
def quotientScalarUnitLaws
    {A : PointedContractingA1Action (schemeStack U) (conormalTranslationQuotient d).X
      (conormalTranslationQuotient d).toBase (schemeStackMap ground)}
    (scale : conormalQuotientScalarModel d A) : Prop :=
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
    quotientScalarCarrierLaws (P := conormalCarrierFunctor d) ground A scale.unit ∧
      scalarZeroCompatible d A.zeroSection (fun x => scale.unit x 0 ≫
        (conormalCarrierFunctor d).map ((Pseudofunctor.CoGrothendieck.ι (conormalTranslationQuotient d).X.toSchPseudofunctor x.base).map
          ((A.zeroIso x.base).hom.app x.fiber)))

set_option backward.isDefEq.respectTransparency false in
include hG in
/-- Extension of the translation torsor by a scalar, with its identity and composition laws. -/
theorem exists_quotientScalarUnits :
    ∃ (A : PointedContractingA1Action (schemeStack U) (conormalTranslationQuotient d).X
        (conormalTranslationQuotient d).toBase (schemeStackMap ground))
      (scale : conormalQuotientScalarModel d A),
      quotientScalarUnitLaws ground d scale := by
  letI := conormalTranslationGrpObjAdapter G
  letI := conormalTranslationAction d
  letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
  obtain ⟨E, test, hL, he⟩ := exists_conormalScalarExtensions d hG
  obtain ⟨A, v, hv, hn, laws, hzero⟩ := scalarExtensionUnitsPointed E ground
  have aux := fun x s => he x s _ (hv x s).choose (v x s) (heq_of_eq (hv x s).choose_spec)
  let scale : conormalQuotientScalarModel d A := {
    testScheme := test
    unit := v
    overTest := fun x s => (aux x s).choose
    overProjection := by
      intro x s
      exact (aux x s).choose_spec.1
    equivariance := by
      intro x s
      exact (aux x s).choose_spec.2
    naturality := fun k s => normalQuotientUnitsNatural_intro _ _ _ _ _ (hn k s) }
  exact ⟨A, scale, laws, hzero (scalarZeroCompatible d) hL⟩

/-- The scalar action on the quotient of the two symmetric-algebra cones. -/
def quotientScalarAction (hG : Scheme.Modules.isFiniteLocallyFree U G.obj) :
    PointedContractingA1Action (schemeStack U) (conormalTranslationQuotient d).X
      (conormalTranslationQuotient d).toBase (schemeStackMap ground) :=
  (exists_quotientScalarUnits ground d hG).choose

/-- The maps from a torsor to its extensions under the chosen scalar action. -/
def quotientScalarModel (hG : Scheme.Modules.isFiniteLocallyFree U G.obj) :
    conormalQuotientScalarModel d (quotientScalarAction ground d hG) :=
  (exists_quotientScalarUnits ground d hG).choose_spec.choose

set_option backward.isDefEq.respectTransparency false in
theorem quotientScalarModel_laws (hG : Scheme.Modules.isFiniteLocallyFree U G.obj) :
    quotientScalarUnitLaws ground d (quotientScalarModel ground d hG) :=
  (exists_quotientScalarUnits ground d hG).choose_spec.choose_spec

end HodgeAtoms.Stack.CotangentLocal
