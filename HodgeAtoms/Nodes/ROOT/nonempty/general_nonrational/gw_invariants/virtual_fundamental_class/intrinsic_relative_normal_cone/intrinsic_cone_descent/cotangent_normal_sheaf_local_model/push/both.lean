module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientCarrierMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.reduce
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.conormal_atlas_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
public section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj CartesianMonoidalCategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
structure ConormalAtlasMarks {U V : Scheme.{0}}
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H') (h : V ⟶ U)
    (a : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.left)
    (c : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X.left)
    (g : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (hH' : Scheme.Modules.isFiniteLocallyFree V H'.obj) : Prop where
  sections :
    let A' := ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X
    let C' := ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X
    let A := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X
    letI := conormalTranslationGrpObjAdapter H'
    letI := conormalTranslationAction d'
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d
    let D := (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck
    let P := conormalQuotientTotal d'
    let Q := Pseudofunctor.CoGrothendieck.map g ⋙ conormalQuotientTotal d
    let base (x : D) : (Q.obj x).base.left = (P.obj x).base.left :=
      ((Pseudofunctor.CoGrothendieck.map g).obj x).fiber.2.trans x.fiber.2.symm
    let B := conormalTranslationQuotient_chartAtlas d' hH'
    let atlas := B.choose
    let J := Σ T : Over V, T ⟶ C'
    let W (j : J) := j.1
    let z (j : J) : D := ⟨j.1.left, (atlas.app ⟨op j.1.left⟩).toFunctor.obj ⟨⟨j.2.left⟩⟩⟩
    let s (j : J) := B.choose_spec.choose j.1 j.2
    ∃ (t : ∀ j, (W j).left ⟶ (Q.obj (z j)).fiber.E.left),
    (∀ j, t j ≫ (Q.obj (z j)).fiber.π.left =
      (s j).left ≫ (P.obj (z j)).fiber.π.left ≫ eqToHom (base (z j)).symm) ∧
    (∀ j, t j ≫ (Q.obj (z j)).fiber.eps.left =
      (s j).left ≫ (P.obj (z j)).fiber.eps.left ≫ c) ∧
    let src {x : D} (j : J) (f : z j ⟶ x) := s j ≫ normalQuotientCarrierMap (P.map f)
    let dst {x : D} (j : J) (f : z j ⟶ x) := t j ≫ (normalQuotientCarrierMap (Q.map f)).left
    (∀ j k (f : z j ⟶ z k) (l : W j ⟶ W k),
      src j f = l ≫ s k → dst j f = l.left ≫ t k) ∧
    (∀ j k (f : z j ⟶ z k) (l : W j ⟶ W k) (v : W j ⟶ A'),
      letI := (P.obj (z k)).fiber.act
      letI := (Q.obj (z k)).fiber.act
      src j f = CartesianMonoidalCategory.lift v (l ≫ s k) ≫ γ[A', (P.obj (z k)).fiber.E] →
      let B := Over.mk ((W j).hom ≫ h)
      ∃ (v₀ : B ⟶ A) (e₀ : B ⟶ (Q.obj (z k)).fiber.E),
        v₀.left = v.left ≫ a ∧ e₀.left = l.left ≫ t k ∧
        dst j f = (CartesianMonoidalCategory.lift v₀ e₀ ≫ γ[A, (Q.obj (z k)).fiber.E]).left)

set_option backward.isDefEq.respectTransparency false in
theorem conormalAtlas_push_square {U V : Scheme.{0}}
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H') (h : V ⟶ U)
    (a : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.left)
    (c : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X.left)
    (g : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor) (hH : Scheme.Modules.isFiniteLocallyFree U H.obj)
    (hH' : Scheme.Modules.isFiniteLocallyFree V H'.obj)
    (over : g ≫ (conormalTranslationQuotient d).toBase ≅
      (conormalTranslationQuotient d').toBase ≫ schemeStackMap h) :
    ConormalAtlasMarks d d' h a c g hH' →
    Nonempty ((conormalTranslationQuotient_chartAtlas d' hH').choose ≫ g ≅
      schemeStackMap c ≫ (conormalTranslationQuotient_chartAtlas d hH).choose) ∧
    Nonempty (conormalQuotientTransitionModel d d' h a c g) := by
  intro marks
  let B := conormalTranslationQuotient_chartAtlas d' hH'
  obtain ⟨t,ht,hc,agree,translate⟩ := marks.sections
  have push := conormalAtlas_push_arrows d d' h a c g hH' B.choose
    (fun j => B.choose_spec.choose j.1 j.2)
    (fun j => B.choose_spec.choose_spec.2.2.2.2 j.1 j.2)
    (conormalQuotient_overChart d d' h g over) t ht hc agree translate
  exact ⟨conormalAtlas_square_of_push d d' h a c g hH hH' push.some, push⟩

end HodgeAtoms.Stack
