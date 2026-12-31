module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTotal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientCarrierMap
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.CategoryTheory.Comma.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTransitionModel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.marked

import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public section


open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
theorem conormalAtlas_push {U V : Scheme.{0}}
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H') (h : V ⟶ U)
    (a : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.left)
    (c : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X.left)
    (g : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor) (hH : Scheme.Modules.isFiniteLocallyFree V H'.obj) :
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
    ∀ (atlas : (schemeStack C'.left).toSchPseudofunctor ⟶
        (conormalTranslationQuotient d').X.toSchPseudofunctor),
    let J := Σ T : Over V, T ⟶ C'
    let W (j : J) := j.1
    let z (j : J) : D := ⟨j.1.left, (atlas.app ⟨op j.1.left⟩).toFunctor.obj ⟨⟨j.2.left⟩⟩⟩
    ∀ (s : ∀ j, W j ⟶ (P.obj (z j)).fiber.E),
    (∀ j, ((s j).left ≫ (P.obj (z j)).fiber.π.left) ≫ eqToHom (z j).fiber.2 = 𝟙 _ ∧
      (s j).left ≫ (P.obj (z j)).fiber.eps.left = j.2.left) →
    (∀ x, (Q.obj x).base.hom = eqToHom (base x) ≫ (P.obj x).base.hom ≫ h) →
    ∀ (t : ∀ j, (W j).left ⟶ (Q.obj (z j)).fiber.E.left),
    (∀ j, t j ≫ (Q.obj (z j)).fiber.π.left =
      (s j).left ≫ (P.obj (z j)).fiber.π.left ≫ eqToHom (base (z j)).symm) →
    (∀ j, t j ≫ (Q.obj (z j)).fiber.eps.left =
      (s j).left ≫ (P.obj (z j)).fiber.eps.left ≫ c) →
    let src {x : D} (j : J) (f : z j ⟶ x) := s j ≫ normalQuotientCarrierMap (P.map f)
    let dst {x : D} (j : J) (f : z j ⟶ x) := t j ≫ (normalQuotientCarrierMap (Q.map f)).left
    (∀ x j k (f : z j ⟶ x) (g : z k ⟶ x) (T : Over V) (i : T ⟶ W j) (l : T ⟶ W k),
      i ≫ src j f = l ≫ src k g → i.left ≫ dst j f = l.left ≫ dst k g) →
    (∀ x j k (f : z j ⟶ x) (g : z k ⟶ x) (T : Over V) (i : T ⟶ W j) (l : T ⟶ W k)
      (v : T ⟶ A'),
      letI := (P.obj x).fiber.act
      letI := (Q.obj x).fiber.act
      CartesianMonoidalCategory.lift v (i ≫ src j f) ≫ γ[A', (P.obj x).fiber.E] =
        l ≫ src k g →
      let B := Over.mk (T.hom ≫ h)
      ∃ (v₀ : B ⟶ A) (e₀ : B ⟶ (Q.obj x).fiber.E),
        v₀.left = v.left ≫ a ∧ e₀.left = i.left ≫ dst j f ∧
        l.left ≫ dst k g =
          (CartesianMonoidalCategory.lift v₀ e₀ ≫ γ[A, (Q.obj x).fiber.E]).left) →
    Nonempty (conormalQuotientTransitionModel d d' h a c g) := by
  intro A' C' A D P Q base atlas J W z s hs chart t ht hc src dst agree translate
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  let := conormalTranslationGrpObjAdapter H'
  let := conormalTranslationAction d'
  refine normalQuotientPushforward_of_marked h a c P Q base chart ?_ z W s t ht hc ?_ agree translate
  · intro x y f
    have hP : eqToHom x.fiber.2.symm ≫ (P.map f).base.left ≫ eqToHom y.fiber.2 = f.base :=
      HodgeAtoms.sliceExtensionTotalComparison_map_base_left _ f
    let F := Pseudofunctor.CoGrothendieck.map g
    have hQ : eqToHom (F.obj x).fiber.2.symm ≫ (Q.map f).base.left ≫
        eqToHom (F.obj y).fiber.2 = f.base :=
      HodgeAtoms.sliceExtensionTotalComparison_map_base_left _ (F.map f)
    apply (cancel_epi (eqToHom x.fiber.2.symm)).mp
    apply (cancel_mono (eqToHom (F.obj y).fiber.2)).mp
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    exact hQ.trans hP.symm
  · intro x
    let y := (P.obj x).fiber
    obtain ⟨f, hf⟩ := conormalAtlas_marked_cover d' hH atlas
      (fun T u => s ⟨T,u⟩) (fun T u => hs ⟨T,u⟩) x
    exact ⟨⟨y.E,y.eps⟩, f, 𝟙 _, (Category.id_comp _).trans hf⟩

end HodgeAtoms.Stack
