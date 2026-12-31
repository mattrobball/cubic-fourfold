module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTotal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientCarrierMap
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.CategoryTheory.Comma.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.specialize
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTransitionModel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.arrows

import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public section


open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

theorem quotientSlice_carrier_smul_left {U : Scheme.{0}} {A C : Over U}
    [GrpObj A] [ModObj A C] {x y : (quotientSlice A C).CoGrothendieck}
    (f : x ⟶ y) {T : Over U} (v : T ⟶ A) (e : T ⟶ x.fiber.E) :
    letI := x.fiber.act
    letI := y.fiber.act
    (CartesianMonoidalCategory.lift v e ≫ γ[A, x.fiber.E]).left ≫
        (normalQuotientCarrierMap f).left =
      (CartesianMonoidalCategory.lift v (e ≫ normalQuotientCarrierMap f) ≫ γ[A, y.fiber.E]).left :=
  congrArg CommaMorphism.left (quotientSlice_carrier_smul f v e)

set_option backward.isDefEq.respectTransparency false in
theorem quotientSlice_compare_marks {V : Scheme.{0}} {A C : Over V}
    [GrpObj A] [ModObj A C] [Smooth A.hom]
    {D : Type*} [Category* D] (P : D ⥤ (quotientSlice A C).CoGrothendieck)
    [P.Full] [P.Faithful] {x y w z : D} (f : y ⟶ x) (g : w ⟶ x)
    {T : Over V} (s : T ⟶ (P.obj z).fiber.E) (hs : IsIso (s ≫ (P.obj z).fiber.π))
    (i : T ⟶ (P.obj y).fiber.E) (l : T ⟶ (P.obj w).fiber.E)
    (hc : s ≫ (P.obj z).fiber.eps = l ≫ (P.obj w).fiber.eps)
    (h : i ≫ normalQuotientCarrierMap (P.map f) = l ≫ normalQuotientCarrierMap (P.map g)) :
    ∃ (r : z ⟶ y) (u : z ⟶ w), s ≫ normalQuotientCarrierMap (P.map r) = i ∧
      s ≫ normalQuotientCarrierMap (P.map u) = l ∧ r ≫ f = u ≫ g := by
  have hi : s ≫ (P.obj z).fiber.eps = i ≫ (P.obj y).fiber.eps := by
    rw [hc, ← (normalQuotientCarrierMap_laws (P.map f)).2,
      ← (normalQuotientCarrierMap_laws (P.map g)).2, ← Category.assoc l, ← Category.assoc i, h]
  obtain ⟨r, hr⟩ := quotientSlice_marked_lift s hs i hi
  obtain ⟨u, hu⟩ := quotientSlice_marked_lift s hs l hc
  refine ⟨P.preimage r, P.preimage u, ?_, ?_, P.map_injective ?_⟩
  · rw [P.map_preimage, hr]
  · rw [P.map_preimage, hu]
  apply quotientSlice_marked_ext s hs
  rw [P.map_comp, P.map_comp, P.map_preimage, P.map_preimage, normalQuotientCarrierMap_comp,
    normalQuotientCarrierMap_comp, ← Category.assoc s (normalQuotientCarrierMap r),
    ← Category.assoc s (normalQuotientCarrierMap u), hr, hu, h]

set_option backward.isDefEq.respectTransparency false in
theorem quotientSlice_marked_translation
    {V U : Scheme.{0}} {A' C' : Over V} {A C : Over U}
    [GrpObj A'] [ModObj A' C'] [Smooth A'.hom] [GrpObj A] [ModObj A C]
    {D : Type*} [Category* D] (h : V ⟶ U) (a : A'.left ⟶ A.left)
    (P : D ⥤ (quotientSlice A' C').CoGrothendieck) [P.Full] [P.Faithful]
    (Q : D ⥤ (quotientSlice A C).CoGrothendieck)
    (z : (Σ T : Over V, T ⟶ C') → D) :
    let J := Σ T : Over V, T ⟶ C'
    let W (j : J) := j.1
    ∀ (s : ∀ j, W j ⟶ (P.obj (z j)).fiber.E),
    (∀ j, IsIso (s j ≫ (P.obj (z j)).fiber.π)) →
    (∀ j, s j ≫ (P.obj (z j)).fiber.eps = j.2) →
    ∀ (t : ∀ j, (W j).left ⟶ (Q.obj (z j)).fiber.E.left),
    let src {x : D} (j : J) (f : z j ⟶ x) := s j ≫ normalQuotientCarrierMap (P.map f)
    let dst {x : D} (j : J) (f : z j ⟶ x) := t j ≫ (normalQuotientCarrierMap (Q.map f)).left
    (∀ j k (f : z j ⟶ z k) (l : W j ⟶ W k),
      src j f = l ≫ s k → dst j f = l.left ≫ t k) →
    (∀ j k (f : z j ⟶ z k) (l : W j ⟶ W k) (v : W j ⟶ A'),
      letI := (P.obj (z k)).fiber.act
      letI := (Q.obj (z k)).fiber.act
      src j f = CartesianMonoidalCategory.lift v (l ≫ s k) ≫ γ[A', (P.obj (z k)).fiber.E] →
      let B := Over.mk ((W j).hom ≫ h)
      ∃ (v₀ : B ⟶ A) (e₀ : B ⟶ (Q.obj (z k)).fiber.E),
        v₀.left = v.left ≫ a ∧ e₀.left = l.left ≫ t k ∧
        dst j f = (CartesianMonoidalCategory.lift v₀ e₀ ≫ γ[A, (Q.obj (z k)).fiber.E]).left) →
    (∀ x j k (f : z j ⟶ x) (g : z k ⟶ x) (T : Over V) (i : T ⟶ W j) (l : T ⟶ W k),
      i ≫ src j f = l ≫ src k g → i.left ≫ dst j f = l.left ≫ dst k g) ∧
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
          (CartesianMonoidalCategory.lift v₀ e₀ ≫ γ[A, (Q.obj x).fiber.E]).left) := by
  intro J W s iso hs t src dst agree translate
  have comp (m j : J) {x : D} (r : z m ⟶ z j) (f : z j ⟶ x) :
      dst m (r ≫ f) = dst m r ≫ (normalQuotientCarrierMap (Q.map f)).left := by
    dsimp only [dst]
    rw [Q.map_comp, normalQuotientCarrierMap_comp, Over.comp_left, Category.assoc]
  constructor
  · intro x j k f b T i l he
    let m : J := ⟨T, (l ≫ s k) ≫ (P.obj (z k)).fiber.eps⟩
    obtain ⟨r,u,hr,hu,eq⟩ := quotientSlice_compare_marks P f b (z := z m) (s m) (iso m)
      (i ≫ s j) (l ≫ s k) (hs m)
      (by rw [Category.assoc, Category.assoc]; exact he)
    have e := congrArg (fun p => dst m p) eq
    dsimp only at e
    rw [comp, comp, agree m j r i hr, agree m k u l hu, Category.assoc, Category.assoc] at e
    exact e
  · intro x j k f b T i l v he
    let _ := (P.obj (z j)).fiber.act
    let _ := (Q.obj (z j)).fiber.act
    let m : J := ⟨T, (l ≫ s k) ≫ (P.obj (z k)).fiber.eps⟩
    let e := CartesianMonoidalCategory.lift v (i ≫ s j) ≫ γ[A', (P.obj (z j)).fiber.E]
    obtain ⟨r,u,hr,hu,eq⟩ := quotientSlice_compare_marks P f b (z := z m) (s m) (iso m)
      e (l ≫ s k) (hs m)
      (by dsimp only [e]; rw [quotientSlice_carrier_smul, Category.assoc, Category.assoc]; exact he)
    obtain ⟨v₀,e₀,hv,he₀,hr₀⟩ := translate m j r i v hr
    have w := congrArg (fun p => dst m p) eq
    dsimp only at w
    rw [comp, comp, hr₀, agree m k u l hu, Category.assoc l.left] at w
    refine ⟨v₀, e₀ ≫ normalQuotientCarrierMap (Q.map f), hv, ?_, ?_⟩
    · rw [Over.comp_left, he₀, Category.assoc]
    · exact w.symm.trans (quotientSlice_carrier_smul_left (Q.map f) v₀ e₀)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
theorem conormalAtlas_push_arrows {U V : Scheme.{0}}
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
    (∀ j k (f : z j ⟶ z k) (l : W j ⟶ W k),
      src j f = l ≫ s k → dst j f = l.left ≫ t k) →
    (∀ j k (f : z j ⟶ z k) (l : W j ⟶ W k) (v : W j ⟶ A'),
      letI := (P.obj (z k)).fiber.act
      letI := (Q.obj (z k)).fiber.act
      src j f = CartesianMonoidalCategory.lift v (l ≫ s k) ≫ γ[A', (P.obj (z k)).fiber.E] →
      let B := Over.mk ((W j).hom ≫ h)
      ∃ (v₀ : B ⟶ A) (e₀ : B ⟶ (Q.obj (z k)).fiber.E),
        v₀.left = v.left ≫ a ∧ e₀.left = l.left ≫ t k ∧
        dst j f = (CartesianMonoidalCategory.lift v₀ e₀ ≫ γ[A, (Q.obj (z k)).fiber.E]).left) →
    Nonempty (conormalQuotientTransitionModel d d' h a c g) := by
  intro A' C' A D P Q base atlas J W z s hs chart t ht hc src dst agree translate
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  let := conormalTranslationGrpObjAdapter H'
  let := conormalTranslationAction d'
  have : Smooth A'.hom := (conormalGroup_smooth H' hH).1
  have : P.IsEquivalence := sliceExtensionTotalComparison_isEquivalence (quotientSlice A' C')
  have iso (m : J) : IsIso (s m ≫ (P.obj (z m)).fiber.π) := by
    have he : (s m ≫ (P.obj (z m)).fiber.π).left = eqToHom (z m).fiber.2.symm := by
      apply (cancel_mono (eqToHom (z m).fiber.2)).mp
      rw [eqToHom_trans, eqToHom_refl]
      exact (hs m).1
    have : IsIso (s m ≫ (P.obj (z m)).fiber.π).left := by rw [he]; infer_instance
    exact Over.isIso_of_isIso_left _
  refine conormalAtlas_push d d' h a c g hH atlas s hs chart t ht hc ?_ ?_
  · exact (quotientSlice_marked_translation h a P Q z s iso
      (fun m => Over.OverMorphism.ext (hs m).2) t agree translate).1
  · exact (quotientSlice_marked_translation h a P Q z s iso
      (fun m => Over.OverMorphism.ext (hs m).2) t agree translate).2

end HodgeAtoms.Stack
