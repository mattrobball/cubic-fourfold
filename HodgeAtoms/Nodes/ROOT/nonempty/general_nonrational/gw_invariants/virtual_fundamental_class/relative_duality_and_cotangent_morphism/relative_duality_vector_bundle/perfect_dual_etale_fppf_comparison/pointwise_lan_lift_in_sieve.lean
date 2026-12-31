module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Limits.FunctorToTypes

public section

open CategoryTheory Opposite CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Sections of a pointwise Kan extension of sheafified representables lift locally
through charts in any covering sieve. -/
theorem pointwiseLan_lift_in_sieve {C D E : Type w}
    [Category.{w} C] [Category.{w} D] [Category.{w} E]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (L : GrothendieckTopology E) (p : E ⥤ C) (q : E ⥤ D)
    [p.IsCocontinuous L J] [q.IsContinuous L K]
    (u : C ⥤ Sheaf K (Type w))
    (ι : (q ⋙ yoneda) ⋙ presheafToSheaf K (Type w) ⟶ p ⋙ u)
    (h : (Functor.LeftExtension.mk u ι).IsPointwiseLeftKanExtension)
    (c : C) (T : Sieve c) (hT : T ∈ J c) (Y : D) (s : (u.obj c).obj.obj (op Y)) :
    ∃ R : Sieve Y, R ∈ K Y ∧ ∀ (Z : D) (a : Z ⟶ Y), R.arrows a →
      ∃ (e : E) (b : p.obj e ⟶ c), T.arrows b ∧
        ∃ t : (u.obj (p.obj e)).obj.obj (op Z),
          (u.map b).hom.app (op Z) t = (u.obj c).obj.map a.op s := by
  let U := sheafToPresheaf K (Type w)
  let A := presheafToSheaf K (Type w)
  let η : q ⋙ yoneda ⟶ (p ⋙ u) ⋙ U :=
    Functor.whiskerLeft (q ⋙ yoneda) (sheafificationAdjunction K (Type w)).unit ≫
      Functor.whiskerRight ι U
  -- Compute the pointwise colimit before sheafification.
  let B := CostructuredArrow.proj p c ⋙ q ⋙ yoneda
  let t : Cocone (B ⋙ A) := (Functor.LeftExtension.mk u ι).coconeAt c
  let ht : IsColimit t := h c
  let hc := isColimitOfPreserves A (colimit.isColimit B)
  let i : A.obj (colimit B) ≅ u.obj c := hc.coconePointUniqueUpToIso ht
  let φ : colimit B ⟶ (u.obj c).obj := toSheafify K _ ≫ U.map i.hom
  have : Presheaf.IsLocallySurjective K φ := by
    unfold φ
    infer_instance
  have leg (j : CostructuredArrow p c) :
      colimit.ι B j ≫ φ = η.app j.left ≫ U.map (u.map j.hom) := by
    have hj : A.map (colimit.ι B j) ≫ i.hom = ι.app j.left ≫ u.map j.hom :=
      hc.comp_coconePointUniqueUpToIso_hom ht j
    refine (toSheafify_naturality_assoc K (colimit.ι B j) (U.map i.hom)).trans ?_
    change toSheafify K (B.obj j) ≫ U.map (A.map (colimit.ι B j)) ≫ U.map i.hom =
      (toSheafify K (B.obj j) ≫ U.map (ι.app j.left)) ≫ U.map (u.map j.hom)
    rw [← U.map_comp, hj, U.map_comp, Category.assoc]
  let R : Sieve Y := {
    arrows := fun Z a => ∃ (e : E) (b : p.obj e ⟶ c), T.arrows b ∧
      ∃ v : (u.obj (p.obj e)).obj.obj (op Z),
        (u.map b).hom.app (op Z) v = (u.obj c).obj.map a.op s
    downward_closed := by
      rintro Z W a ⟨e, b, hb, v, hv⟩ g
      refine ⟨e, b, hb, (u.obj (p.obj e)).obj.map g.op v, ?_⟩
      rw [NatTrans.naturality_apply, hv, op_comp, Functor.map_comp_apply] }
  refine ⟨R, ?_, fun _ _ ha => ha⟩
  apply K.transitive (Presheaf.imageSieve_mem K φ (U := op Y) s)
  rintro Z a ⟨v, hv⟩
  obtain ⟨j, f, hf⟩ := FunctorToTypes.jointly_surjective' B (op Z) v
  have hs : (u.map j.hom).hom.app (op Z) ((η.app j.left).app (op Z) f) =
      (u.obj c).obj.map a.op s := by
    rw [hf] at hv
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (leg j) (op Z)) f).symm.trans hv
  -- Refine this representative by the pullback of T on its chart.
  let V := (T.pullback j.hom).functorPullback p
  have hV : V.functorPushforward q ∈ K (q.obj j.left) :=
    (CoverPreserving.of_isContinuous q L K).cover_preserve
      (Functor.IsCocontinuous.cover_lift (J.pullback_stable j.hom hT))
  refine K.superset_covering ?_ (K.pullback_stable f hV)
  intro W g hg
  change (V.functorPushforward q) (g ≫ f) at hg
  obtain ⟨d, b, k, hb, hk⟩ := hg
  refine ⟨d, p.map b ≫ j.hom, hb, (η.app d).app (op W) k, ?_⟩
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality b) (op W)) k
  change (η.app j.left).app (op W) (k ≫ q.map b) =
    (u.map (p.map b)).hom.app (op W) ((η.app d).app (op W) k) at he
  rw [← hk] at he
  have hg' : (η.app j.left).app (op W) (g ≫ f) =
      (u.obj (p.obj j.left)).obj.map g.op ((η.app j.left).app (op Z) f) :=
    NatTrans.naturality_apply (η.app j.left) g.op f
  change (u.map (p.map b ≫ j.hom)).hom.app (op W) _ = (u.obj c).obj.map (g ≫ a).op s
  rw [u.map_comp, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, types_comp_apply,
    ← he, hg', NatTrans.naturality_apply, hs, op_comp, Functor.map_comp_apply]

end HodgeAtoms.Stack
