module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Precoverage
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_over_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1

/-!
# Fibre products of étale arrows between charts of a stack

Let `X` be a pseudofunctor on schemes and let `P` be a property of morphisms of schemes such that
charts with property `P` remain so after precomposition with an étale map. An arrow of charts with
étale map of algebraic spaces has a fibre product with every arrow of charts, computed on the
algebraic spaces.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}

/-- A commutative square of charts is a fibre product when its square of algebraic spaces is one. -/
theorem chart_isPullback_of_space {Z W S U : AlgebraicSpaceEtaleObject X P} {p : Z ⟶ W}
    {q : Z ⟶ S} {f : W ⟶ U} {g : S ⟶ U} (w : p ≫ f = q ≫ g)
    (h : IsPullback (EtaleSiteHom.φ p).hom (EtaleSiteHom.φ q).hom (EtaleSiteHom.φ f).hom
      (EtaleSiteHom.φ g).hom) : IsPullback p q f g := by
  have key (s : PullbackCone f g) : ∃ l : s.pt ⟶ Z, l ≫ p = s.fst ∧ l ≫ q = s.snd := by
    have e : (EtaleSiteHom.φ s.fst).hom ≫ (EtaleSiteHom.φ f).hom =
        (EtaleSiteHom.φ s.snd).hom ≫ (EtaleSiteHom.φ g).hom :=
      congrArg (fun k => (EtaleSiteHom.φ k).hom) s.condition
    obtain ⟨l, hl, hl₁⟩ := chart_overLift s.fst p (ObjectProperty.homMk (h.lift _ _ e))
      (ObjectProperty.hom_ext _ (h.lift_fst _ _ e))
    refine ⟨l, hl₁, chartHom_eq_of_comp_eq g (ObjectProperty.hom_ext _ ?_) ?_⟩
    · change (EtaleSiteHom.φ l).hom ≫ (EtaleSiteHom.φ q).hom = (EtaleSiteHom.φ s.snd).hom
      rw [hl]
      exact h.lift_snd _ _ e
    · rw [Category.assoc, ← w, ← Category.assoc, hl₁]
      exact s.condition
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => (key s).choose)
    (fun s => (key s).choose_spec.1) (fun s => (key s).choose_spec.2) (fun s m h₁ h₂ => ?_)⟩⟩
  have hc := (key s).choose_spec
  have e₁ : m ≫ p = (key s).choose ≫ p := h₁.trans hc.1.symm
  have e₂ : m ≫ q = (key s).choose ≫ q := h₂.trans hc.2.symm
  exact chartHom_eq_of_comp_eq p (ObjectProperty.hom_ext _ (h.hom_ext
    (congrArg (fun k => (EtaleSiteHom.φ k).hom) e₁)
    (congrArg (fun k => (EtaleSiteHom.φ k).hom) e₂))) e₁

/-- An arrow of charts with étale map of algebraic spaces has a fibre product with every arrow of
charts, computed on the algebraic spaces. -/
theorem exists_chart_isPullback_space
    (hP : ∀ {V' V : AlgSpace.{u}} (φ : V' ⟶ V) (v : (ofAlgSpace V).toSchPseudofunctor.StrongTrans X),
      IsEtaleSpaceHom φ → IsRepresentableWith (HoldsViaSome P) v →
        IsRepresentableWith (HoldsViaSome P)
          (Pseudofunctor.StrongTrans.vcomp (CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom) v))
    {W S U : AlgebraicSpaceEtaleObject X P} (f : W ⟶ U) (g : S ⟶ U)
    (hf : IsEtaleSpaceHom (EtaleSiteHom.φ f)) :
    ∃ (Z : AlgebraicSpaceEtaleObject X P) (p : Z ⟶ W) (q : Z ⟶ S), p ≫ f = q ≫ g ∧
      IsPullback (EtaleSiteHom.φ p).hom (EtaleSiteHom.φ q).hom (EtaleSiteHom.φ f).hom
        (EtaleSiteHom.φ g).hom := by
  let E : AlgSpace.{u} := ⟨pullback (EtaleSiteHom.φ f).hom (EtaleSiteHom.φ g).hom,
    isAlgebraicSpace_pullback _ _ W.V.property S.V.property U.V.property⟩
  let a : E ⟶ W.V := ObjectProperty.homMk (pullback.fst _ _)
  let b : E ⟶ S.V := ObjectProperty.homMk (pullback.snd _ _)
  have h : IsPullback a.hom b.hom (EtaleSiteHom.φ f).hom (EtaleSiteHom.φ g).hom :=
    IsPullback.of_hasPullback _ _
  have hb : IsEtaleSpaceHom b := isEtaleSpaceHom_of_isPullback_fst b a _ _ h.flip hf
  let v : (ofAlgSpace E).toSchPseudofunctor.StrongTrans X :=
    Pseudofunctor.StrongTrans.vcomp (CategoryTheory.Pseudofunctor.ofPresheafMap b.hom) S.v
  let Z : AlgebraicSpaceEtaleObject X P := ⟨E, v, hP b S.v hb S.isEtale⟩
  let q : Z ⟶ S := EtaleSiteHom.mk (U := Z) (V := S) b
    (Iso.refl (C := (ofAlgSpace E).toSchPseudofunctor ⟶ X) v)
  obtain ⟨p, hp, hpq⟩ := chart_overLift (q ≫ g) f a (ObjectProperty.hom_ext _ h.w)
  refine ⟨Z, p, q, hpq, ?_⟩
  rw [hp]
  exact h

/-- Every fibre product of an arrow of charts with étale map of algebraic spaces is computed on the
algebraic spaces. -/
theorem chart_isPullback_space
    (hP : ∀ {V' V : AlgSpace.{u}} (φ : V' ⟶ V) (v : (ofAlgSpace V).toSchPseudofunctor.StrongTrans X),
      IsEtaleSpaceHom φ → IsRepresentableWith (HoldsViaSome P) v →
        IsRepresentableWith (HoldsViaSome P)
          (Pseudofunctor.StrongTrans.vcomp (CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom) v))
    {Z W S U : AlgebraicSpaceEtaleObject X P} {p : Z ⟶ W} {q : Z ⟶ S} {f : W ⟶ U} {g : S ⟶ U}
    (h : IsPullback p q f g) (hf : IsEtaleSpaceHom (EtaleSiteHom.φ f)) :
    IsPullback (EtaleSiteHom.φ p).hom (EtaleSiteHom.φ q).hom (EtaleSiteHom.φ f).hom
      (EtaleSiteHom.φ g).hom := by
  obtain ⟨Z', p', q', w', h'⟩ := exists_chart_isPullback_space hP f g hf
  let e : Z ≅ Z' := h.isoIsPullback _ _ (chart_isPullback_of_space w' h')
  have ep : e.hom ≫ p' = p := h.isoIsPullback_hom_fst _ _ _
  have eq : e.hom ≫ q' = q := h.isoIsPullback_hom_snd _ _ _
  let i : Z'.V.obj ≅ Z.V.obj :=
    { hom := (EtaleSiteHom.φ e.inv).hom
      inv := (EtaleSiteHom.φ e.hom).hom
      hom_inv_id := congrArg (fun k => (EtaleSiteHom.φ k).hom) e.inv_hom_id
      inv_hom_id := congrArg (fun k => (EtaleSiteHom.φ k).hom) e.hom_inv_id }
  have e₁ : (EtaleSiteHom.φ p').hom = i.hom ≫ (EtaleSiteHom.φ p).hom :=
    congrArg (fun k => (EtaleSiteHom.φ k).hom) ((Iso.inv_comp_eq e).2 ep.symm).symm
  have e₂ : (EtaleSiteHom.φ q').hom = i.hom ≫ (EtaleSiteHom.φ q).hom :=
    congrArg (fun k => (EtaleSiteHom.φ k).hom) ((Iso.inv_comp_eq e).2 eq.symm).symm
  exact h'.of_iso i (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simpa using e₁) (by simpa using e₂)
    (by simp) (by simp)

/-- The étale coverings of charts are stable under base change. -/
theorem chartEtalePrecoverage_isStableUnderBaseChange
    (hP : ∀ {V' V : AlgSpace.{u}} (φ : V' ⟶ V) (v : (ofAlgSpace V).toSchPseudofunctor.StrongTrans X),
      IsEtaleSpaceHom φ → IsRepresentableWith (HoldsViaSome P) v →
        IsRepresentableWith (HoldsViaSome P)
          (Pseudofunctor.StrongTrans.vcomp (CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom) v)) :
    (chartEtalePrecoverage X P).IsStableUnderBaseChange where
  mem_coverings_of_isPullback {ι S W} f hR {Y} g {Z} p₁ p₂ h := by
    have hf (i : ι) : IsEtaleSpaceHom (EtaleSiteHom.φ (f i)) := hR.1 (f i) ⟨i⟩
    have hd (i : ι) := chart_isPullback_space hP (h i).flip (hf i)
    refine ⟨?_, fun x => ?_⟩
    · rintro _ _ ⟨i⟩
      exact isEtaleSpaceHom_of_isPullback_fst _ _ _ _ (hd i).flip (hf i)
    · obtain ⟨_, _, ⟨i⟩, y, hy⟩ := hR.2 (Points.map (EtaleSiteHom.φ g).hom x)
      obtain ⟨Q, a, ha⟩ := (Z i).V.property.exists_etaleAtlas
      obtain ⟨z, hz⟩ := exists_points_lift_of_isPullback (hd i).flip ha x y hy.symm
      exact ⟨_, _, ⟨i⟩, Points.map a z, (pointsMap_comp _ _ _).symm.trans hz⟩

/-- Étale coverings of charts have fibre products with every arrow. -/
theorem chartEtalePrecoverage_hasPullbacks
    (hP : ∀ {V' V : AlgSpace.{u}} (φ : V' ⟶ V) (v : (ofAlgSpace V).toSchPseudofunctor.StrongTrans X),
      IsEtaleSpaceHom φ → IsRepresentableWith (HoldsViaSome P) v →
        IsRepresentableWith (HoldsViaSome P)
          (Pseudofunctor.StrongTrans.vcomp (CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom) v)) :
    (chartEtalePrecoverage X P).HasPullbacks where
  hasPullbacks_of_mem {S U R} g hR := by
    refine ⟨fun {W f} hf => ?_⟩
    obtain ⟨Z, p, q, hw, h⟩ := exists_chart_isPullback_space hP f g (hR.1 f hf)
    first
      | exact (chart_isPullback_of_space hw h).hasPullback
      | exact (chart_isPullback_of_space hw h).flip.hasPullback

end HodgeAtoms.Stack
