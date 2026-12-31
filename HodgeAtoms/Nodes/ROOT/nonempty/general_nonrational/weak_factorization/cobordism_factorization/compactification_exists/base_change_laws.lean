module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.base_change_test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.pullback_linearization_square

public section

open AlgebraicGeometry CategoryTheory Scheme.Modules

universe u

namespace HodgeAtoms

/-- The pullback of a base-changed morphism along `f'` is the base change of its pullback
along a map `k ≫ f = f' ≫ kP`. -/
private theorem sharp_push {X Y P Q V W : Scheme.{u}} (π : X ⟶ Y) (a q : P ⟶ Y)
    (a' q' : Q ⟶ X) (kP : Q ⟶ P) (hA : a' ≫ π = kP ≫ a) (hQ : q' ≫ π = kP ≫ q)
    (E : Y.Modules) (θ : (pullback a).obj E ⟶ (pullback q).obj E)
    (f : V ⟶ P) (f' : W ⟶ Q) (k : W ⟶ V) (hf : f' ≫ kP = k ≫ f)
    (sa : CommSq (f' ≫ a') k π (f ≫ a)) (sq : CommSq (f' ≫ q') k π (f ≫ q))
    (cA : CommSq a' kP π a) (cQ : CommSq q' kP π q) :
    ((pullbackComp f' a').inv.app ((pullback π).obj E) ≫
        (pullback f').map ((pullbackCompIsoOfCommSq cA).hom.app E ≫ (pullback kP).map θ ≫
          (pullbackCompIsoOfCommSq cQ).inv.app E) ≫
        (pullbackComp f' q').hom.app ((pullback π).obj E)) ≫
      (pullbackCompIsoOfCommSq sq).hom.app E =
    (pullbackCompIsoOfCommSq sa).hom.app E ≫
      (pullback k).map ((pullbackComp f a).inv.app E ≫ (pullback f).map θ ≫
        (pullbackComp f q).hom.app E) := by
  have ha : (f' ≫ a') ≫ π = (f' ≫ kP) ≫ a := by
    rw [Category.assoc, hA, ← Category.assoc]
  have hq : (f' ≫ kP) ≫ q = (f' ≫ q') ≫ π := by
    rw [Category.assoc, ← hQ, ← Category.assoc]
  refine pullbackLinearizationSquare π k f a q (f' ≫ a') (f' ≫ q') (f' ≫ kP) hf
    ha hq sa sq E θ _ ?_
  have hQ' : kP ≫ q = q' ≫ π := hQ.symm
  have hcQ : (pullbackCompIsoOfCommSq cQ).inv.app E =
      (pullbackComp kP q).hom.app E ≫ (pullbackCongr hQ').hom.app E ≫
        (pullbackComp q' π).inv.app E := by
    rw [pullbackCompIsoOfCommSq_inv_app]
    simp [pullbackCongr]
  have hnat : (pullbackComp f' kP).inv.app ((pullback a).obj E) ≫
        (pullback f').map ((pullback kP).map θ) =
      (pullback (f' ≫ kP)).map θ ≫ (pullbackComp f' kP).inv.app ((pullback q).obj E) := by
    have h := (pullbackComp f' kP).inv.naturality θ
    simp only [Functor.comp_map] at h
    exact h.symm
  rw [hcQ, pullbackCompIsoOfCommSq_hom_app]
  simp only [Functor.map_comp, Category.assoc]
  rw [pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
    reassoc_of% hnat,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app]
  rw [show (pullbackComp f' q').inv.app ((pullback π).obj E) ≫
        (pullbackComp f' q').hom.app ((pullback π).obj E) = 𝟙 _ from Iso.inv_hom_id_app _ _,
    Category.comp_id]
  simp only [eqToHom_trans_assoc, Category.id_comp]

/-- The canonical comparisons of equal morphisms commute with base change. -/
private theorem congr_comp_iso {X Y V W : Scheme.{u}} (π : X ⟶ Y) (k : W ⟶ V)
    {s s' : W ⟶ X} {t t' : V ⟶ Y} (hs : s = s') (ht : t = t')
    (c : CommSq s k π t) (c' : CommSq s' k π t') (E : Y.Modules) :
    (pullbackCongr hs).hom.app ((pullback π).obj E) ≫
        (pullbackCompIsoOfCommSq c').hom.app E =
      (pullbackCompIsoOfCommSq c).hom.app E ≫
        (pullback k).map ((pullbackCongr ht).hom.app E) := by
  subst hs ht
  simp [pullbackCongr]

/-- A morphism compatible with `φ` along `t` stays compatible after pulling back. -/
private theorem sharp_naturality {X Q W : Scheme.{u}} (a q : Q ⟶ X) (f : W ⟶ Q)
    {M N : X.Modules} (t : M ⟶ N) (Θ : (pullback a).obj M ⟶ (pullback q).obj M)
    (φ : (pullback a).obj N ⟶ (pullback q).obj N)
    (h : Θ ≫ (pullback q).map t = (pullback a).map t ≫ φ) :
    ((pullbackComp f a).inv.app M ≫ (pullback f).map Θ ≫ (pullbackComp f q).hom.app M) ≫
        (pullback (f ≫ q)).map t =
      (pullback (f ≫ a)).map t ≫
        (pullbackComp f a).inv.app N ≫ (pullback f).map φ ≫ (pullbackComp f q).hom.app N := by
  have hq : (pullbackComp f q).hom.app M ≫ (pullback (f ≫ q)).map t =
      (pullback f).map ((pullback q).map t) ≫ (pullbackComp f q).hom.app N :=
    ((pullbackComp f q).hom.naturality t).symm
  have ha : (pullback (f ≫ a)).map t ≫ (pullbackComp f a).inv.app N =
      (pullbackComp f a).inv.app M ≫ (pullback f).map ((pullback a).map t) :=
    (pullbackComp f a).inv.naturality t
  simp only [Category.assoc]
  rw [hq, reassoc_of% ha, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h]

/-- Conjugating by the unit comparisons is the identity exactly on the canonical comparison. -/
private theorem unit_conj_iff {X : Scheme.{u}} {s t : X ⟶ X} (hs : s = 𝟙 X) (ht : t = 𝟙 X)
    (M : X.Modules) (Z : (pullback s).obj M ⟶ (pullback t).obj M) :
    (pullbackId X).inv.app M ≫ (pullbackCongr hs.symm).hom.app M ≫ Z ≫
        (pullbackCongr ht).hom.app M ≫ (pullbackId X).hom.app M = 𝟙 M ↔
      Z = (pullbackCongr (hs.trans ht.symm)).hom.app M := by
  subst hs ht
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  erw [Category.id_comp, Category.id_comp]
  constructor
  · intro h
    rw [← cancel_epi ((pullbackId X).inv.app M), ← cancel_mono ((pullbackId X).hom.app M),
      Category.assoc, h]
    erw [Category.comp_id]
    exact (Iso.inv_hom_id_app (pullbackId X) M).symm
  · rintro rfl
    erw [Category.id_comp]
    exact Iso.inv_hom_id_app (pullbackId X) M

/-- **Unit law after flat base change.** If a morphism over the base is compatible, through the
counit, with a morphism upstairs satisfying the unit law, then it satisfies the unit law. -/
theorem unitLaw_of_baseChange {X Y P Q : Scheme.{u}} (π : X ⟶ Y) [QuasiCompact π]
    [QuasiSeparated π] (a q : P ⟶ Y) (a' q' : Q ⟶ X) (kP : Q ⟶ P)
    (cA : CommSq a' kP π a) (cQ : CommSq q' kP π q) (u : Y ⟶ P) (u' : X ⟶ Q)
    (hu : u' ≫ kP = π ≫ u) (hua : u ≫ a = 𝟙 Y) (huq : u ≫ q = 𝟙 Y)
    (hua' : u' ≫ a' = 𝟙 X) (huq' : u' ≫ q' = 𝟙 X) (M : X.Modules) [M.IsQuasicoherent]
    (θ : (pullback a).obj ((pushforward π).obj M) ⟶ (pullback q).obj ((pushforward π).obj M))
    (φ : (pullback a').obj M ⟶ (pullback q').obj M)
    (compat : ((pullbackCompIsoOfCommSq cA).hom.app ((pushforward π).obj M) ≫
          (pullback kP).map θ ≫
          (pullbackCompIsoOfCommSq cQ).inv.app ((pushforward π).obj M)) ≫
        (pullback q').map ((pullbackPushforwardAdjunction π).counit.app M) =
      (pullback a').map ((pullbackPushforwardAdjunction π).counit.app M) ≫ φ)
    (law : (pullbackId X).inv.app M ≫ (pullbackCongr hua'.symm).hom.app M ≫
      (pullbackComp u' a').inv.app M ≫ (pullback u').map φ ≫
      (pullbackComp u' q').hom.app M ≫ (pullbackCongr huq').hom.app M ≫
      (pullbackId X).hom.app M = 𝟙 M) :
    (pullbackId Y).inv.app ((pushforward π).obj M) ≫
      (pullbackCongr hua.symm).hom.app ((pushforward π).obj M) ≫
      (pullbackComp u a).inv.app ((pushforward π).obj M) ≫ (pullback u).map θ ≫
      (pullbackComp u q).hom.app ((pushforward π).obj M) ≫
      (pullbackCongr huq).hom.app ((pushforward π).obj M) ≫
      (pullbackId Y).hom.app ((pushforward π).obj M) = 𝟙 ((pushforward π).obj M) := by
  have sa : CommSq (u' ≫ a') π π (u ≫ a) :=
    ⟨by rw [hua, hua', Category.id_comp, Category.comp_id]⟩
  have sq : CommSq (u' ≫ q') π π (u ≫ q) :=
    ⟨by rw [huq, huq', Category.id_comp, Category.comp_id]⟩
  have H : IsPullback (u' ≫ q') π π (u ≫ q) := by
    have : IsIso (u' ≫ q') := by rw [huq']; infer_instance
    have : IsIso (u ≫ q) := by rw [huq]; infer_instance
    exact IsPullback.of_horiz_isIso sq
  have : Flat (u ≫ q) := by rw [huq]; infer_instance
  have hφ := (unit_conj_iff hua' huq' M
    ((pullbackComp u' a').inv.app M ≫ (pullback u').map φ ≫
      (pullbackComp u' q').hom.app M)).1 (by simpa only [Category.assoc] using law)
  have key : (pullbackComp u a).inv.app ((pushforward π).obj M) ≫ (pullback u).map θ ≫
        (pullbackComp u q).hom.app ((pushforward π).obj M) =
      (pullbackCongr (hua.trans huq.symm)).hom.app ((pushforward π).obj M) := by
    refine eq_of_baseChange_transport H M ((pullbackCompIsoOfCommSq sa).app _)
      (sharp_push π a q a' q' kP cA.w cQ.w _ θ u u' π hu sa sq cA cQ)
      (congr_comp_iso π π (hua'.trans huq'.symm) (hua.trans huq.symm) sa sq _) ?_
    refine (sharp_naturality a' q' u' _ _ φ compat).trans ?_
    rw [hφ]
    exact (pullbackCongr (hua'.trans huq'.symm)).hom.naturality
      ((pullbackPushforwardAdjunction π).counit.app M)
  have := (unit_conj_iff hua huq ((pushforward π).obj M) _).2 key
  simpa only [Category.assoc] using this

/-- **Cocycle law after flat base change.** If a morphism over the base is compatible, through
the counit, with a morphism upstairs satisfying the cocycle law, then it satisfies the cocycle
law. -/
theorem cocycleLaw_of_baseChange {X Y P Q V W : Scheme.{u}} (π : X ⟶ Y) [QuasiCompact π]
    [QuasiSeparated π] (a q : P ⟶ Y) (a' q' : Q ⟶ X) (kP : Q ⟶ P)
    (cA : CommSq a' kP π a) (cQ : CommSq q' kP π q) (m b r : V ⟶ P) (m' b' r' : W ⟶ Q)
    (k : W ⟶ V) (hm : m' ≫ kP = k ≫ m) (hb : b' ≫ kP = k ≫ b) (hr : r' ≫ kP = k ≫ r)
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    (hma' : m' ≫ a' = b' ≫ a') (hbq' : b' ≫ q' = r' ≫ a') (hmq' : m' ≫ q' = r' ≫ q')
    (H : IsPullback (r' ≫ q') k π (r ≫ q)) [Flat (r ≫ q)] (M : X.Modules) [M.IsQuasicoherent]
    (θ : (pullback a).obj ((pushforward π).obj M) ⟶ (pullback q).obj ((pushforward π).obj M))
    (φ : (pullback a').obj M ⟶ (pullback q').obj M)
    (compat : ((pullbackCompIsoOfCommSq cA).hom.app ((pushforward π).obj M) ≫
          (pullback kP).map θ ≫
          (pullbackCompIsoOfCommSq cQ).inv.app ((pushforward π).obj M)) ≫
        (pullback q').map ((pullbackPushforwardAdjunction π).counit.app M) =
      (pullback a').map ((pullbackPushforwardAdjunction π).counit.app M) ≫ φ)
    (law : (pullbackComp m' a').inv.app M ≫ (pullback m').map φ ≫
        (pullbackComp m' q').hom.app M ≫ (pullbackCongr hmq').hom.app M =
      (pullbackCongr hma').hom.app M ≫ (pullbackComp b' a').inv.app M ≫
        (pullback b').map φ ≫ (pullbackComp b' q').hom.app M ≫
        (pullbackCongr hbq').hom.app M ≫ (pullbackComp r' a').inv.app M ≫
        (pullback r').map φ ≫ (pullbackComp r' q').hom.app M) :
    (pullbackComp m a).inv.app ((pushforward π).obj M) ≫ (pullback m).map θ ≫
        (pullbackComp m q).hom.app ((pushforward π).obj M) ≫
        (pullbackCongr hmq).hom.app ((pushforward π).obj M) =
      (pullbackCongr hma).hom.app ((pushforward π).obj M) ≫
        (pullbackComp b a).inv.app ((pushforward π).obj M) ≫
        (pullback b).map θ ≫ (pullbackComp b q).hom.app ((pushforward π).obj M) ≫
        (pullbackCongr hbq).hom.app ((pushforward π).obj M) ≫
        (pullbackComp r a).inv.app ((pushforward π).obj M) ≫
        (pullback r).map θ ≫ (pullbackComp r q).hom.app ((pushforward π).obj M) := by
  have sq : ∀ {f : V ⟶ P} {f' : W ⟶ Q} (_ : f' ≫ kP = k ≫ f),
      CommSq (f' ≫ a') k π (f ≫ a) ∧ CommSq (f' ≫ q') k π (f ≫ q) := by
    intro f f' hf
    constructor <;> constructor
    · rw [Category.assoc, cA.w, ← Category.assoc, hf, Category.assoc]
    · rw [Category.assoc, cQ.w, ← Category.assoc, hf, Category.assoc]
  have P1 := sharp_push π a q a' q' kP cA.w cQ.w ((pushforward π).obj M) θ m m' k hm
    (sq hm).1 (sq hm).2 cA cQ
  have P2 := sharp_push π a q a' q' kP cA.w cQ.w ((pushforward π).obj M) θ b b' k hb
    (sq hb).1 (sq hb).2 cA cQ
  have P3 := sharp_push π a q a' q' kP cA.w cQ.w ((pushforward π).obj M) θ r r' k hr
    (sq hr).1 (sq hr).2 cA cQ
  have N1 := sharp_naturality a' q' m' _ _ φ compat
  have N2 := sharp_naturality a' q' b' _ _ φ compat
  have N3 := sharp_naturality a' q' r' _ _ φ compat
  have C1 := congr_comp_iso π k hmq' hmq (sq hm).2 (sq hr).2 ((pushforward π).obj M)
  have C2 := congr_comp_iso π k hma' hma (sq hm).1 (sq hb).1 ((pushforward π).obj M)
  have C3 := congr_comp_iso π k hbq' hbq (sq hb).2 (sq hr).1 ((pushforward π).obj M)
  -- name the three pulled-back morphisms upstairs and downstairs
  generalize hΘ : (pullbackCompIsoOfCommSq cA).hom.app ((pushforward π).obj M) ≫
    (pullback kP).map θ ≫
    (pullbackCompIsoOfCommSq cQ).inv.app ((pushforward π).obj M) = Θ at P1 P2 P3 N1 N2 N3
  have law' : ((pullbackComp m' a').inv.app M ≫ (pullback m').map φ ≫
        (pullbackComp m' q').hom.app M) ≫ (pullbackCongr hmq').hom.app M =
      (pullbackCongr hma').hom.app M ≫
        ((pullbackComp b' a').inv.app M ≫ (pullback b').map φ ≫
          (pullbackComp b' q').hom.app M) ≫
        (pullbackCongr hbq').hom.app M ≫
        ((pullbackComp r' a').inv.app M ≫ (pullback r').map φ ≫
          (pullbackComp r' q').hom.app M) := by
    simpa only [Category.assoc] using law
  suffices h : ((pullbackComp m a).inv.app ((pushforward π).obj M) ≫ (pullback m).map θ ≫
        (pullbackComp m q).hom.app ((pushforward π).obj M)) ≫
        (pullbackCongr hmq).hom.app ((pushforward π).obj M) =
      (pullbackCongr hma).hom.app ((pushforward π).obj M) ≫
        ((pullbackComp b a).inv.app ((pushforward π).obj M) ≫ (pullback b).map θ ≫
          (pullbackComp b q).hom.app ((pushforward π).obj M)) ≫
        (pullbackCongr hbq).hom.app ((pushforward π).obj M) ≫
        ((pullbackComp r a).inv.app ((pushforward π).obj M) ≫ (pullback r).map θ ≫
          (pullbackComp r q).hom.app ((pushforward π).obj M)) by
    simpa only [Category.assoc] using h
  generalize (pullbackComp m a).inv.app ((pushforward π).obj M) ≫ (pullback m).map θ ≫
    (pullbackComp m q).hom.app ((pushforward π).obj M) = x at P1 ⊢
  generalize (pullbackComp b a).inv.app ((pushforward π).obj M) ≫ (pullback b).map θ ≫
    (pullbackComp b q).hom.app ((pushforward π).obj M) = y at P2 ⊢
  generalize (pullbackComp r a).inv.app ((pushforward π).obj M) ≫ (pullback r).map θ ≫
    (pullbackComp r q).hom.app ((pushforward π).obj M) = z at P3 ⊢
  generalize (pullbackComp m' a').inv.app ((pullback π).obj ((pushforward π).obj M)) ≫
    (pullback m').map Θ ≫
    (pullbackComp m' q').hom.app ((pullback π).obj ((pushforward π).obj M)) = X' at P1 N1
  generalize (pullbackComp b' a').inv.app ((pullback π).obj ((pushforward π).obj M)) ≫
    (pullback b').map Θ ≫
    (pullbackComp b' q').hom.app ((pullback π).obj ((pushforward π).obj M)) = Y' at P2 N2
  generalize (pullbackComp r' a').inv.app ((pullback π).obj ((pushforward π).obj M)) ≫
    (pullback r').map Θ ≫
    (pullbackComp r' q').hom.app ((pullback π).obj ((pushforward π).obj M)) = Z' at P3 N3
  generalize (pullbackComp m' a').inv.app M ≫ (pullback m').map φ ≫
    (pullbackComp m' q').hom.app M = xφ at N1 law'
  generalize (pullbackComp b' a').inv.app M ≫ (pullback b').map φ ≫
    (pullbackComp b' q').hom.app M = yφ at N2 law'
  generalize (pullbackComp r' a').inv.app M ≫ (pullback r').map φ ≫
    (pullbackComp r' q').hom.app M = zφ at N3 law'
  have e1 : (X' ≫ (pullbackCongr hmq').hom.app ((pullback π).obj ((pushforward π).obj M))) ≫
        (pullbackCompIsoOfCommSq (sq hr).2).hom.app ((pushforward π).obj M) =
      (pullbackCompIsoOfCommSq (sq hm).1).hom.app ((pushforward π).obj M) ≫
        (pullback k).map (x ≫ (pullbackCongr hmq).hom.app ((pushforward π).obj M)) := by
    rw [Category.assoc, C1, reassoc_of% P1, Functor.map_comp]
  have e2 : ((pullbackCongr hma').hom.app ((pullback π).obj ((pushforward π).obj M)) ≫ Y' ≫
        (pullbackCongr hbq').hom.app ((pullback π).obj ((pushforward π).obj M)) ≫ Z') ≫
        (pullbackCompIsoOfCommSq (sq hr).2).hom.app ((pushforward π).obj M) =
      (pullbackCompIsoOfCommSq (sq hm).1).hom.app ((pushforward π).obj M) ≫
        (pullback k).map ((pullbackCongr hma).hom.app ((pushforward π).obj M) ≫ y ≫
          (pullbackCongr hbq).hom.app ((pushforward π).obj M) ≫ z) := by
    simp only [Category.assoc, Functor.map_comp]
    rw [P3, reassoc_of% C3, reassoc_of% P2, reassoc_of% C2]
  refine eq_of_baseChange_transport H M
    ((pullbackCompIsoOfCommSq (sq hm).1).app _) e1 e2 ?_
  have n1 := (pullbackCongr hmq').hom.naturality
    ((pullbackPushforwardAdjunction π).counit.app M)
  have n2 := (pullbackCongr hma').hom.naturality
    ((pullbackPushforwardAdjunction π).counit.app M)
  have n3 := (pullbackCongr hbq').hom.naturality
    ((pullbackPushforwardAdjunction π).counit.app M)
  dsimp only [Functor.comp_obj, Functor.id_obj] at n1 n2 n3
  simp only [Category.assoc]
  rw [← n1, reassoc_of% N1, law', N3, ← reassoc_of% n3, reassoc_of% N2, ← reassoc_of% n2]

end HodgeAtoms
