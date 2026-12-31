module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Limits

import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Limits.SigmaDescent
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions
import StacksFrontier.AlgebraicGeometry.Pushout.Gluing
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.Schemes
import TauCeti.AlgebraicGeometry.Limits.Coproduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_finite_glue.pushout_base_change

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- Two points with the same image have a common preimage in any pullback square. -/
private lemma exists_point_of_isPullback' {P X Y S : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback p q f g) (x : X) (y : Y) (hxy : f x = g y) :
    ∃ z : P, p z = x ∧ q z = y := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  refine ⟨h.isoPullback.inv z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst, hz₁]
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_snd, hz₂]

/-- The finite glue quotient, by induction on the number of components, together with a
description of when two points of the components become equal in the quotient: equality
holds exactly along chains of the given pairs. -/
private lemma finiteGlueQuotient_aux (m : ℕ) :
    ∀ {S : Scheme.{u}} (X : Fin m → Scheme.{u}) (π : ∀ i, X i ⟶ S)
      {W : Type u} (src tgt : W → Fin m)
      (s : ∀ w, S ⟶ X (src w)) (t : ∀ w, S ⟶ X (tgt w))
      (hs : ∀ w, s w ≫ π (src w) = 𝟙 S) (ht : ∀ w, t w ≫ π (tgt w) = 𝟙 S)
      [∀ w, IsClosedImmersion (s w)] [∀ w, IsClosedImmersion (t w)]
      (hne : ∀ w, src w ≠ tgt w) [Finite W]
      (hdisj_src : ∀ w w' (h : src w = src w') (p p' : S), w ≠ w' →
        (eqToHom (congrArg X h)) (s w p) ≠ s w' p')
      (hdisj_tgt : ∀ w w' (h : tgt w = tgt w') (p p' : S), w ≠ w' →
        (eqToHom (congrArg X h)) (t w p) ≠ t w' p')
      (hdisj_cross : ∀ w w' (h : src w = tgt w') (p p' : S), w ≠ w' →
        (eqToHom (congrArg X h)) (s w p) ≠ t w' p')
      (hdisj_cross' : ∀ w w' (h : tgt w = src w') (p p' : S), w ≠ w' →
        (eqToHom (congrArg X h)) (t w p) ≠ s w' p'),
    ∃ (Q : Scheme.{u}) (πQ : Q ⟶ S) (ι : ∀ i, X i ⟶ Q),
      (∀ i, IsClosedImmersion (ι i)) ∧
      (∀ i, ι i ≫ πQ = π i) ∧
      (∀ w, s w ≫ ι (src w) = t w ≫ ι (tgt w)) ∧
      (∀ (Z : Scheme.{u}) (φ ψ : Q ⟶ Z), (∀ i, ι i ≫ φ = ι i ≫ ψ) → φ = ψ) ∧
      (∀ (Z : Scheme.{u}) (f : ∀ i, X i ⟶ Z),
        (∀ w, s w ≫ f (src w) = t w ≫ f (tgt w)) →
        ∃ φ : Q ⟶ Z, ∀ i, ι i ≫ φ = f i) ∧
      (∀ (T : Scheme.{u}) (g : T ⟶ S)
        (sg : ∀ w, T ⟶ pullback (π (src w)) g) (tg : ∀ w, T ⟶ pullback (π (tgt w)) g)
        (hsgf : ∀ w, sg w ≫ pullback.fst (π (src w)) g = g ≫ s w)
        (htgf : ∀ w, tg w ≫ pullback.fst (π (tgt w)) g = g ≫ t w)
        (hsg2 : ∀ w, sg w ≫ pullback.snd (π (src w)) g = 𝟙 T)
        (htg2 : ∀ w, tg w ≫ pullback.snd (π (tgt w)) g = 𝟙 T)
        (ιT : ∀ i, pullback (π i) g ⟶ pullback πQ g)
        (hιTf : ∀ i, ιT i ≫ pullback.fst πQ g = pullback.fst (π i) g ≫ ι i)
        (hιT2 : ∀ i, ιT i ≫ pullback.snd πQ g = pullback.snd (π i) g),
        (∀ (Z : Scheme.{u}) (φ ψ : pullback πQ g ⟶ Z),
          (∀ i, ιT i ≫ φ = ιT i ≫ ψ) → φ = ψ) ∧
        (∀ (Z : Scheme.{u}) (f : ∀ i, pullback (π i) g ⟶ Z),
          (∀ w, sg w ≫ f (src w) = tg w ≫ f (tgt w)) →
          ∃ φ : pullback πQ g ⟶ Z, ∀ i, ιT i ≫ φ = f i)) ∧
      (∀ i j (x : X i) (y : X j), ι i x = ι j y →
        Relation.ReflTransGen
          (fun a b : (Σ i, X i) => ∃ w p,
            (a = ⟨src w, s w p⟩ ∧ b = ⟨tgt w, t w p⟩) ∨
            (a = ⟨tgt w, t w p⟩ ∧ b = ⟨src w, s w p⟩)) ⟨i, x⟩ ⟨j, y⟩) := by
  induction m with
  | zero =>
    intro S X π W src tgt s t hs ht hsC htC hne hfinW hds hdt hdc hdc'
    refine ⟨⊥_ Scheme.{u}, initial.to S, fun i => Fin.elim0 i, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro w; exact Fin.elim0 (src w)
    · intro Z φ ψ _
      exact initial.hom_ext φ ψ
    · intro Z f _
      exact ⟨initial.to Z, fun i => Fin.elim0 i⟩
    · intro T g sg tg hsgf htgf hsg2 htg2 ιT hιTf hιT2
      haveI : IsEmpty ↥(pullback (initial.to S) g) :=
        ⟨fun x => IsEmpty.false (pullback.fst (initial.to S) g x)⟩
      have hPB : IsInitial (pullback (initial.to S) g) := isInitialOfIsEmpty
      constructor
      · intro Z φ ψ _
        exact hPB.hom_ext φ ψ
      · intro Z f _
        exact ⟨pullback.fst _ _ ≫ initial.to Z, fun i => Fin.elim0 i⟩
    · intro i; exact Fin.elim0 i
  | succ m ih =>
    intro S X π W src tgt s t hs ht hsC htC hne hfinW hds hdt hdc hdc'
    have hcastπ : ∀ {i j : Fin (m + 1)} (e : i = j), eqToHom (congrArg X e) ≫ π j = π i := by
      intro i j e; subst e; simp
    have hcastf : ∀ {Z : Scheme.{u}} {i j : Fin (m + 1)} (e : i = j) (θ : ∀ k, X k ⟶ Z),
        eqToHom (congrArg X e) ≫ θ j = θ i := by
      intro Z i j e θ; subst e; simp
    have hcast_inj : ∀ {i j l : Fin (m + 1)} (e1 : i = l) (e2 : j = l) (x : X i) (y : X j),
        (eqToHom (congrArg X e1)) x = (eqToHom (congrArg X e2)) y →
        (eqToHom (congrArg X (e1.trans e2.symm))) x = y := by
      intro i j l e1 e2 x y h
      have h2 := congrArg (⇑(eqToHom (congrArg X e2.symm))) h
      simpa [← Scheme.Hom.comp_apply, eqToHom_trans] using h2
    have hcast_heq : ∀ {ι : Type} {Y : ι → Scheme.{u}} {a b : ι} (h : a = b)
        (x : Y a) (y : Y b), HEq x y → (eqToHom (congrArg Y h)) x = y := by
      intro ι Y a b h x y hh; subst h; rw [eq_of_heq hh]; simp
    have hcast_heq2 : ∀ {i j : Fin (m + 1)} (h : i = j) (x : X i),
        HEq ((eqToHom (congrArg X h)) x) x := by
      intro i j h x; subst h; exact HEq.rfl
    have hval : ∀ (i : Fin (m + 1)), i ≠ Fin.last m → i.val < m := by
      intro i hi
      have h2 : i.val ≠ m := by
        intro hv; exact hi (Fin.ext hv)
      have h3 := i.2
      omega
    -- The old data, for indices below the last one.
    haveI : ∀ w : {w // src w ≠ Fin.last m ∧ tgt w ≠ Fin.last m},
        IsClosedImmersion (s w.1 ≫ eqToHom (congrArg X
          (Fin.castSucc_castLT (src w.1) (hval _ w.2.1)).symm)) :=
      fun w => IsClosedImmersion.comp _ _
    haveI : ∀ w : {w // src w ≠ Fin.last m ∧ tgt w ≠ Fin.last m},
        IsClosedImmersion (t w.1 ≫ eqToHom (congrArg X
          (Fin.castSucc_castLT (tgt w.1) (hval _ w.2.2)).symm)) :=
      fun w => IsClosedImmersion.comp _ _
    haveI : Finite {w // src w ≠ Fin.last m ∧ tgt w ≠ Fin.last m} := inferInstance
    obtain ⟨Qm, πQm, ιm, hιclosedm, hoverm, hidentm, huniquem, hdescm, hbcm, hchainm⟩ :=
      ih (fun i : Fin m => X (Fin.castSucc i)) (fun i => π (Fin.castSucc i))
        (fun w : {w // src w ≠ Fin.last m ∧ tgt w ≠ Fin.last m} =>
          Fin.castLT (src w.1) (hval _ w.2.1))
        (fun w => Fin.castLT (tgt w.1) (hval _ w.2.2))
        (fun w => s w.1 ≫ eqToHom (congrArg X
          (Fin.castSucc_castLT (src w.1) (hval _ w.2.1)).symm))
        (fun w => t w.1 ≫ eqToHom (congrArg X
          (Fin.castSucc_castLT (tgt w.1) (hval _ w.2.2)).symm))
        (by
          intro w
          show s w.1 ≫ eqToHom (congrArg X
              (Fin.castSucc_castLT (src w.1) (hval _ w.2.1)).symm) ≫
            π (Fin.castSucc (Fin.castLT (src w.1) (hval _ w.2.1))) = 𝟙 S
          rw [hcastπ (Fin.castSucc_castLT (src w.1) (hval _ w.2.1)).symm, hs])
        (by
          intro w
          show t w.1 ≫ eqToHom (congrArg X
              (Fin.castSucc_castLT (tgt w.1) (hval _ w.2.2)).symm) ≫
            π (Fin.castSucc (Fin.castLT (tgt w.1) (hval _ w.2.2))) = 𝟙 S
          rw [hcastπ (Fin.castSucc_castLT (tgt w.1) (hval _ w.2.2)).symm, ht])
        (by
          intro w hcon
          apply hne w.1
          have hcc : Fin.castSucc (Fin.castLT (src w.1) (hval _ w.2.1)) =
              Fin.castSucc (Fin.castLT (tgt w.1) (hval _ w.2.2)) :=
            congrArg Fin.castSucc hcon
          rwa [Fin.castSucc_castLT, Fin.castSucc_castLT] at hcc)
        (by
          intro w w' h p p' hwne heq
          simp only [Scheme.Hom.comp_apply] at heq
          rw [← Scheme.Hom.comp_apply, eqToHom_trans] at heq
          have heq2 := hcast_inj ((Fin.castSucc_castLT (src w.1) (hval _ w.2.1)).symm.trans
                (congrArg Fin.castSucc h))
              (Fin.castSucc_castLT (src w'.1) (hval _ w'.2.1)).symm (s w.1 p) (s w'.1 p') heq
          exact hds w.1 w'.1 (((Fin.castSucc_castLT (src w.1) (hval _ w.2.1)).symm.trans (congrArg Fin.castSucc h)).trans (Fin.castSucc_castLT (src w'.1) (hval _ w'.2.1))) p p' (fun hh => hwne (Subtype.ext hh)) heq2)
        (by
          intro w w' h p p' hwne heq
          simp only [Scheme.Hom.comp_apply] at heq
          rw [← Scheme.Hom.comp_apply, eqToHom_trans] at heq
          have heq2 := hcast_inj ((Fin.castSucc_castLT (tgt w.1) (hval _ w.2.2)).symm.trans
                (congrArg Fin.castSucc h))
              (Fin.castSucc_castLT (tgt w'.1) (hval _ w'.2.2)).symm (t w.1 p) (t w'.1 p') heq
          exact hdt w.1 w'.1 (((Fin.castSucc_castLT (tgt w.1) (hval _ w.2.2)).symm.trans (congrArg Fin.castSucc h)).trans (Fin.castSucc_castLT (tgt w'.1) (hval _ w'.2.2))) p p' (fun hh => hwne (Subtype.ext hh)) heq2)
        (by
          intro w w' h p p' hwne heq
          simp only [Scheme.Hom.comp_apply] at heq
          rw [← Scheme.Hom.comp_apply, eqToHom_trans] at heq
          have heq2 := hcast_inj ((Fin.castSucc_castLT (src w.1) (hval _ w.2.1)).symm.trans
                (congrArg Fin.castSucc h))
              (Fin.castSucc_castLT (tgt w'.1) (hval _ w'.2.2)).symm (s w.1 p) (t w'.1 p') heq
          exact hdc w.1 w'.1 (((Fin.castSucc_castLT (src w.1) (hval _ w.2.1)).symm.trans (congrArg Fin.castSucc h)).trans (Fin.castSucc_castLT (tgt w'.1) (hval _ w'.2.2))) p p' (fun hh => hwne (Subtype.ext hh)) heq2)
        (by
          intro w w' h p p' hwne heq
          simp only [Scheme.Hom.comp_apply] at heq
          rw [← Scheme.Hom.comp_apply, eqToHom_trans] at heq
          have heq2 := hcast_inj ((Fin.castSucc_castLT (tgt w.1) (hval _ w.2.2)).symm.trans
                (congrArg Fin.castSucc h))
              (Fin.castSucc_castLT (src w'.1) (hval _ w'.2.1)).symm (t w.1 p) (s w'.1 p') heq
          exact hdc' w.1 w'.1 (((Fin.castSucc_castLT (tgt w.1) (hval _ w.2.2)).symm.trans (congrArg Fin.castSucc h)).trans (Fin.castSucc_castLT (src w'.1) (hval _ w'.2.1))) p p' (fun hh => hwne (Subtype.ext hh)) heq2)
    -- Cross pairs between the old components and the last one.
    set Wc : Type u := {w // src w = Fin.last m ∨ tgt w = Fin.last m} with hWc
    set lastSec : ∀ w : Wc, S ⟶ X (Fin.last m) := fun w =>
      if h : src w.1 = Fin.last m then s w.1 ≫ eqToHom (congrArg X h)
      else t w.1 ≫ eqToHom (congrArg X (w.2.resolve_left h)) with hlastSec
    set oldIdx : Wc → Fin m := fun w =>
      if h : src w.1 = Fin.last m then
        Fin.castLT (tgt w.1) (hval _ (fun ht => hne w.1 (h.trans ht.symm)))
      else Fin.castLT (src w.1) (hval _ h) with holdIdx
    set oldSecQ : ∀ w : Wc, S ⟶ Qm := fun w =>
      if h : src w.1 = Fin.last m then
        t w.1 ≫ eqToHom (congrArg X (Fin.castSucc_castLT (tgt w.1)
          (hval _ (fun ht => hne w.1 (h.trans ht.symm)))).symm) ≫
          ιm (Fin.castLT (tgt w.1) (hval _ (fun ht => hne w.1 (h.trans ht.symm))))
      else
        s w.1 ≫ eqToHom (congrArg X (Fin.castSucc_castLT (src w.1)
            (hval _ h)).symm) ≫
          ιm (Fin.castLT (src w.1) (hval _ h)) with holdSecQ
    have hlastSec_src : ∀ (w : Wc) (h : src w.1 = Fin.last m),
        lastSec w = s w.1 ≫ eqToHom (congrArg X h) := by
      intro w h; simp only [hlastSec, dif_pos h]
    have hlastSec_tgt : ∀ (w : Wc) (h : src w.1 ≠ Fin.last m),
        lastSec w = t w.1 ≫ eqToHom (congrArg X (w.2.resolve_left h)) := by
      intro w h; simp only [hlastSec, dif_neg h]
    have holdIdx_src : ∀ (w : Wc) (h : src w.1 = Fin.last m),
        oldIdx w = Fin.castLT (tgt w.1) (hval _ (fun ht => hne w.1 (h.trans ht.symm))) := by
      intro w h; simp only [holdIdx, dif_pos h]
    have holdIdx_tgt : ∀ (w : Wc) (h : src w.1 ≠ Fin.last m),
        oldIdx w = Fin.castLT (src w.1) (hval _ h) := by
      intro w h; simp only [holdIdx, dif_neg h]
    have holdSecQ_src : ∀ (w : Wc) (h : src w.1 = Fin.last m),
        oldSecQ w = t w.1 ≫ eqToHom (congrArg X (Fin.castSucc_castLT (tgt w.1)
            (hval _ (fun ht => hne w.1 (h.trans ht.symm)))).symm) ≫
          ιm (Fin.castLT (tgt w.1) (hval _ (fun ht => hne w.1 (h.trans ht.symm)))) := by
      intro w h; simp only [holdSecQ, dif_pos h]
    have holdSecQ_tgt : ∀ (w : Wc) (h : src w.1 ≠ Fin.last m),
        oldSecQ w = s w.1 ≫ eqToHom (congrArg X
            (Fin.castSucc_castLT (src w.1) (hval _ h)).symm) ≫
          ιm (Fin.castLT (src w.1) (hval _ h)) := by
      intro w h; simp only [holdSecQ, dif_neg h]
    haveI : ∀ w : Wc, IsClosedImmersion (lastSec w) := by
      intro w
      by_cases h : src w.1 = Fin.last m
      · rw [hlastSec_src w h]; infer_instance
      · rw [hlastSec_tgt w h]; infer_instance
    haveI : ∀ i, IsClosedImmersion (ιm i) := hιclosedm
    haveI : ∀ w : Wc, IsClosedImmersion (oldSecQ w) := by
      intro w
      by_cases h : src w.1 = Fin.last m
      · rw [holdSecQ_src w h]; infer_instance
      · rw [holdSecQ_tgt w h]; infer_instance
    haveI : Finite Wc := inferInstance
    set Sco : Scheme.{u} := ∐ (fun _ : Wc => S) with hSco
    set α : Sco ⟶ X (Fin.last m) := Sigma.desc lastSec with hα
    set β : Sco ⟶ Qm := Sigma.desc oldSecQ with hβ
    set πA : Sco ⟶ S := Sigma.desc (fun _ : Wc => 𝟙 S) with hπA
    have hαπ : α ≫ π (Fin.last m) = πA := by
      apply Sigma.hom_ext
      intro w
      simp only [hα, hπA, ← Category.assoc, Sigma.ι_desc]
      by_cases h : src w.1 = Fin.last m
      · rw [hlastSec_src w h, Category.assoc, hcastπ h, hs]
      · rw [hlastSec_tgt w h, Category.assoc, hcastπ (w.2.resolve_left h), ht]
    have hβπ : β ≫ πQm = πA := by
      apply Sigma.hom_ext
      intro w
      simp only [hβ, hπA, ← Category.assoc, Sigma.ι_desc]
      by_cases h : src w.1 = Fin.last m
      · rw [holdSecQ_src w h]
        simp only [Category.assoc]
        rw [hoverm, hcastπ (Fin.castSucc_castLT (tgt w.1)
          (hval _ (fun ht => hne w.1 (h.trans ht.symm)))).symm, ht]
      · rw [holdSecQ_tgt w h]
        simp only [Category.assoc]
        rw [hoverm, hcastπ (Fin.castSucc_castLT (src w.1) (hval _ h)).symm, hs]
    have hαclosed : IsClosedImmersion α := by
      rw [hα]
      apply AlgebraicGeometry.isClosedImmersion_sigmaDesc
      · intro w w' hww'
        show Disjoint (Set.range (lastSec w)) (Set.range (lastSec w'))
        rw [Set.disjoint_left]
        rintro pt ⟨p, rfl⟩ ⟨p', hp'⟩
        by_cases hw : src w.1 = Fin.last m <;> by_cases hw' : src w'.1 = Fin.last m
        · rw [hlastSec_src w hw, hlastSec_src w' hw'] at hp'
          simp only [Scheme.Hom.comp_apply] at hp'
          have heq2 := hcast_inj hw' hw (s w'.1 p') (s w.1 p) hp'
          exact hds w'.1 w.1 (hw'.trans hw.symm) p' p (fun hh => hww' (Subtype.ext hh.symm)) heq2
        · rw [hlastSec_src w hw, hlastSec_tgt w' hw'] at hp'
          simp only [Scheme.Hom.comp_apply] at hp'
          have heq2 := hcast_inj (w'.2.resolve_left hw') hw (t w'.1 p') (s w.1 p) hp'
          exact hdc' w'.1 w.1 ((w'.2.resolve_left hw').trans hw.symm) p' p (fun hh => hww' (Subtype.ext hh.symm)) heq2
        · rw [hlastSec_tgt w hw, hlastSec_src w' hw'] at hp'
          simp only [Scheme.Hom.comp_apply] at hp'
          have heq2 := hcast_inj (w.2.resolve_left hw) hw' (t w.1 p) (s w'.1 p') hp'.symm
          exact hdc' w.1 w'.1 ((w.2.resolve_left hw).trans hw'.symm) p p'
            (fun hh => hww' (Subtype.ext hh)) heq2
        · rw [hlastSec_tgt w hw, hlastSec_tgt w' hw'] at hp'
          simp only [Scheme.Hom.comp_apply] at hp'
          have heq2 := hcast_inj (w'.2.resolve_left hw') (w.2.resolve_left hw)
            (t w'.1 p') (t w.1 p) hp'
          exact hdt w'.1 w.1 ((w'.2.resolve_left hw').trans (w.2.resolve_left hw).symm) p' p (fun hh => hww' (Subtype.ext hh.symm)) heq2
      · exact locallyFinite_of_finite _
    have hβclosed : IsClosedImmersion β := by
      rw [hβ]
      apply AlgebraicGeometry.isClosedImmersion_sigmaDesc
      · intro w w' hww'
        show Disjoint (Set.range (oldSecQ w)) (Set.range (oldSecQ w'))
        rw [Set.disjoint_left]
        rintro pt ⟨p, rfl⟩ ⟨p', hp'⟩
        by_cases hw : src w.1 = Fin.last m <;> by_cases hw' : src w'.1 = Fin.last m
        · have hyw : oldSecQ w p = ιm (Fin.castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))) (((eqToHom (congrArg X (Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm)) (t w.1 p))) := by
            rw [holdSecQ_src w hw]; rfl
          have hyw' : oldSecQ w' p' = ιm (Fin.castLT (tgt w'.1) (hval _ (fun ht => hne w'.1 (hw'.trans ht.symm)))) (((eqToHom (congrArg X (Fin.castSucc_castLT (tgt w'.1) (hval _ (fun ht => hne w'.1 (hw'.trans ht.symm)))).symm)) (t w'.1 p'))) := by
            rw [holdSecQ_src w' hw']; rfl
          have hp'' : ιm (Fin.castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))) (((eqToHom (congrArg X (Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm)) (t w.1 p))) = ιm (Fin.castLT (tgt w'.1) (hval _ (fun ht => hne w'.1 (hw'.trans ht.symm)))) (((eqToHom (congrArg X (Fin.castSucc_castLT (tgt w'.1) (hval _ (fun ht => hne w'.1 (hw'.trans ht.symm)))).symm)) (t w'.1 p'))) := by
            rw [← hyw, ← hyw']; exact hp'.symm
          have hchain := hchainm _ _ _ _ hp''
          rcases hchain.cases_head with hEq | ⟨c, hstep, -⟩
          · obtain ⟨hidx, hheq⟩ := Sigma.mk.inj_iff.mp hEq
            have hcast := hcast_heq (Y := fun i : Fin m => X (Fin.castSucc i)) hidx _ _ hheq
            have hcast2 : (eqToHom (congrArg X ((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)))) (t w.1 p) =
                (eqToHom (congrArg X (Fin.castSucc_castLT (tgt w'.1) (hval _ (fun ht => hne w'.1 (hw'.trans ht.symm)))).symm)) (t w'.1 p') := by
              have hcc := hcast
              conv at hcc => lhs; rw [← Scheme.Hom.comp_apply, eqToHom_trans]
              exact hcc
            have heq2 := hcast_inj ((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)) (Fin.castSucc_castLT (tgt w'.1) (hval _ (fun ht => hne w'.1 (hw'.trans ht.symm)))).symm (t w.1 p) (t w'.1 p') hcast2
            exact hdt w.1 w'.1 (((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)).trans (Fin.castSucc_castLT (tgt w'.1) (hval _ (fun ht => hne w'.1 (hw'.trans ht.symm))))) p p' (fun hh => hww' (Subtype.ext hh)) heq2
          · obtain ⟨u, q, h1 | h1⟩ := hstep
            · obtain ⟨hidx, hheq⟩ := Sigma.mk.inj_iff.mp h1.1
              have hcast := hcast_heq (Y := fun i : Fin m => X (Fin.castSucc i)) hidx _
                ((s u.1 ≫ eqToHom (congrArg X (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm)) q) hheq
              have hcast2 : (eqToHom (congrArg X ((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)))) (t w.1 p) =
                  (eqToHom (congrArg X (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm)) (s u.1 q) := by
                have hcc := hcast
                simp only [Scheme.Hom.comp_apply] at hcc
                conv at hcc => lhs; rw [← Scheme.Hom.comp_apply, eqToHom_trans]
                exact hcc
              have heq2 := hcast_inj ((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)) (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm (t w.1 p) (s u.1 q) hcast2
              have hne1 : w.1 ≠ u.1 := fun hh => u.2.1 (hh ▸ hw)
              exact hdc' w.1 u.1 (((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)).trans (Fin.castSucc_castLT (src u.1) (hval _ u.2.1))) p q hne1 heq2
            · obtain ⟨hidx, hheq⟩ := Sigma.mk.inj_iff.mp h1.1
              have hcast := hcast_heq (Y := fun i : Fin m => X (Fin.castSucc i)) hidx _
                ((t u.1 ≫ eqToHom (congrArg X (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm)) q) hheq
              have hcast2 : (eqToHom (congrArg X ((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)))) (t w.1 p) =
                  (eqToHom (congrArg X (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm)) (t u.1 q) := by
                have hcc := hcast
                simp only [Scheme.Hom.comp_apply] at hcc
                conv at hcc => lhs; rw [← Scheme.Hom.comp_apply, eqToHom_trans]
                exact hcc
              have heq2 := hcast_inj ((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)) (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm (t w.1 p) (t u.1 q) hcast2
              have hne1 : w.1 ≠ u.1 := fun hh => u.2.1 (hh ▸ hw)
              exact hdt w.1 u.1 (((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)).trans (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2))) p q hne1 heq2
        · have hyw : oldSecQ w p = ιm (Fin.castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))) (((eqToHom (congrArg X (Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm)) (t w.1 p))) := by
            rw [holdSecQ_src w hw]; rfl
          have hyw' : oldSecQ w' p' = ιm (Fin.castLT (src w'.1) (hval _ hw')) (((eqToHom (congrArg X (Fin.castSucc_castLT (src w'.1) (hval _ hw')).symm)) (s w'.1 p'))) := by
            rw [holdSecQ_tgt w' hw']; rfl
          have hp'' : ιm (Fin.castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))) (((eqToHom (congrArg X (Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm)) (t w.1 p))) = ιm (Fin.castLT (src w'.1) (hval _ hw')) (((eqToHom (congrArg X (Fin.castSucc_castLT (src w'.1) (hval _ hw')).symm)) (s w'.1 p'))) := by
            rw [← hyw, ← hyw']; exact hp'.symm
          have hchain := hchainm _ _ _ _ hp''
          rcases hchain.cases_head with hEq | ⟨c, hstep, -⟩
          · obtain ⟨hidx, hheq⟩ := Sigma.mk.inj_iff.mp hEq
            have hcast := hcast_heq (Y := fun i : Fin m => X (Fin.castSucc i)) hidx _ _ hheq
            have hcast2 : (eqToHom (congrArg X ((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)))) (t w.1 p) =
                (eqToHom (congrArg X (Fin.castSucc_castLT (src w'.1) (hval _ hw')).symm)) (s w'.1 p') := by
              have hcc := hcast
              conv at hcc => lhs; rw [← Scheme.Hom.comp_apply, eqToHom_trans]
              exact hcc
            have heq2 := hcast_inj ((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)) (Fin.castSucc_castLT (src w'.1) (hval _ hw')).symm (t w.1 p) (s w'.1 p') hcast2
            exact hdc' w.1 w'.1 (((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)).trans (Fin.castSucc_castLT (src w'.1) (hval _ hw'))) p p' (fun hh => hww' (Subtype.ext hh)) heq2
          · obtain ⟨u, q, h1 | h1⟩ := hstep
            · obtain ⟨hidx, hheq⟩ := Sigma.mk.inj_iff.mp h1.1
              have hcast := hcast_heq (Y := fun i : Fin m => X (Fin.castSucc i)) hidx _
                ((s u.1 ≫ eqToHom (congrArg X (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm)) q) hheq
              have hcast2 : (eqToHom (congrArg X ((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)))) (t w.1 p) =
                  (eqToHom (congrArg X (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm)) (s u.1 q) := by
                have hcc := hcast
                simp only [Scheme.Hom.comp_apply] at hcc
                conv at hcc => lhs; rw [← Scheme.Hom.comp_apply, eqToHom_trans]
                exact hcc
              have heq2 := hcast_inj ((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)) (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm (t w.1 p) (s u.1 q) hcast2
              have hne1 : w.1 ≠ u.1 := fun hh => u.2.1 (hh ▸ hw)
              exact hdc' w.1 u.1 (((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)).trans (Fin.castSucc_castLT (src u.1) (hval _ u.2.1))) p q hne1 heq2
            · obtain ⟨hidx, hheq⟩ := Sigma.mk.inj_iff.mp h1.1
              have hcast := hcast_heq (Y := fun i : Fin m => X (Fin.castSucc i)) hidx _
                ((t u.1 ≫ eqToHom (congrArg X (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm)) q) hheq
              have hcast2 : (eqToHom (congrArg X ((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)))) (t w.1 p) =
                  (eqToHom (congrArg X (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm)) (t u.1 q) := by
                have hcc := hcast
                simp only [Scheme.Hom.comp_apply] at hcc
                conv at hcc => lhs; rw [← Scheme.Hom.comp_apply, eqToHom_trans]
                exact hcc
              have heq2 := hcast_inj ((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)) (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm (t w.1 p) (t u.1 q) hcast2
              have hne1 : w.1 ≠ u.1 := fun hh => u.2.1 (hh ▸ hw)
              exact hdt w.1 u.1 (((Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm.trans (congrArg Fin.castSucc hidx)).trans (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2))) p q hne1 heq2
        · have hyw : oldSecQ w p = ιm (Fin.castLT (src w.1) (hval _ hw)) (((eqToHom (congrArg X (Fin.castSucc_castLT (src w.1) (hval _ hw)).symm)) (s w.1 p))) := by
            rw [holdSecQ_tgt w hw]; rfl
          have hyw' : oldSecQ w' p' = ιm (Fin.castLT (tgt w'.1) (hval _ (fun ht => hne w'.1 (hw'.trans ht.symm)))) (((eqToHom (congrArg X (Fin.castSucc_castLT (tgt w'.1) (hval _ (fun ht => hne w'.1 (hw'.trans ht.symm)))).symm)) (t w'.1 p'))) := by
            rw [holdSecQ_src w' hw']; rfl
          have hp'' : ιm (Fin.castLT (src w.1) (hval _ hw)) (((eqToHom (congrArg X (Fin.castSucc_castLT (src w.1) (hval _ hw)).symm)) (s w.1 p))) = ιm (Fin.castLT (tgt w'.1) (hval _ (fun ht => hne w'.1 (hw'.trans ht.symm)))) (((eqToHom (congrArg X (Fin.castSucc_castLT (tgt w'.1) (hval _ (fun ht => hne w'.1 (hw'.trans ht.symm)))).symm)) (t w'.1 p'))) := by
            rw [← hyw, ← hyw']; exact hp'.symm
          have hchain := hchainm _ _ _ _ hp''
          rcases hchain.cases_head with hEq | ⟨c, hstep, -⟩
          · obtain ⟨hidx, hheq⟩ := Sigma.mk.inj_iff.mp hEq
            have hcast := hcast_heq (Y := fun i : Fin m => X (Fin.castSucc i)) hidx _ _ hheq
            have hcast2 : (eqToHom (congrArg X ((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)))) (s w.1 p) =
                (eqToHom (congrArg X (Fin.castSucc_castLT (tgt w'.1) (hval _ (fun ht => hne w'.1 (hw'.trans ht.symm)))).symm)) (t w'.1 p') := by
              have hcc := hcast
              conv at hcc => lhs; rw [← Scheme.Hom.comp_apply, eqToHom_trans]
              exact hcc
            have heq2 := hcast_inj ((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)) (Fin.castSucc_castLT (tgt w'.1) (hval _ (fun ht => hne w'.1 (hw'.trans ht.symm)))).symm (s w.1 p) (t w'.1 p') hcast2
            exact hdc w.1 w'.1 (((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)).trans (Fin.castSucc_castLT (tgt w'.1) (hval _ (fun ht => hne w'.1 (hw'.trans ht.symm))))) p p' (fun hh => hww' (Subtype.ext hh)) heq2
          · obtain ⟨u, q, h1 | h1⟩ := hstep
            · obtain ⟨hidx, hheq⟩ := Sigma.mk.inj_iff.mp h1.1
              have hcast := hcast_heq (Y := fun i : Fin m => X (Fin.castSucc i)) hidx _
                ((s u.1 ≫ eqToHom (congrArg X (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm)) q) hheq
              have hcast2 : (eqToHom (congrArg X ((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)))) (s w.1 p) =
                  (eqToHom (congrArg X (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm)) (s u.1 q) := by
                have hcc := hcast
                simp only [Scheme.Hom.comp_apply] at hcc
                conv at hcc => lhs; rw [← Scheme.Hom.comp_apply, eqToHom_trans]
                exact hcc
              have heq2 := hcast_inj ((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)) (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm (s w.1 p) (s u.1 q) hcast2
              have hne1 : w.1 ≠ u.1 := fun hh => u.2.2 (hh ▸ (w.2.resolve_left hw))
              exact hds w.1 u.1 (((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)).trans (Fin.castSucc_castLT (src u.1) (hval _ u.2.1))) p q hne1 heq2
            · obtain ⟨hidx, hheq⟩ := Sigma.mk.inj_iff.mp h1.1
              have hcast := hcast_heq (Y := fun i : Fin m => X (Fin.castSucc i)) hidx _
                ((t u.1 ≫ eqToHom (congrArg X (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm)) q) hheq
              have hcast2 : (eqToHom (congrArg X ((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)))) (s w.1 p) =
                  (eqToHom (congrArg X (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm)) (t u.1 q) := by
                have hcc := hcast
                simp only [Scheme.Hom.comp_apply] at hcc
                conv at hcc => lhs; rw [← Scheme.Hom.comp_apply, eqToHom_trans]
                exact hcc
              have heq2 := hcast_inj ((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)) (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm (s w.1 p) (t u.1 q) hcast2
              have hne1 : w.1 ≠ u.1 := fun hh => u.2.2 (hh ▸ (w.2.resolve_left hw))
              exact hdc w.1 u.1 (((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)).trans (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2))) p q hne1 heq2
        · have hyw : oldSecQ w p = ιm (Fin.castLT (src w.1) (hval _ hw)) (((eqToHom (congrArg X (Fin.castSucc_castLT (src w.1) (hval _ hw)).symm)) (s w.1 p))) := by
            rw [holdSecQ_tgt w hw]; rfl
          have hyw' : oldSecQ w' p' = ιm (Fin.castLT (src w'.1) (hval _ hw')) (((eqToHom (congrArg X (Fin.castSucc_castLT (src w'.1) (hval _ hw')).symm)) (s w'.1 p'))) := by
            rw [holdSecQ_tgt w' hw']; rfl
          have hp'' : ιm (Fin.castLT (src w.1) (hval _ hw)) (((eqToHom (congrArg X (Fin.castSucc_castLT (src w.1) (hval _ hw)).symm)) (s w.1 p))) = ιm (Fin.castLT (src w'.1) (hval _ hw')) (((eqToHom (congrArg X (Fin.castSucc_castLT (src w'.1) (hval _ hw')).symm)) (s w'.1 p'))) := by
            rw [← hyw, ← hyw']; exact hp'.symm
          have hchain := hchainm _ _ _ _ hp''
          rcases hchain.cases_head with hEq | ⟨c, hstep, -⟩
          · obtain ⟨hidx, hheq⟩ := Sigma.mk.inj_iff.mp hEq
            have hcast := hcast_heq (Y := fun i : Fin m => X (Fin.castSucc i)) hidx _ _ hheq
            have hcast2 : (eqToHom (congrArg X ((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)))) (s w.1 p) =
                (eqToHom (congrArg X (Fin.castSucc_castLT (src w'.1) (hval _ hw')).symm)) (s w'.1 p') := by
              have hcc := hcast
              conv at hcc => lhs; rw [← Scheme.Hom.comp_apply, eqToHom_trans]
              exact hcc
            have heq2 := hcast_inj ((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)) (Fin.castSucc_castLT (src w'.1) (hval _ hw')).symm (s w.1 p) (s w'.1 p') hcast2
            exact hds w.1 w'.1 (((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)).trans (Fin.castSucc_castLT (src w'.1) (hval _ hw'))) p p' (fun hh => hww' (Subtype.ext hh)) heq2
          · obtain ⟨u, q, h1 | h1⟩ := hstep
            · obtain ⟨hidx, hheq⟩ := Sigma.mk.inj_iff.mp h1.1
              have hcast := hcast_heq (Y := fun i : Fin m => X (Fin.castSucc i)) hidx _
                ((s u.1 ≫ eqToHom (congrArg X (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm)) q) hheq
              have hcast2 : (eqToHom (congrArg X ((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)))) (s w.1 p) =
                  (eqToHom (congrArg X (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm)) (s u.1 q) := by
                have hcc := hcast
                simp only [Scheme.Hom.comp_apply] at hcc
                conv at hcc => lhs; rw [← Scheme.Hom.comp_apply, eqToHom_trans]
                exact hcc
              have heq2 := hcast_inj ((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)) (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm (s w.1 p) (s u.1 q) hcast2
              have hne1 : w.1 ≠ u.1 := fun hh => u.2.2 (hh ▸ (w.2.resolve_left hw))
              exact hds w.1 u.1 (((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)).trans (Fin.castSucc_castLT (src u.1) (hval _ u.2.1))) p q hne1 heq2
            · obtain ⟨hidx, hheq⟩ := Sigma.mk.inj_iff.mp h1.1
              have hcast := hcast_heq (Y := fun i : Fin m => X (Fin.castSucc i)) hidx _
                ((t u.1 ≫ eqToHom (congrArg X (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm)) q) hheq
              have hcast2 : (eqToHom (congrArg X ((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)))) (s w.1 p) =
                  (eqToHom (congrArg X (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm)) (t u.1 q) := by
                have hcc := hcast
                simp only [Scheme.Hom.comp_apply] at hcc
                conv at hcc => lhs; rw [← Scheme.Hom.comp_apply, eqToHom_trans]
                exact hcc
              have heq2 := hcast_inj ((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)) (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm (s w.1 p) (t u.1 q) hcast2
              have hne1 : w.1 ≠ u.1 := fun hh => u.2.2 (hh ▸ (w.2.resolve_left hw))
              exact hdc w.1 u.1 (((Fin.castSucc_castLT (src w.1) (hval _ hw)).symm.trans (congrArg Fin.castSucc hidx)).trans (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2))) p q hne1 heq2
      · exact locallyFinite_of_finite _
    haveI : IsClosedImmersion β := hβclosed
    haveI : IsClosedImmersion α := hαclosed
    set Q' : Scheme.{u} := pushout β α with hQ'
    set aQ : Qm ⟶ Q' := pushout.inl β α with haQ
    set aL : X (Fin.last m) ⟶ Q' := pushout.inr β α with haL
    set πQ' : Q' ⟶ S := pushout.desc πQm (π (Fin.last m)) (by rw [hβπ, hαπ]) with hπQ'
    set ι' : ∀ i, X i ⟶ Q' := fun i => Fin.lastCases aL (fun i => ιm i ≫ aQ) i with hι'
    have hι'last : ι' (Fin.last m) = aL := by simp [hι']
    have hι'cast : ∀ i : Fin m, ι' (Fin.castSucc i) = ιm i ≫ aQ := by
      intro i; simp [hι']
    have hcastι : ∀ {i j : Fin (m + 1)} (e : i = j), eqToHom (congrArg X e) ≫ ι' j = ι' i := by
      intro i j e; subst e; simp
    refine ⟨Q', πQ', ι', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [hι'last, haL]; infer_instance
      · intro i; rw [hι'cast, haQ]; infer_instance
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [hι'last, haL]; simp [hπQ']
      · intro i
        rw [hι'cast, Category.assoc, haQ]
        simp only [hπQ', pushout.inl_desc]
        exact hoverm i
    · intro w
      by_cases hsrc : src w = Fin.last m
      · have htgt : tgt w ≠ Fin.last m := fun ht => hne w (hsrc.trans ht.symm)
        set u : Wc := ⟨w, Or.inl hsrc⟩ with hu
        calc s w ≫ ι' (src w) = s w ≫ eqToHom (congrArg X hsrc) ≫ aL := by
              rw [← hcastι hsrc, hι'last]
          _ = lastSec u ≫ aL := by rw [hlastSec_src u hsrc, Category.assoc]
          _ = (Sigma.ι (fun _ : Wc => S) u) ≫ α ≫ aL := by
              rw [hα, ← Category.assoc, Sigma.ι_desc]
          _ = (Sigma.ι (fun _ : Wc => S) u) ≫ β ≫ aQ := by
              rw [haL, haQ, ← pushout.condition]
          _ = oldSecQ u ≫ aQ := by rw [hβ, ← Category.assoc, Sigma.ι_desc]
          _ = t w ≫ ι' (tgt w) := by
              rw [holdSecQ_src u hsrc]
              show t w ≫ eqToHom (congrArg X (Fin.castSucc_castLT (tgt w)
                  (hval _ htgt)).symm) ≫ ιm (Fin.castLT (tgt w) (hval _ htgt)) ≫ aQ =
                t w ≫ ι' (tgt w)
              rw [← hι'cast, hcastι (Fin.castSucc_castLT (tgt w) (hval _ htgt)).symm]
      · by_cases htgt : tgt w = Fin.last m
        · have hsrc' : src w ≠ Fin.last m := hsrc
          set u : Wc := ⟨w, Or.inr htgt⟩ with hu
          calc s w ≫ ι' (src w) = oldSecQ u ≫ aQ := by
                rw [holdSecQ_tgt u hsrc]
                show s w ≫ ι' (src w) = (s w ≫ eqToHom (congrArg X
                    (Fin.castSucc_castLT (src w) (hval _ hsrc')).symm) ≫
                    ιm (Fin.castLT (src w) (hval _ hsrc'))) ≫ aQ
                rw [Category.assoc, Category.assoc, ← hι'cast,
                  hcastι (Fin.castSucc_castLT (src w) (hval _ hsrc')).symm]
            _ = (Sigma.ι (fun _ : Wc => S) u) ≫ β ≫ aQ := by
                rw [hβ, ← Category.assoc, Sigma.ι_desc]
            _ = (Sigma.ι (fun _ : Wc => S) u) ≫ α ≫ aL := by
                rw [haL, haQ, pushout.condition]
            _ = lastSec u ≫ aL := by rw [hα, ← Category.assoc, Sigma.ι_desc]
            _ = t w ≫ ι' (tgt w) := by
                rw [hlastSec_tgt u hsrc, Category.assoc, ← hcastι htgt, hι'last]
        · set uo : {w // src w ≠ Fin.last m ∧ tgt w ≠ Fin.last m} := ⟨w, hsrc, htgt⟩ with huo
          calc s w ≫ ι' (src w) =
                (s uo.1 ≫ eqToHom (congrArg X
                  (Fin.castSucc_castLT (src w) (hval _ hsrc)).symm)) ≫
                  ιm (Fin.castLT (src w) (hval _ hsrc)) ≫ aQ := by
                rw [← hcastι (Fin.castSucc_castLT (src w) (hval _ hsrc)).symm, hι'cast,
                  Category.assoc]
            _ = (t uo.1 ≫ eqToHom (congrArg X
                  (Fin.castSucc_castLT (tgt w) (hval _ htgt)).symm)) ≫
                  ιm (Fin.castLT (tgt w) (hval _ htgt)) ≫ aQ := by
                rw [← Category.assoc, ← Category.assoc, hidentm uo, Category.assoc,
                  Category.assoc]
            _ = t w ≫ ι' (tgt w) := by
                rw [← hι'cast, Category.assoc,
                  hcastι (Fin.castSucc_castLT (tgt w) (hval _ htgt)).symm]
    · intro Z φ ψ hφψ
      apply pushout.hom_ext
      · apply huniquem
        intro i
        rw [← Category.assoc, ← Category.assoc, ← hι'cast]
        exact hφψ (Fin.castSucc i)
      · show aL ≫ φ = aL ≫ ψ
        rw [← hι'last]
        exact hφψ _
    · intro Z f hagree
      obtain ⟨φm, hφm⟩ := hdescm Z (fun i => f (Fin.castSucc i)) (by
        intro u
        show (s u.1 ≫ eqToHom (congrArg X
            (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm)) ≫
            f (Fin.castSucc (Fin.castLT (src u.1) (hval _ u.2.1))) =
          (t u.1 ≫ eqToHom (congrArg X
            (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm)) ≫
            f (Fin.castSucc (Fin.castLT (tgt u.1) (hval _ u.2.2)))
        rw [Category.assoc, Category.assoc,
          hcastf (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm,
          hcastf (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm]
        exact hagree u.1)
      refine ⟨pushout.desc φm (f (Fin.last m)) ?_, ?_⟩
      · apply Sigma.hom_ext
        intro w
        simp only [hα, hβ, ← Category.assoc, Sigma.ι_desc]
        by_cases h : src w.1 = Fin.last m
        · rw [holdSecQ_src w h, hlastSec_src w h]
          simp only [Category.assoc]
          rw [hφm, hcastf (Fin.castSucc_castLT (tgt w.1)
              (hval _ (fun ht => hne w.1 (h.trans ht.symm)))).symm,
            hcastf h, hagree w.1]
        · rw [holdSecQ_tgt w h, hlastSec_tgt w h]
          simp only [Category.assoc]
          rw [hφm, hcastf (Fin.castSucc_castLT (src w.1) (hval _ h)).symm,
            hcastf (w.2.resolve_left h)]
          exact hagree w.1
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [hι'last, haL]
        · intro i
          simp only [hι'cast, Category.assoc]
          rw [haQ, pushout.inl_desc]
          exact hφm i
    · intro T g sg tg hsgf htgf hsg2 htg2 ιT hιTf hιT2
      have hoverlast : aL ≫ πQ' = π (Fin.last m) := by simp [haL, hπQ']
      have hoverQ : aQ ≫ πQ' = πQm := by simp [haQ, hπQ']
      set αT : pullback πA g ⟶ pullback (π (Fin.last m)) g :=
        pullback.map πA g (π (Fin.last m)) g α (𝟙 T) (𝟙 S) (by simp [hαπ]) (by simp) with hαTdef
      set βT : pullback πA g ⟶ pullback πQm g :=
        pullback.map πA g πQm g β (𝟙 T) (𝟙 S) (by simp [hβπ]) (by simp) with hβTdef
      set lamL : pullback (π (Fin.last m)) g ⟶ pullback πQ' g :=
        pullback.map (π (Fin.last m)) g πQ' g aL (𝟙 T) (𝟙 S) (by simp [hoverlast]) (by simp)
        with hlamLdef
      set lamQ : pullback πQm g ⟶ pullback πQ' g :=
        pullback.map πQm g πQ' g aQ (𝟙 T) (𝟙 S) (by simp [hoverQ]) (by simp) with hlamQdef
      have hZπ : β ≫ aQ ≫ πQ' = πA := by rw [hoverQ, hβπ]
      haveI : Flat πA := by rw [hπA]; infer_instance
      haveI : Flat (β ≫ aQ ≫ πQ') := by rw [hZπ]; infer_instance
      have hpo : IsPushout βT αT lamQ lamL := by
        refine isPushout_baseChange_of_flat (i := β) (j := α) (a := aQ) (b := aL)
          (IsPushout.of_hasPushout β α) πQ' g
          (zf := pullback.fst πA g) (zs := pullback.snd πA g) ?_
          (xf := pullback.fst πQm g) (xs := pullback.snd πQm g) ?_
          (yf := pullback.fst (π (Fin.last m)) g) (ys := pullback.snd (π (Fin.last m)) g) ?_
          (pf := pullback.fst πQ' g) (ps := pullback.snd πQ' g) (IsPullback.of_hasPullback _ _)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hZπ]; exact IsPullback.of_hasPullback _ _
        · rw [hoverQ]; exact IsPullback.of_hasPullback _ _
        · rw [hoverlast]; exact IsPullback.of_hasPullback _ _
        · simp [hβTdef, pullback.map]
        · simp [hβTdef, pullback.map]
        · simp [hαTdef, pullback.map]
        · simp [hαTdef, pullback.map]
        · simp [hlamQdef, pullback.map]
        · simp [hlamQdef, pullback.map]
        · simp [hlamLdef, pullback.map]
        · simp [hlamLdef, pullback.map]
      have hcastT : ∀ {i j : Fin (m + 1)} (e : i = j),
          eqToHom (congrArg (fun k => pullback (π k) g) e) ≫ pullback.fst (π j) g =
            pullback.fst (π i) g ≫ eqToHom (congrArg X e) := by
        intro i j e; subst e; simp
      have hcastS : ∀ {i j : Fin (m + 1)} (e : i = j),
          eqToHom (congrArg (fun k => pullback (π k) g) e) ≫ pullback.snd (π j) g =
            pullback.snd (π i) g := by
        intro i j e; subst e; simp
      set sg' : ∀ w : {w // src w ≠ Fin.last m ∧ tgt w ≠ Fin.last m},
          T ⟶ pullback (π (Fin.castSucc (Fin.castLT (src w.1) (hval _ w.2.1)))) g :=
        fun w => sg w.1 ≫ eqToHom (congrArg (fun k => pullback (π k) g)
          (Fin.castSucc_castLT (src w.1) (hval _ w.2.1)).symm) with hsg'
      set tg' : ∀ w : {w // src w ≠ Fin.last m ∧ tgt w ≠ Fin.last m},
          T ⟶ pullback (π (Fin.castSucc (Fin.castLT (tgt w.1) (hval _ w.2.2)))) g :=
        fun w => tg w.1 ≫ eqToHom (congrArg (fun k => pullback (π k) g)
          (Fin.castSucc_castLT (tgt w.1) (hval _ w.2.2)).symm) with htg'
      set ιTm : ∀ i : Fin m, pullback (π (Fin.castSucc i)) g ⟶ pullback πQm g :=
        fun i => pullback.lift (pullback.fst (π (Fin.castSucc i)) g ≫ ιm i)
          (pullback.snd (π (Fin.castSucc i)) g)
          (by rw [Category.assoc, hoverm, pullback.condition]) with hιTm
      have hbc := hbcm T g sg' tg'
        (fun w => by
          simp only [hsg', Category.assoc]
          rw [hcastT (Fin.castSucc_castLT (src w.1) (hval _ w.2.1)).symm, ← Category.assoc, hsgf, Category.assoc])
        (fun w => by
          simp only [htg', Category.assoc]
          rw [hcastT (Fin.castSucc_castLT (tgt w.1) (hval _ w.2.2)).symm, ← Category.assoc, htgf, Category.assoc])
        (fun w => by simp only [hsg', Category.assoc]; rw [hcastS (Fin.castSucc_castLT (src w.1) (hval _ w.2.1)).symm, hsg2])
        (fun w => by simp only [htg', Category.assoc]; rw [hcastS (Fin.castSucc_castLT (tgt w.1) (hval _ w.2.2)).symm, htg2])
        ιTm (fun i => by simp [hιTm]) (fun i => by simp [hιTm])
      have hlast : lamL = ιT (Fin.last m) := by
        apply pullback.hom_ext
        · rw [hιTf, hι'last]; simp [hlamLdef, pullback.map]
        · rw [hιT2]; simp [hlamLdef, pullback.map]
      have hold : ∀ i : Fin m, ιTm i ≫ lamQ = ιT (Fin.castSucc i) := by
        intro i
        apply pullback.hom_ext
        · rw [hιTf, hι'cast]; simp [hιTm, hlamQdef, pullback.map]
        · rw [hιT2]; simp [hιTm, hlamQdef, pullback.map]
      constructor
      · intro Z φ ψ hφψ
        apply hpo.hom_ext
        · apply hbc.1
          intro i
          rw [← Category.assoc, ← Category.assoc, hold]
          exact hφψ _
        · rw [hlast]
          exact hφψ _
      · intro Z f hagree
        have hcastfT : ∀ {i j : Fin (m + 1)} (e : i = j),
            eqToHom (congrArg (fun k => pullback (π k) g) e) ≫ f j = f i := by
          intro i j e; subst e; simp
        obtain ⟨φm, hφm⟩ := hbc.2 Z (fun i => f (Fin.castSucc i)) (fun w => by
          simp only [hsg', htg', Category.assoc]
          rw [hcastfT (Fin.castSucc_castLT (src w.1) (hval _ w.2.1)).symm, hcastfT (Fin.castSucc_castLT (tgt w.1) (hval _ w.2.2)).symm]
          exact hagree w.1)
        set κ : Wc → (T ⟶ pullback πA g) := fun w =>
          pullback.lift (g ≫ Sigma.ι (fun _ : Wc => S) w) (𝟙 T)
            (by rw [Category.assoc, hπA, Sigma.ι_desc, Category.comp_id, Category.id_comp]) with hκ
        have hκext : ∀ u v : pullback πA g ⟶ Z, (∀ w, κ w ≫ u = κ w ≫ v) → u = v := by
          intro u v huv
          refine Scheme.Cover.hom_ext
            ((sigmaOpenCover (fun _ : Wc => S)).pullback₁ (pullback.fst πA g)) u v (fun w => ?_)
          change pullback.fst (pullback.fst πA g) (Sigma.ι (fun _ : Wc => S) w) ≫ u =
            pullback.fst (pullback.fst πA g) (Sigma.ι (fun _ : Wc => S) w) ≫ v
          set p := pullback.fst (pullback.fst πA g) (Sigma.ι (fun _ : Wc => S) w) with hp
          have hpc : p ≫ pullback.fst πA g =
              pullback.snd (pullback.fst πA g) (Sigma.ι (fun _ : Wc => S) w) ≫
                Sigma.ι (fun _ : Wc => S) w := pullback.condition
          have hq : pullback.snd (pullback.fst πA g) (Sigma.ι (fun _ : Wc => S) w) =
              (p ≫ pullback.snd πA g) ≫ g := by
            have h1 := congrArg (· ≫ πA) hpc
            simp only [Category.assoc] at h1
            rw [pullback.condition, show Sigma.ι (fun _ : Wc => S) w ≫ πA = 𝟙 S by
              rw [hπA]; exact Sigma.ι_desc _ _, Category.comp_id] at h1
            rw [Category.assoc, h1]
          have hfac : p = (p ≫ pullback.snd πA g) ≫ κ w := by
            apply pullback.hom_ext
            · rw [hpc, hq]
              simp [hκ]
            · simp [hκ]
          rw [hfac]
          simp only [Category.assoc (p ≫ pullback.snd πA g)]
          rw [huv w]
        have hκβ : ∀ w : Wc, (κ w ≫ βT) ≫ pullback.fst πQm g = g ≫ oldSecQ w ∧
            (κ w ≫ βT) ≫ pullback.snd πQm g = 𝟙 T := by
          intro w
          constructor
          · simp [hκ, hβTdef, pullback.map, hβ]
          · simp [hκ, hβTdef, pullback.map]
        have hκα : ∀ w : Wc, (κ w ≫ αT) ≫ pullback.fst (π (Fin.last m)) g = g ≫ lastSec w ∧
            (κ w ≫ αT) ≫ pullback.snd (π (Fin.last m)) g = 𝟙 T := by
          intro w
          constructor
          · simp [hκ, hαTdef, pullback.map, hα]
          · simp [hκ, hαTdef, pullback.map]
        have hw_eq : βT ≫ φm = αT ≫ f (Fin.last m) := by
          apply hκext
          intro w
          rw [← Category.assoc, ← Category.assoc]
          by_cases h : src w.1 = Fin.last m
          · have htgt : tgt w.1 ≠ Fin.last m := fun ht => hne w.1 (h.trans ht.symm)
            have h1 : κ w ≫ βT = (tg w.1 ≫ eqToHom (congrArg (fun k => pullback (π k) g)
                (Fin.castSucc_castLT (tgt w.1) (hval _ htgt)).symm)) ≫
                ιTm (Fin.castLT (tgt w.1) (hval _ htgt)) := by
              apply pullback.hom_ext
              · rw [(hκβ w).1, holdSecQ_src w h]
                simp only [hιTm, Category.assoc, pullback.lift_fst]
                rw [reassoc_of% (hcastT (Fin.castSucc_castLT (tgt w.1) (hval _ htgt)).symm),
                  reassoc_of% (htgf w.1)]
              · rw [(hκβ w).2]
                simp only [hιTm, Category.assoc, pullback.lift_snd]
                rw [hcastS (Fin.castSucc_castLT (tgt w.1) (hval _ htgt)).symm, htg2]
            have h2 : κ w ≫ αT = sg w.1 ≫ eqToHom (congrArg (fun k => pullback (π k) g) h) := by
              apply pullback.hom_ext
              · rw [(hκα w).1, hlastSec_src w h, Category.assoc, hcastT h,
                  reassoc_of% (hsgf w.1)]
              · rw [(hκα w).2, Category.assoc, hcastS h, hsg2]
            rw [h1, h2]
            simp only [Category.assoc]
            rw [hφm, hcastfT (Fin.castSucc_castLT (tgt w.1) (hval _ htgt)).symm, hcastfT h]
            exact (hagree w.1).symm
          · have htgt : tgt w.1 = Fin.last m := w.2.resolve_left h
            have h1 : κ w ≫ βT = (sg w.1 ≫ eqToHom (congrArg (fun k => pullback (π k) g)
                (Fin.castSucc_castLT (src w.1) (hval _ h)).symm)) ≫
                ιTm (Fin.castLT (src w.1) (hval _ h)) := by
              apply pullback.hom_ext
              · rw [(hκβ w).1, holdSecQ_tgt w h]
                simp only [hιTm, Category.assoc, pullback.lift_fst]
                rw [reassoc_of% (hcastT (Fin.castSucc_castLT (src w.1) (hval _ h)).symm),
                  reassoc_of% (hsgf w.1)]
              · rw [(hκβ w).2]
                simp only [hιTm, Category.assoc, pullback.lift_snd]
                rw [hcastS (Fin.castSucc_castLT (src w.1) (hval _ h)).symm, hsg2]
            have h2 : κ w ≫ αT = tg w.1 ≫ eqToHom (congrArg (fun k => pullback (π k) g) htgt) := by
              apply pullback.hom_ext
              · rw [(hκα w).1, hlastSec_tgt w h, Category.assoc, hcastT htgt,
                  reassoc_of% (htgf w.1)]
              · rw [(hκα w).2, Category.assoc, hcastS htgt, htg2]
            rw [h1, h2]
            simp only [Category.assoc]
            rw [hφm, hcastfT (Fin.castSucc_castLT (src w.1) (hval _ h)).symm, hcastfT htgt]
            exact hagree w.1
        refine ⟨hpo.desc φm (f (Fin.last m)) hw_eq, ?_⟩
        intro i
        refine Fin.lastCases ?_ ?_ i
        · rw [← hlast, hpo.inr_desc]
        · intro i
          rw [← hold, Category.assoc, hpo.inl_desc]
          exact hφm i
    · intro i j x y hxy
      have hFstep : ∀ a b : (Σ i : Fin m, X (Fin.castSucc i)),
          (∃ (u : {w // src w ≠ Fin.last m ∧ tgt w ≠ Fin.last m}) (q : S), (a = ⟨Fin.castLT (src u.1) (hval _ u.2.1),
              (s u.1 ≫ eqToHom (congrArg X
                (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm)) q⟩ ∧
            b = ⟨Fin.castLT (tgt u.1) (hval _ u.2.2),
              (t u.1 ≫ eqToHom (congrArg X
                (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm)) q⟩) ∨
            (a = ⟨Fin.castLT (tgt u.1) (hval _ u.2.2),
              (t u.1 ≫ eqToHom (congrArg X
                (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm)) q⟩ ∧
            b = ⟨Fin.castLT (src u.1) (hval _ u.2.1),
              (s u.1 ≫ eqToHom (congrArg X
                (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm)) q⟩)) →
          ∃ w p, ((⟨Fin.castSucc a.1, a.2⟩ : (Σ k : Fin (m + 1), X k)) =
              ⟨src w, s w p⟩ ∧
            (⟨Fin.castSucc b.1, b.2⟩ : (Σ k : Fin (m + 1), X k)) = ⟨tgt w, t w p⟩) ∨
            ((⟨Fin.castSucc a.1, a.2⟩ : (Σ k : Fin (m + 1), X k)) =
              ⟨tgt w, t w p⟩ ∧
            (⟨Fin.castSucc b.1, b.2⟩ : (Σ k : Fin (m + 1), X k)) = ⟨src w, s w p⟩) := by
        intro a b h
        obtain ⟨u, q, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h
        · exact ⟨u.1, q, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨u.1, q, Or.inr ⟨rfl, rfl⟩⟩
      have hFchain : ∀ {a b : (Σ i : Fin m, X (Fin.castSucc i))},
          Relation.ReflTransGen
            (fun a b : (Σ i : Fin m, X (Fin.castSucc i)) => ∃ (u : {w // src w ≠ Fin.last m ∧ tgt w ≠ Fin.last m}) (q : S),
              (a = ⟨Fin.castLT (src u.1) (hval _ u.2.1),
                  (s u.1 ≫ eqToHom (congrArg X
                    (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm)) q⟩ ∧
                b = ⟨Fin.castLT (tgt u.1) (hval _ u.2.2),
                  (t u.1 ≫ eqToHom (congrArg X
                    (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm)) q⟩) ∨
              (a = ⟨Fin.castLT (tgt u.1) (hval _ u.2.2),
                  (t u.1 ≫ eqToHom (congrArg X
                    (Fin.castSucc_castLT (tgt u.1) (hval _ u.2.2)).symm)) q⟩ ∧
                b = ⟨Fin.castLT (src u.1) (hval _ u.2.1),
                  (s u.1 ≫ eqToHom (congrArg X
                    (Fin.castSucc_castLT (src u.1) (hval _ u.2.1)).symm)) q⟩)) a b →
          Relation.ReflTransGen
            (fun a b : (Σ k : Fin (m + 1), X k) => ∃ w p,
              (a = ⟨src w, s w p⟩ ∧ b = ⟨tgt w, t w p⟩) ∨
              (a = ⟨tgt w, t w p⟩ ∧ b = ⟨src w, s w p⟩))
            ⟨Fin.castSucc a.1, a.2⟩ ⟨Fin.castSucc b.1, b.2⟩ := by
        intro a b h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail hab hbc ih => exact ih.tail (hFstep _ _ hbc)
      have hRsymm : ∀ a b : (Σ k : Fin (m + 1), X k),
          (∃ w p, (a = ⟨src w, s w p⟩ ∧ b = ⟨tgt w, t w p⟩) ∨
            (a = ⟨tgt w, t w p⟩ ∧ b = ⟨src w, s w p⟩)) →
          ∃ w p, (b = ⟨src w, s w p⟩ ∧ a = ⟨tgt w, t w p⟩) ∨
            (b = ⟨tgt w, t w p⟩ ∧ a = ⟨src w, s w p⟩) := by
        rintro a b ⟨w, p, (h | h)⟩
        · exact ⟨w, p, Or.inr ⟨h.2, h.1⟩⟩
        · exact ⟨w, p, Or.inl ⟨h.2, h.1⟩⟩
      have hRsymmTrans : ∀ {a b : (Σ k : Fin (m + 1), X k)},
          Relation.ReflTransGen
            (fun a b : (Σ k : Fin (m + 1), X k) => ∃ w p,
              (a = ⟨src w, s w p⟩ ∧ b = ⟨tgt w, t w p⟩) ∨
              (a = ⟨tgt w, t w p⟩ ∧ b = ⟨src w, s w p⟩)) a b →
          Relation.ReflTransGen
            (fun a b : (Σ k : Fin (m + 1), X k) => ∃ w p,
              (a = ⟨src w, s w p⟩ ∧ b = ⟨tgt w, t w p⟩) ∨
              (a = ⟨tgt w, t w p⟩ ∧ b = ⟨src w, s w p⟩)) b a := by
        intro a b h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail hab hbc ih => exact Relation.ReflTransGen.head (hRsymm _ _ hbc) ih
      have hinjQ : Function.Injective aQ := by
        rw [haQ]; exact Scheme.Hom.injective _
      have hinjL : Function.Injective aL := by
        rw [haL]; exact Scheme.Hom.injective _
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · rw [hι'cast, hι'cast] at hxy
        simp only [Scheme.Hom.comp_apply] at hxy
        have hxyeq : ιm i' x = ιm j' y := hinjQ hxy
        exact hFchain (hchainm i' j' x y hxyeq)
      · rw [hι'cast, hι'last] at hxy
        simp only [Scheme.Hom.comp_apply] at hxy
        obtain ⟨z, hz1, hz2⟩ := exists_point_of_isPullback'
          (Stacks.AlgebraicGeometry.isPullback_pushout_of_isClosedImmersion β α)
          (ιm i' x) y hxy
        obtain ⟨w, p0, hzw⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective
          (fun _ : Wc => S) z
        have hβz : β z = oldSecQ w p0 := by
          rw [← hzw, ← Scheme.Hom.comp_apply, hβ, Sigma.ι_desc]
        have hαz : α z = lastSec w p0 := by
          rw [← hzw, ← Scheme.Hom.comp_apply, hα, Sigma.ι_desc]
        by_cases hw : src w.1 = Fin.last m
        · have hyw : oldSecQ w p0 = ιm (Fin.castLT (tgt w.1)
                (hval _ (fun ht => hne w.1 (hw.trans ht.symm))))
              ((eqToHom (congrArg X (Fin.castSucc_castLT (tgt w.1)
                (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm)) (t w.1 p0)) := by
            rw [holdSecQ_src w hw]; rfl
          have hchain := hchainm (Fin.castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))) i' ((eqToHom (congrArg X (Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm)) (t w.1 p0)) x (by rw [← hyw, ← hβz]; exact hz1)
          have hstep : (∃ (w' : W) (p : S), ((⟨Fin.castSucc (Fin.castLT (tgt w.1)
                    (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))),
                  (eqToHom (congrArg X (Fin.castSucc_castLT (tgt w.1)
                    (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm)) (t w.1 p0)⟩ :
                (Σ k : Fin (m + 1), X k)) = ⟨src w', s w' p⟩ ∧
                (⟨Fin.last m, y⟩ : (Σ k : Fin (m + 1), X k)) = ⟨tgt w', t w' p⟩) ∨
              ((⟨Fin.castSucc (Fin.castLT (tgt w.1)
                    (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))),
                  (eqToHom (congrArg X (Fin.castSucc_castLT (tgt w.1)
                    (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm)) (t w.1 p0)⟩ :
                (Σ k : Fin (m + 1), X k)) = ⟨tgt w', t w' p⟩ ∧
                (⟨Fin.last m, y⟩ : (Σ k : Fin (m + 1), X k)) = ⟨src w', s w' p⟩)) := by
            refine ⟨w.1, p0, Or.inr ⟨rfl, ?_⟩⟩
            refine Sigma.ext hw.symm ?_
            rw [show y = (eqToHom (congrArg X hw)) (s w.1 p0) from by
              simp only [← hz2, hαz, hlastSec_src w hw, Scheme.Hom.comp_apply]]
            exact hcast_heq2 hw _
          exact (hRsymmTrans (hFchain hchain)).tail hstep
        · have hyw : oldSecQ w p0 = ιm (Fin.castLT (src w.1) (hval _ hw))
              ((eqToHom (congrArg X (Fin.castSucc_castLT (src w.1) (hval _ hw)).symm))
                (s w.1 p0)) := by
            rw [holdSecQ_tgt w hw]; rfl
          have hchain := hchainm (Fin.castLT (src w.1) (hval _ hw)) i' ((eqToHom (congrArg X (Fin.castSucc_castLT (src w.1) (hval _ hw)).symm)) (s w.1 p0)) x (by rw [← hyw, ← hβz]; exact hz1)
          have hstep : (∃ (w' : W) (p : S),
              ((⟨Fin.castSucc (Fin.castLT (src w.1) (hval _ hw)),
                  (eqToHom (congrArg X (Fin.castSucc_castLT (src w.1) (hval _ hw)).symm))
                    (s w.1 p0)⟩ : (Σ k : Fin (m + 1), X k)) = ⟨src w', s w' p⟩ ∧
                (⟨Fin.last m, y⟩ : (Σ k : Fin (m + 1), X k)) = ⟨tgt w', t w' p⟩) ∨
              ((⟨Fin.castSucc (Fin.castLT (src w.1) (hval _ hw)),
                  (eqToHom (congrArg X (Fin.castSucc_castLT (src w.1) (hval _ hw)).symm))
                    (s w.1 p0)⟩ : (Σ k : Fin (m + 1), X k)) = ⟨tgt w', t w' p⟩ ∧
                (⟨Fin.last m, y⟩ : (Σ k : Fin (m + 1), X k)) = ⟨src w', s w' p⟩)) := by
            refine ⟨w.1, p0, Or.inl ⟨rfl, ?_⟩⟩
            refine Sigma.ext (w.2.resolve_left hw).symm ?_
            rw [show y = (eqToHom (congrArg X (w.2.resolve_left hw))) (t w.1 p0) from by
              simp only [← hz2, hαz, hlastSec_tgt w hw, Scheme.Hom.comp_apply]]
            exact hcast_heq2 (w.2.resolve_left hw) _
          exact (hRsymmTrans (hFchain hchain)).tail hstep
      · rw [hι'last, hι'cast] at hxy
        simp only [Scheme.Hom.comp_apply] at hxy
        obtain ⟨z, hz1, hz2⟩ := exists_point_of_isPullback'
          (Stacks.AlgebraicGeometry.isPullback_pushout_of_isClosedImmersion β α)
          (ιm j' y) x hxy.symm
        obtain ⟨w, p0, hzw⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective
          (fun _ : Wc => S) z
        have hβz : β z = oldSecQ w p0 := by
          rw [← hzw, ← Scheme.Hom.comp_apply, hβ, Sigma.ι_desc]
        have hαz : α z = lastSec w p0 := by
          rw [← hzw, ← Scheme.Hom.comp_apply, hα, Sigma.ι_desc]
        by_cases hw : src w.1 = Fin.last m
        · have hyw : oldSecQ w p0 = ιm (Fin.castLT (tgt w.1)
                (hval _ (fun ht => hne w.1 (hw.trans ht.symm))))
              ((eqToHom (congrArg X (Fin.castSucc_castLT (tgt w.1)
                (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm)) (t w.1 p0)) := by
            rw [holdSecQ_src w hw]; rfl
          have hchain := hchainm (Fin.castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))) j' ((eqToHom (congrArg X (Fin.castSucc_castLT (tgt w.1) (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm)) (t w.1 p0)) y (by rw [← hyw, ← hβz]; exact hz1)
          have hstep : (∃ (w' : W) (p : S),
              ((⟨Fin.last m, x⟩ : (Σ k : Fin (m + 1), X k)) = ⟨src w', s w' p⟩ ∧
                (⟨Fin.castSucc (Fin.castLT (tgt w.1)
                    (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))),
                  (eqToHom (congrArg X (Fin.castSucc_castLT (tgt w.1)
                    (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm)) (t w.1 p0)⟩ :
                  (Σ k : Fin (m + 1), X k)) = ⟨tgt w', t w' p⟩) ∨
              ((⟨Fin.last m, x⟩ : (Σ k : Fin (m + 1), X k)) = ⟨tgt w', t w' p⟩ ∧
                (⟨Fin.castSucc (Fin.castLT (tgt w.1)
                    (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))),
                  (eqToHom (congrArg X (Fin.castSucc_castLT (tgt w.1)
                    (hval _ (fun ht => hne w.1 (hw.trans ht.symm)))).symm)) (t w.1 p0)⟩ :
                  (Σ k : Fin (m + 1), X k)) = ⟨src w', s w' p⟩)) := by
            refine ⟨w.1, p0, Or.inl ⟨?_, rfl⟩⟩
            refine Sigma.ext hw.symm ?_
            rw [show x = (eqToHom (congrArg X hw)) (s w.1 p0) from by
              simp only [← hz2, hαz, hlastSec_src w hw, Scheme.Hom.comp_apply]]
            exact hcast_heq2 hw _
          exact Relation.ReflTransGen.head hstep (hFchain hchain)
        · have hyw : oldSecQ w p0 = ιm (Fin.castLT (src w.1) (hval _ hw))
              ((eqToHom (congrArg X (Fin.castSucc_castLT (src w.1) (hval _ hw)).symm))
                (s w.1 p0)) := by
            rw [holdSecQ_tgt w hw]; rfl
          have hchain := hchainm (Fin.castLT (src w.1) (hval _ hw)) j' ((eqToHom (congrArg X (Fin.castSucc_castLT (src w.1) (hval _ hw)).symm)) (s w.1 p0)) y (by rw [← hyw, ← hβz]; exact hz1)
          have hstep : (∃ (w' : W) (p : S),
              ((⟨Fin.last m, x⟩ : (Σ k : Fin (m + 1), X k)) = ⟨src w', s w' p⟩ ∧
                (⟨Fin.castSucc (Fin.castLT (src w.1) (hval _ hw)),
                  (eqToHom (congrArg X (Fin.castSucc_castLT (src w.1) (hval _ hw)).symm))
                    (s w.1 p0)⟩ : (Σ k : Fin (m + 1), X k)) = ⟨tgt w', t w' p⟩) ∨
              ((⟨Fin.last m, x⟩ : (Σ k : Fin (m + 1), X k)) = ⟨tgt w', t w' p⟩ ∧
                (⟨Fin.castSucc (Fin.castLT (src w.1) (hval _ hw)),
                  (eqToHom (congrArg X (Fin.castSucc_castLT (src w.1) (hval _ hw)).symm))
                    (s w.1 p0)⟩ : (Σ k : Fin (m + 1), X k)) = ⟨src w', s w' p⟩)) := by
            refine ⟨w.1, p0, Or.inr ⟨?_, rfl⟩⟩
            refine Sigma.ext (w.2.resolve_left hw).symm ?_
            rw [show x = (eqToHom (congrArg X (w.2.resolve_left hw))) (t w.1 p0) from by
              simp only [← hz2, hαz, hlastSec_tgt w hw, Scheme.Hom.comp_apply]]
            exact hcast_heq2 (w.2.resolve_left hw) _
          exact Relation.ReflTransGen.head hstep (hFchain hchain)
      · have hxy2 : aL x = aL y := by rw [← hι'last]; exact hxy
        have hxy' : x = y := hinjL hxy2
        subst hxy'
        exact Relation.ReflTransGen.refl

/-- The quotient of finitely many schemes over `S` obtained by identifying the images of
finitely many pairs of closed-immersion sections from `S` (distinct pairs having disjoint
images on each component), read one component at a time: each new
component is glued to the quotient of the previous ones along the coproduct of the sections
pairing it with them, a pushout along closed immersions. The quotient has the universal
property for maps out of the components agreeing on each identified pair, and the same holds
after any base change `T ⟶ S`, for the base-changed sections and inclusions. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_finite_glue"]
theorem finiteGlueQuotient {S : Scheme.{u}} {m : ℕ} (X : Fin m → Scheme.{u})
    (π : ∀ i, X i ⟶ S) {W : Type u} (src tgt : W → Fin m)
    (s : ∀ w, S ⟶ X (src w)) (t : ∀ w, S ⟶ X (tgt w))
    (hs : ∀ w, s w ≫ π (src w) = 𝟙 S) (ht : ∀ w, t w ≫ π (tgt w) = 𝟙 S)
    [∀ w, IsClosedImmersion (s w)] [∀ w, IsClosedImmersion (t w)]
    (hne : ∀ w, src w ≠ tgt w) [Finite W]
    (hdisj :
      (∀ (i : Fin m) (w w' : W) (hw : src w = i) (hw' : src w' = i), w ≠ w' →
        Disjoint (Set.range (s w ≫ eqToHom (congrArg X hw)))
          (Set.range (s w' ≫ eqToHom (congrArg X hw')))) ∧
      (∀ (i : Fin m) (w w' : W) (hw : src w = i) (hw' : tgt w' = i),
        Disjoint (Set.range (s w ≫ eqToHom (congrArg X hw)))
          (Set.range (t w' ≫ eqToHom (congrArg X hw')))) ∧
      (∀ (i : Fin m) (w w' : W) (hw : tgt w = i) (hw' : src w' = i),
        Disjoint (Set.range (t w ≫ eqToHom (congrArg X hw)))
          (Set.range (s w' ≫ eqToHom (congrArg X hw')))) ∧
      (∀ (i : Fin m) (w w' : W) (hw : tgt w = i) (hw' : tgt w' = i), w ≠ w' →
        Disjoint (Set.range (t w ≫ eqToHom (congrArg X hw)))
          (Set.range (t w' ≫ eqToHom (congrArg X hw'))))) :
    ∃ (Q : Scheme.{u}) (πQ : Q ⟶ S) (ι : ∀ i, X i ⟶ Q),
      (∀ i, IsClosedImmersion (ι i)) ∧
      (∀ i, ι i ≫ πQ = π i) ∧
      (∀ w, s w ≫ ι (src w) = t w ≫ ι (tgt w)) ∧
      (∀ (Z : Scheme.{u}) (φ ψ : Q ⟶ Z), (∀ i, ι i ≫ φ = ι i ≫ ψ) → φ = ψ) ∧
      (∀ (Z : Scheme.{u}) (f : ∀ i, X i ⟶ Z),
        (∀ w, s w ≫ f (src w) = t w ≫ f (tgt w)) →
        ∃ φ : Q ⟶ Z, ∀ i, ι i ≫ φ = f i) ∧
      (∀ (T : Scheme.{u}) (g : T ⟶ S)
        (sg : ∀ w, T ⟶ pullback (π (src w)) g) (tg : ∀ w, T ⟶ pullback (π (tgt w)) g)
        (hsgf : ∀ w, sg w ≫ pullback.fst (π (src w)) g = g ≫ s w)
        (htgf : ∀ w, tg w ≫ pullback.fst (π (tgt w)) g = g ≫ t w)
        (hsg2 : ∀ w, sg w ≫ pullback.snd (π (src w)) g = 𝟙 T)
        (htg2 : ∀ w, tg w ≫ pullback.snd (π (tgt w)) g = 𝟙 T)
        (ιT : ∀ i, pullback (π i) g ⟶ pullback πQ g)
        (hιTf : ∀ i, ιT i ≫ pullback.fst πQ g = pullback.fst (π i) g ≫ ι i)
        (hιT2 : ∀ i, ιT i ≫ pullback.snd πQ g = pullback.snd (π i) g),
        (∀ (Z : Scheme.{u}) (φ ψ : pullback πQ g ⟶ Z),
          (∀ i, ιT i ≫ φ = ιT i ≫ ψ) → φ = ψ) ∧
        (∀ (Z : Scheme.{u}) (f : ∀ i, pullback (π i) g ⟶ Z),
          (∀ w, sg w ≫ f (src w) = tg w ≫ f (tgt w)) →
          ∃ φ : pullback πQ g ⟶ Z, ∀ i, ιT i ≫ φ = f i)) := by
  have h1 := hdisj.1
  have h2 := hdisj.2.1
  have h3 := hdisj.2.2.1
  have h4 := hdisj.2.2.2
  obtain ⟨Q, πQ, ι, c1, c2, c3, c4, c5, c6, -⟩ :=
    finiteGlueQuotient_aux m X π src tgt s t hs ht hne
      (fun w w' h p p' hww' heq =>
        Set.disjoint_left.mp (h1 (src w') w w' h rfl hww')
          ⟨p, by rw [Scheme.Hom.comp_apply]⟩ ⟨p', by simpa using heq.symm⟩)
      (fun w w' h p p' hww' heq =>
        Set.disjoint_left.mp (h4 (tgt w') w w' h rfl hww')
          ⟨p, by rw [Scheme.Hom.comp_apply]⟩ ⟨p', by simpa using heq.symm⟩)
      (fun w w' h p p' _ heq =>
        Set.disjoint_left.mp (h2 (tgt w') w w' h rfl)
          ⟨p, by rw [Scheme.Hom.comp_apply]⟩ ⟨p', by simpa using heq.symm⟩)
      (fun w w' h p p' _ heq =>
        Set.disjoint_left.mp (h3 (src w') w w' h rfl)
          ⟨p, by rw [Scheme.Hom.comp_apply]⟩ ⟨p', by simpa using heq.symm⟩)
  exact ⟨Q, πQ, ι, c1, c2, c3, c4, c5, c6⟩

end HodgeAtoms.Stack
