module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Basic
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.RestrictionGroupoid
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.SplittingAffineSubgroupoid
import StacksFrontier.AlgebraicGeometry.Groupoids.OverField.Morphisms.ReducedClosureGroupoid

/-!
# Transporting a splitting to an arbitrary representing scheme

Step of `finite_inertia_slice_splitting_neighbourhood`: given the splitting subgroupoid
schemes supplied for every restriction of the groupoid scheme associated to `G`, and a
scheme `R'` representing the restricted relation with its transported groupoid structure,
identify the canonical restriction with `R'` and transport the splitting to an open
subgroupoid `P` of `R'` containing every arrow over the lifted field point.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- For every representing scheme `R'` of the restricted relation, the splitting of the
canonical restriction transports to an open subgroupoid of `R'` with finite, flat,
locally finitely presented source and target containing every arrow at the lifted point. -/
@[blueprint "finite_inertia_slice_splitting_neighbourhood_transport_splitting"]
theorem finiteInertia_sliceSplittingNeighbourhood_transportSplitting
    (U' R' U R : Scheme.{u}) (s' t' : R' ⟶ U') (s t : R ⟶ U) (g : U' ⟶ U)
    (GR' : AffineSchemeGroupoid U' R') (hGRs : GR'.source = s') (hGRt : GR'.target = t')
    (G : AffineSchemeGroupoid U R)
    (GS : Stacks.Groupoids.GroupoidScheme (CategoryTheory.Limits.terminal Scheme.{u}))
    (ho : GS.objects.left = U) (ha : GS.arrows.left = R)
    (hs : GS.source.left ≫ eqToHom ho = eqToHom ha ≫ G.source)
    (ht : GS.target.left ≫ eqToHom ho = eqToHom ha ≫ G.target)
    (hunit : eqToHom ho ≫ G.unit = GS.identity.left ≫ eqToHom ha)
    (hinv : GS.inverse.left ≫ eqToHom ha = eqToHom ha ≫ G.inverse)
    (hcomp : GS.comp.left ≫ eqToHom ha =
      (Stacks.AlgebraicGeometry.overPullbackLeftIso GS.source GS.target).hom ≫
        pullback.lift (pullback.snd GS.source.left GS.target.left ≫ eqToHom ha)
          (pullback.fst GS.source.left GS.target.left ≫ eqToHom ha)
          (by
            have hcond := congrArg (· ≫ eqToHom ho)
              (pullback.condition (f := GS.source.left) (g := GS.target.left))
            simp only [Category.assoc] at hcond
            simp only [Category.assoc, ← hs, ← ht]
            exact hcond.symm) ≫ G.composition)
    (Uo' : Over (CategoryTheory.Limits.terminal Scheme.{u})) (hUo' : Uo'.left = U')
    (gO : Uo' ⟶ GS.objects) (u'' : ↥Uo'.left)
    (hgO : gO.left ≫ eqToHom ho = eqToHom hUo' ≫ g)
    (jR : R' ⟶ R) (hjS : jR ≫ s = s' ≫ g) (hjT : jR ≫ t = t' ≫ g)
    (hGs : G.source = s) (hGt : G.target = t)
    (hunitT : GR'.unit ≫ jR = g ≫ G.unit)
    (hinvT : GR'.inverse ≫ jR = jR ≫ G.inverse)
    (hcompT : ∀ {T : Scheme.{u}} (p q : T ⟶ R') (h : p ≫ GR'.target = q ≫ GR'.source),
      ∃ hw : (p ≫ jR) ≫ G.target = (q ≫ jR) ≫ G.source,
        pullback.lift (p ≫ jR) (q ≫ jR) hw ≫ G.composition =
          pullback.lift p q h ≫ GR'.composition ≫ jR)
    (hpull : ∀ {T : Scheme.{u}} (a : T ⟶ U') (b : T ⟶ R) (c : T ⟶ U')
      (hab : a ≫ g = b ≫ s) (hbc : b ≫ t = c ≫ g),
      ∃! m : T ⟶ R', m ≫ s' = a ∧ m ≫ t' = c ∧ m ≫ jR = b)
    (hsplit : ∀ Rr : Stacks.AlgebraicGeometry.GroupoidScheme.Restriction GS gO,
      ∃ (H : Stacks.Groupoids.GroupoidScheme
              (CategoryTheory.Limits.terminal Scheme.{u}))
          (φ : Stacks.Groupoids.GroupoidScheme.Hom H Rr.groupoid),
          (∃ hobj : H.objects = Rr.groupoid.objects, φ.mapObjects = eqToHom hobj) ∧
          IsOpenImmersion φ.mapArrows.left ∧
          (∀ x : ↥(Stacks.AlgebraicGeometry.stabilizer Rr.groupoid).left,
            (Stacks.AlgebraicGeometry.stabilizer Rr.groupoid).hom.base x =
                (eqToHom Rr.objects_eq.symm).left.base u'' →
            ∃ p : ↥H.arrows.left,
              φ.mapArrows.left.base p =
                (Stacks.AlgebraicGeometry.stabilizerArrow Rr.groupoid).base x) ∧
          IsAffine H.objects.left ∧ IsAffine H.arrows.left ∧
          IsFinite H.source.left ∧ Flat H.source.left ∧
          LocallyOfFinitePresentation H.source.left ∧
          IsFinite H.target.left ∧ Flat H.target.left ∧
          LocallyOfFinitePresentation H.target.left) :
    ∃ (P : Scheme.{u}) (ι : P ⟶ R') (_ : IsOpenImmersion ι)
      (GP : AffineSchemeGroupoid U' P)
      (hGPs : ι ≫ s' = GP.source) (hGPt : ι ≫ t' = GP.target),
      GP.unit ≫ ι = GR'.unit ∧
      GP.inverse ≫ ι = ι ≫ GR'.inverse ∧
      (∀ {T : Scheme.{u}} (p q : T ⟶ P) (h : p ≫ GP.target = q ≫ GP.source),
        pullback.lift (p ≫ ι) (q ≫ ι)
            (by simpa only [Category.assoc, hGRt, hGRs, hGPt, hGPs] using h) ≫
            GR'.composition =
          pullback.lift p q h ≫ GP.composition ≫ ι) ∧
      IsFinite GP.source ∧ Flat GP.source ∧ LocallyOfFinitePresentation GP.source ∧
      IsFinite GP.target ∧ Flat GP.target ∧ LocallyOfFinitePresentation GP.target ∧
      (∀ {T : Scheme.{u}} (a : T ⟶ U') (r : T ⟶ R'),
        (∀ w : ↥T, a.base w = (eqToHom hUo').base u'') → r ≫ s' = a → r ≫ t' = a →
        ∃ p : T ⟶ P, p ≫ ι = r) := by
  classical
  set Rr := Stacks.AlgebraicGeometry.GroupoidScheme.restrict GS gO with hRrdef
  obtain ⟨H, φ, hobjEx, hφoi, hstab, -, -, hSfin, hSflat, hSlfp, hTfin, hTflat, hTlfp⟩ :=
    hsplit Rr
  obtain ⟨hobj, hφobj⟩ := hobjEx
  haveI : IsOpenImmersion φ.mapArrows.left := hφoi
  let eRrU : Rr.groupoid.objects.left ⟶ U' :=
    (eqToHom Rr.objects_eq).left ≫ eqToHom hUo'
  let srcRr : Rr.groupoid.arrows.left ⟶ U' := Rr.groupoid.source.left ≫ eRrU
  let tgtRr : Rr.groupoid.arrows.left ⟶ U' := Rr.groupoid.target.left ≫ eRrU
  let bRr : Rr.groupoid.arrows.left ⟶ R := Rr.hom.mapArrows.left ≫ eqToHom ha
  let eH : H.objects.left ⟶ U' := (eqToHom hobj).left ≫ eRrU
  let srcH : H.arrows.left ⟶ U' := H.source.left ≫ eH
  let tgtH : H.arrows.left ⟶ U' := H.target.left ≫ eH
  let eHinv : U' ⟶ H.objects.left :=
    eqToHom hUo'.symm ≫ (eqToHom Rr.objects_eq.symm).left ≫ (eqToHom hobj.symm).left
  have hcancelObj : (eqToHom Rr.objects_eq.symm).left ≫ (eqToHom Rr.objects_eq).left =
      𝟙 Uo'.left := by
    rw [← Over.comp_left, eqToHom_trans]; simp
  have hcancelObj' : (eqToHom Rr.objects_eq).left ≫ (eqToHom Rr.objects_eq.symm).left =
      𝟙 Rr.groupoid.objects.left := by
    rw [← Over.comp_left, eqToHom_trans]; simp
  have hcancelUo : eqToHom hUo'.symm ≫ eqToHom hUo' = 𝟙 U' := by simp [eqToHom_trans]
  have hcancelUo' : eqToHom hUo' ≫ eqToHom hUo'.symm = 𝟙 Uo'.left := by simp [eqToHom_trans]
  have hcancelHa : eqToHom ha.symm ≫ eqToHom ha = 𝟙 R := by simp [eqToHom_trans]
  have hcancelHa' : eqToHom ha ≫ eqToHom ha.symm = 𝟙 GS.arrows.left := by simp [eqToHom_trans]
  have hcObj : ∀ {Z : Scheme.{u}} (k : Uo'.left ⟶ Z),
      (eqToHom Rr.objects_eq.symm).left ≫ (eqToHom Rr.objects_eq).left ≫ k = k := by
    intro Z k; rw [← Category.assoc, hcancelObj, Category.id_comp]
  have hcObj' : ∀ {Z : Scheme.{u}} (k : Rr.groupoid.objects.left ⟶ Z),
      (eqToHom Rr.objects_eq).left ≫ (eqToHom Rr.objects_eq.symm).left ≫ k = k := by
    intro Z k; rw [← Category.assoc, hcancelObj', Category.id_comp]
  have hcUo : ∀ {Z : Scheme.{u}} (k : U' ⟶ Z),
      eqToHom hUo'.symm ≫ eqToHom hUo' ≫ k = k := by
    intro Z k; rw [← Category.assoc, hcancelUo, Category.id_comp]
  have hcUo' : ∀ {Z : Scheme.{u}} (k : Uo'.left ⟶ Z),
      eqToHom hUo' ≫ eqToHom hUo'.symm ≫ k = k := by
    intro Z k; rw [← Category.assoc, hcancelUo', Category.id_comp]
  have hcHa : ∀ {Z : Scheme.{u}} (k : R ⟶ Z),
      eqToHom ha.symm ≫ eqToHom ha ≫ k = k := by
    intro Z k; rw [← Category.assoc, hcancelHa, Category.id_comp]
  have hcHa' : ∀ {Z : Scheme.{u}} (k : GS.arrows.left ⟶ Z),
      eqToHom ha ≫ eqToHom ha.symm ≫ k = k := by
    intro Z k; rw [← Category.assoc, hcancelHa', Category.id_comp]
  have hmapObj : Rr.hom.mapObjects.left = (eqToHom Rr.objects_eq).left ≫ gO.left := by
    rw [Rr.mapObjects_eq, Over.comp_left]
  have hmapSrcRr : Rr.hom.mapArrows.left ≫ GS.source.left =
      Rr.groupoid.source.left ≫ Rr.hom.mapObjects.left := by
    simpa using congrArg Over.Hom.left Rr.hom.map_source
  have hmapTgtRr : Rr.hom.mapArrows.left ≫ GS.target.left =
      Rr.groupoid.target.left ≫ Rr.hom.mapObjects.left := by
    simpa using congrArg Over.Hom.left Rr.hom.map_target
  have heRrU : eRrU = (eqToHom Rr.objects_eq).left ≫ eqToHom hUo' := rfl
  have hsrcRr : srcRr = Rr.groupoid.source.left ≫ eRrU := rfl
  have htgtRr : tgtRr = Rr.groupoid.target.left ≫ eRrU := rfl
  have hbRr : bRr = Rr.hom.mapArrows.left ≫ eqToHom ha := rfl
  have hkey : eRrU ≫ g = Rr.hom.mapObjects.left ≫ eqToHom ho := by
    rw [heRrU, Category.assoc, ← hgO, ← Category.assoc, hmapObj]
  have hmapSrcRrA : ∀ {Z : Scheme.{u}} (k : GS.objects.left ⟶ Z),
      Rr.groupoid.source.left ≫ Rr.hom.mapObjects.left ≫ k =
        Rr.hom.mapArrows.left ≫ GS.source.left ≫ k := by
    intro Z k; rw [← Category.assoc, ← hmapSrcRr, Category.assoc]
  have hmapTgtRrA : ∀ {Z : Scheme.{u}} (k : GS.objects.left ⟶ Z),
      Rr.groupoid.target.left ≫ Rr.hom.mapObjects.left ≫ k =
        Rr.hom.mapArrows.left ≫ GS.target.left ≫ k := by
    intro Z k; rw [← Category.assoc, ← hmapTgtRr, Category.assoc]
  have habRr : srcRr ≫ g = bRr ≫ s := by
    simp only [hsrcRr, hbRr, Category.assoc, hkey, hmapSrcRrA, hs, hGs]
  have hbcRr : bRr ≫ t = tgtRr ≫ g := by
    simp only [htgtRr, hbRr, Category.assoc, hkey, hmapTgtRrA, ht, hGt]
  obtain ⟨ψ, ⟨hψs, hψt, hψj⟩, hψuniq⟩ := hpull srcRr bRr tgtRr habRr hbcRr
  let TO : Over (CategoryTheory.Limits.terminal Scheme.{u}) :=
    Over.mk (CategoryTheory.Limits.terminal.from R')
  let sO : TO ⟶ Rr.groupoid.objects :=
    Over.homMk (s' ≫ eqToHom hUo'.symm ≫ (eqToHom Rr.objects_eq.symm).left)
      (CategoryTheory.Limits.terminal.hom_ext _ _)
  let tO : TO ⟶ Rr.groupoid.objects :=
    Over.homMk (t' ≫ eqToHom hUo'.symm ≫ (eqToHom Rr.objects_eq.symm).left)
      (CategoryTheory.Limits.terminal.hom_ext _ _)
  let aO : TO ⟶ GS.arrows :=
    Over.homMk (jR ≫ eqToHom ha.symm) (CategoryTheory.Limits.terminal.hom_ext _ _)
  have hsOleft : sO.left = s' ≫ eqToHom hUo'.symm ≫ (eqToHom Rr.objects_eq.symm).left := rfl
  have htOleft : tO.left = t' ≫ eqToHom hUo'.symm ≫ (eqToHom Rr.objects_eq.symm).left := rfl
  have haOleft : aO.left = jR ≫ eqToHom ha.symm := rfl
  have hsO : sO ≫ Rr.hom.mapObjects = aO ≫ GS.source := by
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, hsOleft, haOleft]
    apply (cancel_mono (eqToHom ho)).1
    simp only [Category.assoc, hmapObj, hcObj, hgO, hcUo, hs, hcHa, hGs, ← hjS,
      Category.id_comp]
  have htO : tO ≫ Rr.hom.mapObjects = aO ≫ GS.target := by
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, htOleft, haOleft]
    apply (cancel_mono (eqToHom ho)).1
    simp only [Category.assoc, hmapObj, hcObj, hgO, hcUo, ht, hcHa, hGt, ← hjT,
      Category.id_comp]
  let ψinv : R' ⟶ Rr.groupoid.arrows.left :=
    (Rr.lift sO tO aO hsO htO).left
  have hψinv_src : ψinv ≫ Rr.groupoid.source.left = sO.left := by
    have h := congrArg Over.Hom.left (Rr.lift_source sO tO aO hsO htO)
    simp only [Over.comp_left] at h
    exact h
  have hψinv_tgt : ψinv ≫ Rr.groupoid.target.left = tO.left := by
    have h := congrArg Over.Hom.left (Rr.lift_target sO tO aO hsO htO)
    simp only [Over.comp_left] at h
    exact h
  have hψinv_arr : ψinv ≫ Rr.hom.mapArrows.left = aO.left := by
    have h := congrArg Over.Hom.left (Rr.lift_arrow sO tO aO hsO htO)
    simp only [Over.comp_left] at h
    exact h
  have hψinv_srcRr : ψinv ≫ srcRr = s' := by
    calc ψinv ≫ srcRr = sO.left ≫ eRrU := by
          rw [hsrcRr, ← Category.assoc, hψinv_src]
      _ = s' := by
          simp only [hsOleft, heRrU, Category.assoc, hcObj, hcancelUo, Category.comp_id]
  have hψinv_tgtRr : ψinv ≫ tgtRr = t' := by
    calc ψinv ≫ tgtRr = tO.left ≫ eRrU := by
          rw [htgtRr, ← Category.assoc, hψinv_tgt]
      _ = t' := by
          simp only [htOleft, heRrU, Category.assoc, hcObj, hcancelUo, Category.comp_id]
  have hψinv_bRr : ψinv ≫ bRr = jR := by
    calc ψinv ≫ bRr = aO.left ≫ eqToHom ha := by rw [hbRr, ← Category.assoc, hψinv_arr]
      _ = jR := by simp only [haOleft, Category.assoc, hcancelHa, Category.comp_id]
  have hψinv_ψ : ψinv ≫ ψ = 𝟙 R' := by
    obtain ⟨m0, -, huniq⟩ := hpull s' jR t' hjS.symm hjT
    have e1 : ψinv ≫ ψ = m0 := huniq _ ⟨by
      rw [Category.assoc, hψs]; exact hψinv_srcRr, by
      rw [Category.assoc, hψt]; exact hψinv_tgtRr, by
      rw [Category.assoc, hψj]; exact hψinv_bRr⟩
    have e2 : (𝟙 R') = m0 := huniq _ ⟨by simp, by simp, by simp⟩
    rw [e1, e2]
  have hψsA : ∀ {Z : Scheme.{u}} (k : U' ⟶ Z), ψ ≫ s' ≫ k = srcRr ≫ k := by
    intro Z k; rw [← Category.assoc, hψs]
  have hψtA : ∀ {Z : Scheme.{u}} (k : U' ⟶ Z), ψ ≫ t' ≫ k = tgtRr ≫ k := by
    intro Z k; rw [← Category.assoc, hψt]
  have hψjA : ∀ {Z : Scheme.{u}} (k : R ⟶ Z), ψ ≫ jR ≫ k = bRr ≫ k := by
    intro Z k; rw [← Category.assoc, hψj]
  have hψinv_srcA : ∀ {Z : Scheme.{u}} (k : Rr.groupoid.objects.left ⟶ Z),
      ψinv ≫ Rr.groupoid.source.left ≫ k = sO.left ≫ k := by
    intro Z k; rw [← Category.assoc, hψinv_src]
  have hψinv_tgtA : ∀ {Z : Scheme.{u}} (k : Rr.groupoid.objects.left ⟶ Z),
      ψinv ≫ Rr.groupoid.target.left ≫ k = tO.left ≫ k := by
    intro Z k; rw [← Category.assoc, hψinv_tgt]
  have hψinv_arrA : ∀ {Z : Scheme.{u}} (k : GS.arrows.left ⟶ Z),
      ψinv ≫ Rr.hom.mapArrows.left ≫ k = aO.left ≫ k := by
    intro Z k; rw [← Category.assoc, hψinv_arr]
  have hψ_ψinv : ψ ≫ ψinv = 𝟙 Rr.groupoid.arrows.left := by
    have key := Rr.hom_ext (T := Over.mk (CategoryTheory.Limits.terminal.from
        Rr.groupoid.arrows.left))
      (f := Over.homMk (ψ ≫ ψinv) (CategoryTheory.Limits.terminal.hom_ext _ _))
      (h := Over.homMk (𝟙 Rr.groupoid.arrows.left)
        (CategoryTheory.Limits.terminal.hom_ext _ _))
      (by
        apply Over.OverMorphism.ext
        simp only [Over.comp_left, Over.homMk_left, Over.id_left, Category.id_comp]
        calc (ψ ≫ ψinv) ≫ Rr.groupoid.source.left = ψ ≫ sO.left := by
              rw [Category.assoc, hψinv_src]
          _ = srcRr ≫ eqToHom hUo'.symm ≫ (eqToHom Rr.objects_eq.symm).left := by
              rw [hsOleft, ← Category.assoc, hψs]
          _ = Rr.groupoid.source.left := by
              simp only [hsrcRr, heRrU, Category.assoc, hcUo', hcancelObj',
                Category.comp_id])
      (by
        apply Over.OverMorphism.ext
        simp only [Over.comp_left, Over.homMk_left, Over.id_left, Category.id_comp]
        calc (ψ ≫ ψinv) ≫ Rr.groupoid.target.left = ψ ≫ tO.left := by
              rw [Category.assoc, hψinv_tgt]
          _ = tgtRr ≫ eqToHom hUo'.symm ≫ (eqToHom Rr.objects_eq.symm).left := by
              rw [htOleft, ← Category.assoc, hψt]
          _ = Rr.groupoid.target.left := by
              simp only [htgtRr, heRrU, Category.assoc, hcUo', hcancelObj',
                Category.comp_id])
      (by
        apply Over.OverMorphism.ext
        simp only [Over.comp_left, Over.homMk_left, Over.id_left, Category.id_comp]
        calc (ψ ≫ ψinv) ≫ Rr.hom.mapArrows.left = ψ ≫ aO.left := by
              rw [Category.assoc, hψinv_arr]
          _ = bRr ≫ eqToHom ha.symm := by rw [haOleft, ← Category.assoc, hψj]
          _ = Rr.hom.mapArrows.left := by
              simp only [hbRr, Category.assoc, hcancelHa', Category.comp_id])
    simpa using congrArg Over.Hom.left key
  let ι : H.arrows.left ⟶ R' := φ.mapArrows.left ≫ ψ
  have hφobjLeft : φ.mapObjects.left = (eqToHom hobj).left := by rw [hφobj]
  have hφobjLeftA : ∀ {Z : Scheme.{u}} (k : Rr.groupoid.objects.left ⟶ Z),
      φ.mapObjects.left ≫ k = (eqToHom hobj).left ≫ k := by
    intro Z k; rw [hφobjLeft]
  have hφsrc : φ.mapArrows.left ≫ Rr.groupoid.source.left =
      H.source.left ≫ φ.mapObjects.left := by
    have h := congrArg Over.Hom.left φ.map_source
    simp only [Over.comp_left] at h
    exact h
  have hφtgt : φ.mapArrows.left ≫ Rr.groupoid.target.left =
      H.target.left ≫ φ.mapObjects.left := by
    have h := congrArg Over.Hom.left φ.map_target
    simp only [Over.comp_left] at h
    exact h
  have hφsrcA : ∀ {Z : Scheme.{u}} (k : Rr.groupoid.objects.left ⟶ Z),
      φ.mapArrows.left ≫ Rr.groupoid.source.left ≫ k =
        H.source.left ≫ φ.mapObjects.left ≫ k := by
    intro Z k; rw [← Category.assoc, hφsrc, Category.assoc]
  have hφtgtA : ∀ {Z : Scheme.{u}} (k : Rr.groupoid.objects.left ⟶ Z),
      φ.mapArrows.left ≫ Rr.groupoid.target.left ≫ k =
        H.target.left ≫ φ.mapObjects.left ≫ k := by
    intro Z k; rw [← Category.assoc, hφtgt, Category.assoc]
  have heH : eH = (eqToHom hobj).left ≫ eRrU := rfl
  have hsrcH : srcH = H.source.left ≫ eH := rfl
  have htgtH : tgtH = H.target.left ≫ eH := rfl
  have hcancelObjH : (eqToHom hobj.symm).left ≫ (eqToHom hobj).left =
      𝟙 Rr.groupoid.objects.left := by
    rw [← Over.comp_left, eqToHom_trans]; simp
  have hcObjH : ∀ {Z : Scheme.{u}} (k : Rr.groupoid.objects.left ⟶ Z),
      (eqToHom hobj.symm).left ≫ (eqToHom hobj).left ≫ k = k := by
    intro Z k; rw [← Category.assoc, hcancelObjH, Category.id_comp]
  have heHinv : eHinv = eqToHom hUo'.symm ≫ (eqToHom Rr.objects_eq.symm).left ≫
      (eqToHom hobj.symm).left := rfl
  have heHinv_eH : eHinv ≫ eH = 𝟙 U' := by
    simp only [heHinv, heH, heRrU, Category.assoc, hcObjH, hcObj, hcancelUo,
      Category.comp_id]
  have hιoi : IsOpenImmersion ι := by
    haveI : IsIso ψ := ⟨⟨ψinv, hψ_ψinv, hψinv_ψ⟩⟩
    show IsOpenImmersion (φ.mapArrows.left ≫ ψ)
    infer_instance
  have hιjR : ι ≫ jR = φ.mapArrows.left ≫ bRr := by
    show φ.mapArrows.left ≫ ψ ≫ jR = φ.mapArrows.left ≫ bRr
    rw [hψj]
  have hιjRA : ∀ {Z : Scheme.{u}} (k : R ⟶ Z),
      ι ≫ jR ≫ k = φ.mapArrows.left ≫ Rr.hom.mapArrows.left ≫ eqToHom ha ≫ k := by
    intro Z k
    rw [← Category.assoc, hιjR, hbRr, Category.assoc, Category.assoc]
  have huniqR' : ∀ {T : Scheme.{u}} {a : T ⟶ U'} {b : T ⟶ R} {c : T ⟶ U'}
      (hab : a ≫ g = b ≫ s) (hbc : b ≫ t = c ≫ g) {m1 m2 : T ⟶ R'},
      m1 ≫ s' = a → m1 ≫ t' = c → m1 ≫ jR = b →
      m2 ≫ s' = a → m2 ≫ t' = c → m2 ≫ jR = b → m1 = m2 := by
    intro T a b c hab hbc m1 m2 h1s h1t h1j h2s h2t h2j
    obtain ⟨m0, hm0, huniq⟩ := hpull a b c hab hbc
    have e1 : m1 = m0 := huniq m1 ⟨h1s, h1t, h1j⟩
    have e2 : m2 = m0 := huniq m2 ⟨h2s, h2t, h2j⟩
    rw [e1, e2]
  have hιs : ι ≫ s' = srcH := by
    calc ι ≫ s' = φ.mapArrows.left ≫ srcRr := by
          show φ.mapArrows.left ≫ ψ ≫ s' = φ.mapArrows.left ≫ srcRr
          rw [hψs]
      _ = srcH := by
          simp only [hsrcRr, heH, hsrcH, Category.assoc, hφsrcA, hφobjLeftA]
  have hιt : ι ≫ t' = tgtH := by
    calc ι ≫ t' = φ.mapArrows.left ≫ tgtRr := by
          show φ.mapArrows.left ≫ ψ ≫ t' = φ.mapArrows.left ≫ tgtRr
          rw [hψt]
      _ = tgtH := by
          simp only [htgtRr, heH, htgtH, Category.assoc, hφtgtA, hφobjLeftA]
  let unitP : U' ⟶ H.arrows.left := eHinv ≫ H.identity.left
  let invP : H.arrows.left ⟶ H.arrows.left := H.inverse.left
  have hunitPdef : unitP = eHinv ≫ H.identity.left := rfl
  have hinvPdef : invP = H.inverse.left := rfl
  have hφid : H.identity.left ≫ φ.mapArrows.left =
      φ.mapObjects.left ≫ Rr.groupoid.identity.left := by
    have h := congrArg Over.Hom.left φ.map_identity
    simp only [Over.comp_left] at h
    exact h.symm
  have hφidA : ∀ {Z : Scheme.{u}} (k : Rr.groupoid.arrows.left ⟶ Z),
      H.identity.left ≫ φ.mapArrows.left ≫ k =
        φ.mapObjects.left ≫ Rr.groupoid.identity.left ≫ k := by
    intro Z k; rw [← Category.assoc, hφid, Category.assoc]
  have hRrid : Rr.groupoid.identity.left ≫ Rr.hom.mapArrows.left ≫ eqToHom ha =
      Rr.hom.mapObjects.left ≫ eqToHom ho ≫ G.unit := by
    have h1 : Rr.groupoid.identity.left ≫ Rr.hom.mapArrows.left =
        Rr.hom.mapObjects.left ≫ GS.identity.left := by
      have h := congrArg Over.Hom.left Rr.hom.map_identity
      simp only [Over.comp_left] at h
      exact h.symm
    calc Rr.groupoid.identity.left ≫ Rr.hom.mapArrows.left ≫ eqToHom ha =
          Rr.hom.mapObjects.left ≫ GS.identity.left ≫ eqToHom ha := by
          rw [← Category.assoc, h1, Category.assoc]
      _ = Rr.hom.mapObjects.left ≫ eqToHom ho ≫ G.unit := by
          rw [← hunit]
  have hmapObjA : ∀ {Z : Scheme.{u}} (k : GS.objects.left ⟶ Z),
      Rr.hom.mapObjects.left ≫ k = (eqToHom Rr.objects_eq).left ≫ gO.left ≫ k := by
    intro Z k; rw [← Category.assoc, hmapObj]
  have hgOA : ∀ {Z : Scheme.{u}} (k : U ⟶ Z),
      gO.left ≫ eqToHom ho ≫ k = eqToHom hUo' ≫ g ≫ k := by
    intro Z k; rw [← Category.assoc, hgO, Category.assoc]
  have hidSrcA : ∀ {Z : Scheme.{u}} (k : H.objects.left ⟶ Z),
      H.identity.left ≫ H.source.left ≫ k = k := by
    intro Z k; rw [← Category.assoc, Stacks.Groupoids.identity_left_comp_source_left H,
      Category.id_comp]
  have hidTgtA : ∀ {Z : Scheme.{u}} (k : H.objects.left ⟶ Z),
      H.identity.left ≫ H.target.left ≫ k = k := by
    intro Z k; rw [← Category.assoc, Stacks.Groupoids.identity_left_comp_target_left H,
      Category.id_comp]
  have hunitP : unitP ≫ ι = GR'.unit := by
    apply huniqR' (a := 𝟙 U') (b := g ≫ G.unit) (c := 𝟙 U')
    · rw [Category.id_comp, Category.assoc, ← hGs, G.unit_source, Category.comp_id]
    · rw [Category.id_comp, Category.assoc, ← hGt, G.unit_target, Category.comp_id]
    · calc (unitP ≫ ι) ≫ s' = unitP ≫ srcH := by rw [Category.assoc, hιs]
        _ = eHinv ≫ eH := by
            simp only [hunitPdef, hsrcH, Category.assoc, hidSrcA]
        _ = 𝟙 U' := heHinv_eH
    · calc (unitP ≫ ι) ≫ t' = unitP ≫ tgtH := by rw [Category.assoc, hιt]
        _ = eHinv ≫ eH := by
            simp only [hunitPdef, htgtH, Category.assoc, hidTgtA]
        _ = 𝟙 U' := heHinv_eH
    · calc (unitP ≫ ι) ≫ jR = unitP ≫ φ.mapArrows.left ≫ bRr := by
            rw [Category.assoc, hιjR]
        _ = g ≫ G.unit := by
            simp only [hunitPdef, hbRr, Category.assoc, hφidA, hφobjLeftA, hRrid,
              hmapObjA, heHinv, hcObjH, hcObj, hgOA, hcUo]
    · rw [← hGRs, GR'.unit_source]
    · rw [← hGRt, GR'.unit_target]
    · exact hunitT
  have hφinv : H.inverse.left ≫ φ.mapArrows.left =
      φ.mapArrows.left ≫ Rr.groupoid.inverse.left := by
    have h := congrArg Over.Hom.left φ.map_inverse
    simp only [Over.comp_left] at h
    exact h.symm
  have hφinvA : ∀ {Z : Scheme.{u}} (k : Rr.groupoid.arrows.left ⟶ Z),
      H.inverse.left ≫ φ.mapArrows.left ≫ k =
        φ.mapArrows.left ≫ Rr.groupoid.inverse.left ≫ k := by
    intro Z k; rw [← Category.assoc, hφinv, Category.assoc]
  have hRrhinv : Rr.groupoid.inverse.left ≫ Rr.hom.mapArrows.left ≫ eqToHom ha =
      Rr.hom.mapArrows.left ≫ eqToHom ha ≫ G.inverse := by
    have h1 : Rr.groupoid.inverse.left ≫ Rr.hom.mapArrows.left =
        Rr.hom.mapArrows.left ≫ GS.inverse.left := by
      have h := congrArg Over.Hom.left Rr.hom.map_inverse
      simp only [Over.comp_left] at h
      exact h.symm
    calc Rr.groupoid.inverse.left ≫ Rr.hom.mapArrows.left ≫ eqToHom ha =
          Rr.hom.mapArrows.left ≫ GS.inverse.left ≫ eqToHom ha := by
          rw [← Category.assoc, h1, Category.assoc]
      _ = Rr.hom.mapArrows.left ≫ eqToHom ha ≫ G.inverse := by
          rw [hinv]
  have hHinvSrcA : ∀ {Z : Scheme.{u}} (k : H.objects.left ⟶ Z),
      H.inverse.left ≫ H.source.left ≫ k = H.target.left ≫ k := by
    intro Z k
    have h : H.inverse.left ≫ H.source.left = H.target.left := by
      have hh := congrArg Over.Hom.left H.source_inverse
      simpa only [Over.comp_left] using hh
    rw [← Category.assoc, h]
  have hHinvTgtA : ∀ {Z : Scheme.{u}} (k : H.objects.left ⟶ Z),
      H.inverse.left ≫ H.target.left ≫ k = H.source.left ≫ k := by
    intro Z k
    have h : H.inverse.left ≫ H.target.left = H.source.left := by
      have hh := congrArg Over.Hom.left H.target_inverse
      simpa only [Over.comp_left] using hh
    rw [← Category.assoc, h]
  have hinvP : invP ≫ ι = ι ≫ GR'.inverse := by
    have habInv : tgtH ≫ g = (ι ≫ jR ≫ G.inverse) ≫ s := by
      calc tgtH ≫ g = ι ≫ jR ≫ t := by rw [← hιt, Category.assoc, ← hjT]
        _ = (ι ≫ jR ≫ G.inverse) ≫ s := by
            simp only [Category.assoc, ← hGs, G.inverse_source, hGt]
    have hbcInv : (ι ≫ jR ≫ G.inverse) ≫ t = srcH ≫ g := by
      simp only [Category.assoc, ← hGt, G.inverse_target, hGs, ← hιs, ← hjS]
    apply huniqR' (a := tgtH) (b := ι ≫ jR ≫ G.inverse) (c := srcH) habInv hbcInv
    · calc (invP ≫ ι) ≫ s' = invP ≫ srcH := by rw [Category.assoc, hιs]
        _ = tgtH := by
            simp only [hinvPdef, hsrcH, htgtH, Category.assoc, hHinvSrcA]
    · calc (invP ≫ ι) ≫ t' = invP ≫ tgtH := by rw [Category.assoc, hιt]
        _ = srcH := by
            simp only [hinvPdef, htgtH, hsrcH, Category.assoc, hHinvTgtA]
    · calc (invP ≫ ι) ≫ jR = invP ≫ φ.mapArrows.left ≫ bRr := by
            rw [Category.assoc, hιjR]
        _ = ι ≫ jR ≫ G.inverse := by
            simp only [hinvPdef, hbRr, Category.assoc, hφinvA, hRrhinv, hιjRA]
    · rw [Category.assoc, ← hGRs, GR'.inverse_source, hGRt]
      exact hιt
    · rw [Category.assoc, ← hGRt, GR'.inverse_target, hGRs]
      exact hιs
    · rw [Category.assoc, hinvT]
  let c1 : pullback tgtH srcH ⟶ pullback H.source.left H.target.left :=
    pullback.lift (pullback.snd tgtH srcH) (pullback.fst tgtH srcH) (by
      apply (cancel_mono eH).1
      calc (pullback.snd tgtH srcH ≫ H.source.left) ≫ eH =
            pullback.snd tgtH srcH ≫ srcH := by simp only [hsrcH, Category.assoc]
        _ = pullback.fst tgtH srcH ≫ tgtH := pullback.condition.symm
        _ = (pullback.fst tgtH srcH ≫ H.target.left) ≫ eH := by
            simp only [htgtH, Category.assoc])
  let compP : pullback tgtH srcH ⟶ H.arrows.left :=
    c1 ≫ (Stacks.AlgebraicGeometry.overPullbackLeftIso H.source H.target).inv ≫ H.comp.left
  have hcompPdef : compP = c1 ≫ (Stacks.AlgebraicGeometry.overPullbackLeftIso H.source
      H.target).inv ≫ H.comp.left := rfl
  have hc1fst : c1 ≫ pullback.fst H.source.left H.target.left =
      pullback.snd tgtH srcH := pullback.lift_fst _ _ _
  have hc1snd : c1 ≫ pullback.snd H.source.left H.target.left =
      pullback.fst tgtH srcH := pullback.lift_snd _ _ _
  have hGScomp : ∀ {T : Scheme.{u}} (x y : T ⟶ GS.arrows.left)
      (w : x ≫ GS.source.left = y ≫ GS.target.left),
      (pullback.lift ((Over.homMk x (CategoryTheory.Limits.terminal.hom_ext _ _) :
      Over.mk (CategoryTheory.Limits.terminal.from T) ⟶ GS.arrows))
          ((Over.homMk y (CategoryTheory.Limits.terminal.hom_ext _ _) :
      Over.mk (CategoryTheory.Limits.terminal.from T) ⟶ GS.arrows))
          (by
            apply Over.OverMorphism.ext
            simp only [Over.comp_left, Over.homMk_left]
            exact w) ≫ GS.comp).left ≫ eqToHom ha =
        pullback.lift (y ≫ eqToHom ha) (x ≫ eqToHom ha)
          (by
            calc (y ≫ eqToHom ha) ≫ G.target = y ≫ GS.target.left ≫ eqToHom ho := by
                  rw [Category.assoc, ← ht]
              _ = x ≫ GS.source.left ≫ eqToHom ho := by
                    rw [← Category.assoc, ← w, Category.assoc]
              _ = (x ≫ eqToHom ha) ≫ G.source := by rw [hs, hGs, Category.assoc]) ≫
          G.composition := by
    intro T x y w
    have hliftiso : (pullback.lift ((Over.homMk x (CategoryTheory.Limits.terminal.hom_ext _ _) :
      Over.mk (CategoryTheory.Limits.terminal.from T) ⟶ GS.arrows))
        ((Over.homMk y (CategoryTheory.Limits.terminal.hom_ext _ _) :
      Over.mk (CategoryTheory.Limits.terminal.from T) ⟶ GS.arrows))
        (by
          apply Over.OverMorphism.ext
          simp only [Over.comp_left, Over.homMk_left]
          exact w)).left ≫ (Stacks.AlgebraicGeometry.overPullbackLeftIso GS.source GS.target).hom =
        pullback.lift x y w := by
      apply pullback.hom_ext
      · rw [Category.assoc, Stacks.AlgebraicGeometry.overPullbackLeftIso_hom_fst]
        have hh := congrArg Over.Hom.left (pullback.lift_fst
          ((Over.homMk x (CategoryTheory.Limits.terminal.hom_ext _ _) :
      Over.mk (CategoryTheory.Limits.terminal.from T) ⟶ GS.arrows))
          ((Over.homMk y (CategoryTheory.Limits.terminal.hom_ext _ _) :
      Over.mk (CategoryTheory.Limits.terminal.from T) ⟶ GS.arrows))
          (by
            apply Over.OverMorphism.ext
            simp only [Over.comp_left, Over.homMk_left]
            exact w))
        simp only [Over.comp_left, Over.homMk_left] at hh
        rw [pullback.lift_fst]
        exact hh
      · rw [Category.assoc, Stacks.AlgebraicGeometry.overPullbackLeftIso_hom_snd]
        have hh := congrArg Over.Hom.left (pullback.lift_snd
          ((Over.homMk x (CategoryTheory.Limits.terminal.hom_ext _ _) :
      Over.mk (CategoryTheory.Limits.terminal.from T) ⟶ GS.arrows))
          ((Over.homMk y (CategoryTheory.Limits.terminal.hom_ext _ _) :
      Over.mk (CategoryTheory.Limits.terminal.from T) ⟶ GS.arrows))
          (by
            apply Over.OverMorphism.ext
            simp only [Over.comp_left, Over.homMk_left]
            exact w))
        simp only [Over.comp_left, Over.homMk_left] at hh
        rw [pullback.lift_snd]
        exact hh
    have hlift2 : pullback.lift x y w ≫ pullback.lift
        (pullback.snd GS.source.left GS.target.left ≫ eqToHom ha)
        (pullback.fst GS.source.left GS.target.left ≫ eqToHom ha)
        (by
          calc (pullback.snd GS.source.left GS.target.left ≫ eqToHom ha) ≫ G.target =
                pullback.snd GS.source.left GS.target.left ≫ GS.target.left ≫
                  eqToHom ho := by rw [Category.assoc, ← ht]
            _ = pullback.fst GS.source.left GS.target.left ≫ GS.source.left ≫
                  eqToHom ho := by
                rw [← Category.assoc, ← pullback.condition, Category.assoc]
            _ = (pullback.fst GS.source.left GS.target.left ≫ eqToHom ha) ≫
                  G.source := by rw [hs, Category.assoc]) =
        pullback.lift (y ≫ eqToHom ha) (x ≫ eqToHom ha)
          (by
            calc (y ≫ eqToHom ha) ≫ G.target = y ≫ GS.target.left ≫ eqToHom ho := by
                  rw [Category.assoc, ← ht]
              _ = x ≫ GS.source.left ≫ eqToHom ho := by
                    rw [← Category.assoc, ← w, Category.assoc]
              _ = (x ≫ eqToHom ha) ≫ G.source := by rw [hs, hGs, Category.assoc]) := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc]
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    calc (pullback.lift ((Over.homMk x (CategoryTheory.Limits.terminal.hom_ext _ _) :
      Over.mk (CategoryTheory.Limits.terminal.from T) ⟶ GS.arrows))
          ((Over.homMk y (CategoryTheory.Limits.terminal.hom_ext _ _) :
      Over.mk (CategoryTheory.Limits.terminal.from T) ⟶ GS.arrows))
          (by
            apply Over.OverMorphism.ext
            simp only [Over.comp_left, Over.homMk_left]
            exact w) ≫ GS.comp).left ≫ eqToHom ha =
          (pullback.lift ((Over.homMk x (CategoryTheory.Limits.terminal.hom_ext _ _) :
      Over.mk (CategoryTheory.Limits.terminal.from T) ⟶ GS.arrows))
            ((Over.homMk y (CategoryTheory.Limits.terminal.hom_ext _ _) :
      Over.mk (CategoryTheory.Limits.terminal.from T) ⟶ GS.arrows))
            (by
              apply Over.OverMorphism.ext
              simp only [Over.comp_left, Over.homMk_left]
              exact w)).left ≫ GS.comp.left ≫ eqToHom ha := by
          rw [Over.comp_left, Category.assoc]
      _ = pullback.lift (y ≫ eqToHom ha) (x ≫ eqToHom ha)
            (by
              calc (y ≫ eqToHom ha) ≫ G.target = y ≫ GS.target.left ≫ eqToHom ho := by
                    rw [Category.assoc, ← ht]
                _ = x ≫ GS.source.left ≫ eqToHom ho := by
                    rw [← Category.assoc, ← w, Category.assoc]
                _ = (x ≫ eqToHom ha) ≫ G.source := by rw [hs, hGs, Category.assoc]) ≫
            G.composition := by
          rw [hcomp, ← Category.assoc, ← Category.assoc, hliftiso]
          exact congrArg (· ≫ G.composition) hlift2
  have hcompP : ∀ {T : Scheme.{u}} (p q : T ⟶ H.arrows.left)
      (h : p ≫ tgtH = q ≫ srcH),
      pullback.lift p q h ≫ compP ≫ ι =
        pullback.lift (p ≫ ι) (q ≫ ι)
          (by simpa only [Category.assoc, hGRt, hGRs, hιt, hιs] using h) ≫
          GR'.composition := by
    intro T p q h
    have h'' : (p ≫ ι) ≫ GR'.target = (q ≫ ι) ≫ GR'.source := by
      simpa only [Category.assoc, hGRt, hGRs, hιt, hιs] using h
    obtain ⟨hwG, hwGeq⟩ := hcompT (p ≫ ι) (q ≫ ι) h''
    let TT : Over (CategoryTheory.Limits.terminal Scheme.{u}) :=
      Over.mk (CategoryTheory.Limits.terminal.from T)
    let qO : TT ⟶ H.arrows :=
      Over.homMk q (CategoryTheory.Limits.terminal.hom_ext _ _)
    let pO : TT ⟶ H.arrows :=
      Over.homMk p (CategoryTheory.Limits.terminal.hom_ext _ _)
    have hqOleft : qO.left = q := rfl
    have hpOleft : pO.left = p := rfl
    have hwO : qO ≫ H.source = pO ≫ H.target := by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, hqOleft, hpOleft]
      apply (cancel_mono eH).1
      simp only [Category.assoc]
      exact h.symm
    have hw' : q ≫ H.source.left = p ≫ H.target.left := by
      have hh := congrArg Over.Hom.left hwO
      simp only [Over.comp_left, hqOleft, hpOleft] at hh
      exact hh
    have hliftc1 : pullback.lift p q h ≫ c1 = pullback.lift q p hw' := by
      apply pullback.hom_ext
      · simp only [Category.assoc, hc1fst, pullback.lift_snd, pullback.lift_snd_assoc,
          pullback.lift_fst]
      · simp only [Category.assoc, hc1snd, pullback.lift_fst, pullback.lift_fst_assoc,
          pullback.lift_snd]
    have hliftinv : pullback.lift q p hw' ≫
        (Stacks.AlgebraicGeometry.overPullbackLeftIso H.source H.target).inv =
        (pullback.lift qO pO hwO).left := by
      have hOver : Over.homMk (pullback.lift q p hw' ≫
          (Stacks.AlgebraicGeometry.overPullbackLeftIso H.source H.target).inv)
          (CategoryTheory.Limits.terminal.hom_ext _ _) =
          pullback.lift qO pO hwO := by
        apply pullback.hom_ext
        · apply Over.OverMorphism.ext
          have hh := congrArg Over.Hom.left (pullback.lift_fst qO pO hwO)
          simp only [Over.comp_left, hqOleft] at hh
          simp only [Over.comp_left, Over.homMk_left, Category.assoc,
            Stacks.AlgebraicGeometry.overPullbackLeftIso_inv_fst, pullback.lift_fst]
          exact hqOleft.symm
        · apply Over.OverMorphism.ext
          have hh := congrArg Over.Hom.left (pullback.lift_snd qO pO hwO)
          simp only [Over.comp_left, hpOleft] at hh
          simp only [Over.comp_left, Over.homMk_left, Category.assoc,
            Stacks.AlgebraicGeometry.overPullbackLeftIso_inv_snd, pullback.lift_snd]
          exact hpOleft.symm
      exact congrArg Over.Hom.left hOver
    have hkeyLift : pullback.lift p q h ≫ compP =
        (pullback.lift qO pO hwO ≫ H.comp).left := by
      rw [hcompPdef, ← Category.assoc, hliftc1, ← Category.assoc, hliftinv,
        Over.comp_left]
    have hkeyLiftA : ∀ {Z : Scheme.{u}} (k : H.arrows.left ⟶ Z),
        pullback.lift p q h ≫ compP ≫ k =
          (pullback.lift qO pO hwO ≫ H.comp).left ≫ k := by
      intro Z k; rw [← Category.assoc, hkeyLift]
    have hcompSrc : (pullback.lift qO pO hwO ≫ H.comp).left ≫ H.source.left =
        p ≫ H.source.left := by
      have hh := congrArg Over.Hom.left H.source_comp
      simp only [Over.comp_left] at hh
      have hh2 := congrArg Over.Hom.left (pullback.lift_snd qO pO hwO)
      simp only [Over.comp_left, hpOleft] at hh2
      calc (pullback.lift qO pO hwO ≫ H.comp).left ≫ H.source.left =
            (pullback.lift qO pO hwO).left ≫ H.comp.left ≫ H.source.left := by
            rw [Over.comp_left, Category.assoc]
        _ = p ≫ H.source.left := by rw [hh, ← Category.assoc, hh2]
    have hcompTgt : (pullback.lift qO pO hwO ≫ H.comp).left ≫ H.target.left =
        q ≫ H.target.left := by
      have hh := congrArg Over.Hom.left H.target_comp
      simp only [Over.comp_left] at hh
      have hh2 := congrArg Over.Hom.left (pullback.lift_fst qO pO hwO)
      simp only [Over.comp_left, hqOleft] at hh2
      calc (pullback.lift qO pO hwO ≫ H.comp).left ≫ H.target.left =
            (pullback.lift qO pO hwO).left ≫ H.comp.left ≫ H.target.left := by
            rw [Over.comp_left, Category.assoc]
        _ = q ≫ H.target.left := by rw [hh, ← Category.assoc, hh2]
    have hcompSrcA : ∀ {Z : Scheme.{u}} (k : H.objects.left ⟶ Z),
        (pullback.lift qO pO hwO ≫ H.comp).left ≫ H.source.left ≫ k =
          p ≫ H.source.left ≫ k := by
      intro Z k; rw [← Category.assoc, hcompSrc, Category.assoc]
    have hcompTgtA : ∀ {Z : Scheme.{u}} (k : H.objects.left ⟶ Z),
        (pullback.lift qO pO hwO ≫ H.comp).left ≫ H.target.left ≫ k =
          q ≫ H.target.left ≫ k := by
      intro Z k; rw [← Category.assoc, hcompTgt, Category.assoc]
    have hwφ : (qO ≫ φ.mapArrows) ≫ Rr.groupoid.source =
        (pO ≫ φ.mapArrows) ≫ Rr.groupoid.target := by
      have hwOA : ∀ {Z : Over (CategoryTheory.Limits.terminal Scheme.{u})}
          (k : H.objects ⟶ Z), qO ≫ H.source ≫ k = pO ≫ H.target ≫ k := by
        intro Z k; rw [← Category.assoc, hwO, Category.assoc]
      simp only [Category.assoc, φ.map_source, φ.map_target, hwOA]
    have hφcomp : (pullback.lift qO pO hwO ≫ H.comp).left ≫ φ.mapArrows.left =
        (pullback.lift (qO ≫ φ.mapArrows) (pO ≫ φ.mapArrows) hwφ ≫
          Rr.groupoid.comp).left := by
      have hh := congrArg Over.Hom.left (φ.map_comp TT qO pO hwO hwφ)
      simp only [Over.comp_left] at hh
      exact hh
    have hφcompA : ∀ {Z : Scheme.{u}} (k : Rr.groupoid.arrows.left ⟶ Z),
        (pullback.lift qO pO hwO ≫ H.comp).left ≫ φ.mapArrows.left ≫ k =
          (pullback.lift (qO ≫ φ.mapArrows) (pO ≫ φ.mapArrows) hwφ ≫
            Rr.groupoid.comp).left ≫ k := by
      intro Z k; rw [← Category.assoc, hφcomp]
    have hwGS : ((qO ≫ φ.mapArrows) ≫ Rr.hom.mapArrows) ≫ GS.source =
        ((pO ≫ φ.mapArrows) ≫ Rr.hom.mapArrows) ≫ GS.target := by
      have hwφA : ∀ {Z : Over (CategoryTheory.Limits.terminal Scheme.{u})}
          (k : Rr.groupoid.objects ⟶ Z),
          qO ≫ φ.mapArrows ≫ Rr.groupoid.source ≫ k =
            pO ≫ φ.mapArrows ≫ Rr.groupoid.target ≫ k := by
        intro Z k
        rw [← Category.assoc, ← Category.assoc, hwφ, Category.assoc, Category.assoc]
      simp only [Category.assoc, Rr.hom.map_source, Rr.hom.map_target, hwφA]
    have hRrcomp : (pullback.lift (qO ≫ φ.mapArrows) (pO ≫ φ.mapArrows) hwφ ≫
        Rr.groupoid.comp).left ≫ Rr.hom.mapArrows.left =
        (pullback.lift ((qO ≫ φ.mapArrows) ≫ Rr.hom.mapArrows)
          ((pO ≫ φ.mapArrows) ≫ Rr.hom.mapArrows) hwGS ≫ GS.comp).left := by
      have hh := congrArg Over.Hom.left (Rr.hom.map_comp TT _ _ hwφ hwGS)
      simp only [Over.comp_left] at hh
      exact hh
    have hRrcompA : ∀ {Z : Scheme.{u}} (k : GS.arrows.left ⟶ Z),
        (pullback.lift (qO ≫ φ.mapArrows) (pO ≫ φ.mapArrows) hwφ ≫
            Rr.groupoid.comp).left ≫ Rr.hom.mapArrows.left ≫ k =
          (pullback.lift ((qO ≫ φ.mapArrows) ≫ Rr.hom.mapArrows)
            ((pO ≫ φ.mapArrows) ≫ Rr.hom.mapArrows) hwGS ≫ GS.comp).left ≫ k := by
      intro Z k; rw [← Category.assoc, hRrcomp]
    have hqGS : (qO ≫ φ.mapArrows) ≫ Rr.hom.mapArrows =
        Over.homMk (q ≫ φ.mapArrows.left ≫ Rr.hom.mapArrows.left)
          (CategoryTheory.Limits.terminal.hom_ext _ _) := by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left, hqOleft, Category.assoc]
    have hpGS : (pO ≫ φ.mapArrows) ≫ Rr.hom.mapArrows =
        Over.homMk (p ≫ φ.mapArrows.left ≫ Rr.hom.mapArrows.left)
          (CategoryTheory.Limits.terminal.hom_ext _ _) := by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left, hpOleft, Category.assoc]
    have hab : (p ≫ srcH) ≫ g =
        (pullback.lift ((p ≫ ι) ≫ jR) ((q ≫ ι) ≫ jR) hwG ≫ G.composition) ≫ s := by
      calc (p ≫ srcH) ≫ g = p ≫ ι ≫ jR ≫ s := by
            simp only [← hιs, Category.assoc, ← hjS]
        _ = (pullback.lift ((p ≫ ι) ≫ jR) ((q ≫ ι) ≫ jR) hwG ≫ G.composition) ≫ s := by
            conv_rhs => rw [Category.assoc, ← hGs, G.composition_source,
              ← Category.assoc]
            simp only [pullback.lift_fst]
            rw [← hGs]
            simp only [Category.assoc]
    have hbc : (pullback.lift ((p ≫ ι) ≫ jR) ((q ≫ ι) ≫ jR) hwG ≫ G.composition) ≫ t =
        (q ≫ tgtH) ≫ g := by
      calc (pullback.lift ((p ≫ ι) ≫ jR) ((q ≫ ι) ≫ jR) hwG ≫ G.composition) ≫ t =
            q ≫ ι ≫ jR ≫ t := by
            conv_lhs => rw [Category.assoc, ← hGt, G.composition_target,
              ← Category.assoc]
            simp only [pullback.lift_snd]
            rw [← hGt]
            simp only [Category.assoc]
        _ = (q ≫ tgtH) ≫ g := by simp only [← hιt, Category.assoc, ← hjT]
    apply huniqR' (a := p ≫ srcH)
      (b := pullback.lift ((p ≫ ι) ≫ jR) ((q ≫ ι) ≫ jR) hwG ≫ G.composition)
      (c := q ≫ tgtH) hab hbc
    · calc (pullback.lift p q h ≫ compP ≫ ι) ≫ s' =
            pullback.lift p q h ≫ compP ≫ srcH := by
            rw [Category.assoc, Category.assoc, hιs]
        _ = p ≫ srcH := by
            simp only [hkeyLiftA, hsrcH, Category.assoc, hcompSrcA]
    · calc (pullback.lift p q h ≫ compP ≫ ι) ≫ t' =
            pullback.lift p q h ≫ compP ≫ tgtH := by
            rw [Category.assoc, Category.assoc, hιt]
        _ = q ≫ tgtH := by
            simp only [hkeyLiftA, htgtH, Category.assoc, hcompTgtA]
    · calc (pullback.lift p q h ≫ compP ≫ ι) ≫ jR =
            pullback.lift p q h ≫ compP ≫ φ.mapArrows.left ≫ bRr := by
            rw [Category.assoc, Category.assoc, hιjR]
        _ = pullback.lift ((p ≫ ι) ≫ jR) ((q ≫ ι) ≫ jR) hwG ≫ G.composition := by
            have hwGS' : q ≫ φ.mapArrows.left ≫ Rr.hom.mapArrows.left ≫
                GS.source.left =
                p ≫ φ.mapArrows.left ≫ Rr.hom.mapArrows.left ≫ GS.target.left := by
              have hh := congrArg Over.Hom.left hwGS
              simp only [Over.comp_left, hqOleft, hpOleft, Category.assoc] at hh
              exact hh
            simp only [hkeyLiftA, hbRr, Category.assoc, hφcompA, hRrcompA, hqGS, hpGS]
            rw [hGScomp _ _ hwGS']
            simp only [hιjR, hbRr, Category.assoc]
    · simp only [Category.assoc, ← hGRs, GR'.composition_source,
        pullback.lift_fst_assoc]
      rw [hGRs, hιs]
    · simp only [Category.assoc, ← hGRt, GR'.composition_target,
        pullback.lift_snd_assoc]
      rw [hGRt, hιt]
    · rw [Category.assoc]
      exact hwGeq.symm
  have hstabfac : ∀ {T : Scheme.{u}} (a : T ⟶ U') (r : T ⟶ R'),
      (∀ w : ↥T, a.base w = (eqToHom hUo').base u'') → r ≫ s' = a → r ≫ t' = a →
      ∃ p : T ⟶ H.arrows.left, p ≫ ι = r := by
    intro T a r ha hrs hrt
    let TT2 : Over (CategoryTheory.Limits.terminal Scheme.{u}) :=
      Over.mk (CategoryTheory.Limits.terminal.from T)
    let uO : TT2 ⟶ Rr.groupoid.arrows :=
      Over.homMk (r ≫ ψinv) (CategoryTheory.Limits.terminal.hom_ext _ _)
    let vO : TT2 ⟶ Rr.groupoid.objects :=
      Over.homMk (a ≫ eqToHom hUo'.symm ≫ (eqToHom Rr.objects_eq.symm).left)
        (CategoryTheory.Limits.terminal.hom_ext _ _)
    have hfst : uO ≫ Rr.groupoid.target = vO := by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left]
      show (r ≫ ψinv) ≫ Rr.groupoid.target.left =
        a ≫ eqToHom hUo'.symm ≫ (eqToHom Rr.objects_eq.symm).left
      rw [Category.assoc, hψinv_tgt, htOleft, ← Category.assoc, hrt]
    have hsrc : uO ≫ Rr.groupoid.source = vO := by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left]
      show (r ≫ ψinv) ≫ Rr.groupoid.source.left =
        a ≫ eqToHom hUo'.symm ≫ (eqToHom Rr.objects_eq.symm).left
      rw [Category.assoc, hψinv_src, hsOleft, ← Category.assoc, hrs]
    have hdiag : uO ≫ Stacks.AlgebraicGeometry.sourceTarget Rr.groupoid =
        vO ≫ Stacks.AlgebraicGeometry.diagonal Rr.groupoid := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, Stacks.AlgebraicGeometry.sourceTarget,
          Stacks.AlgebraicGeometry.diagonal, CartesianMonoidalCategory.lift_fst,
          Category.comp_id]
        exact hfst
      · simp only [Category.assoc, Stacks.AlgebraicGeometry.sourceTarget,
          Stacks.AlgebraicGeometry.diagonal, CartesianMonoidalCategory.lift_snd,
          Category.comp_id]
        exact hsrc
    let ts : T ⟶ (Stacks.AlgebraicGeometry.stabilizer Rr.groupoid).left :=
      (pullback.lift uO vO hdiag).left
    have hts_arrow : ts ≫ Stacks.AlgebraicGeometry.stabilizerArrow Rr.groupoid =
        r ≫ ψinv := by
      have hh := congrArg Over.Hom.left (pullback.lift_fst uO vO hdiag)
      simp only [Over.comp_left, Over.homMk_left] at hh
      exact hh
    have hts_hom : ts ≫ (Stacks.AlgebraicGeometry.stabilizer Rr.groupoid).hom =
        a ≫ eqToHom hUo'.symm ≫ (eqToHom Rr.objects_eq.symm).left := by
      have hh := congrArg Over.Hom.left (pullback.lift_snd uO vO hdiag)
      simp only [Over.comp_left, Over.homMk_left] at hh
      exact hh
    have hrange : Set.range (r ≫ ψinv) ⊆ Set.range φ.mapArrows.left := by
      rintro _ ⟨w, rfl⟩
      have hcond : (Stacks.AlgebraicGeometry.stabilizer Rr.groupoid).hom.base (ts.base w) =
          (eqToHom Rr.objects_eq.symm).left.base u'' := by
        have h1 : (ts ≫ (Stacks.AlgebraicGeometry.stabilizer Rr.groupoid).hom).base w =
            (a ≫ eqToHom hUo'.symm ≫ (eqToHom Rr.objects_eq.symm).left).base w := by
          rw [hts_hom]
        rw [Scheme.Hom.comp_apply] at h1
        have hcc : (eqToHom hUo'.symm).base ((eqToHom hUo').base u'') = u'' := by
          rw [← Scheme.Hom.comp_apply, hcancelUo']
          rfl
        rw [h1, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ha w, hcc]
      obtain ⟨p, hp⟩ := hstab (ts.base w) hcond
      exact ⟨p, by rw [hp, ← Scheme.Hom.comp_apply, hts_arrow]⟩
    exact ⟨AlgebraicGeometry.IsOpenImmersion.lift φ.mapArrows.left (r ≫ ψinv)
      hrange, by
      show AlgebraicGeometry.IsOpenImmersion.lift φ.mapArrows.left (r ≫ ψinv)
          hrange ≫ (φ.mapArrows.left ≫ ψ) = r
      rw [← Category.assoc, AlgebraicGeometry.IsOpenImmersion.lift_fac,
        Category.assoc, hψinv_ψ, Category.comp_id]⟩
  haveI : Mono ι := by
    haveI := hιoi
    infer_instance
  let GP : AffineSchemeGroupoid U' H.arrows.left :=
    { source := srcH
      target := tgtH
      unit := unitP
      inverse := invP
      composition := compP
      unit_source := by
        calc unitP ≫ srcH = unitP ≫ ι ≫ s' := by rw [← hιs]
          _ = 𝟙 U' := by
              rw [← Category.assoc, hunitP, ← hGRs, GR'.unit_source]
      unit_target := by
        calc unitP ≫ tgtH = unitP ≫ ι ≫ t' := by rw [← hιt]
          _ = 𝟙 U' := by
              rw [← Category.assoc, hunitP, ← hGRt, GR'.unit_target]
      inverse_source := by
        calc invP ≫ srcH = invP ≫ ι ≫ s' := by rw [← hιs]
          _ = ι ≫ t' := by
              rw [← Category.assoc, hinvP, Category.assoc, ← hGRs,
                GR'.inverse_source, hGRt]
          _ = tgtH := hιt
      inverse_target := by
        calc invP ≫ tgtH = invP ≫ ι ≫ t' := by rw [← hιt]
          _ = ι ≫ s' := by
              rw [← Category.assoc, hinvP, Category.assoc, ← hGRt,
                GR'.inverse_target, hGRs]
          _ = srcH := hιs
      composition_source := by
        have hliftid : pullback.lift (pullback.fst tgtH srcH)
            (pullback.snd tgtH srcH) pullback.condition =
            𝟙 (pullback tgtH srcH) := by
          apply pullback.hom_ext <;>
            simp only [pullback.lift_fst, pullback.lift_snd, Category.id_comp]
        calc compP ≫ srcH =
              (pullback.lift (pullback.fst tgtH srcH) (pullback.snd tgtH srcH)
                pullback.condition ≫ compP ≫ ι) ≫ s' := by
              rw [hliftid]
              simp only [Category.id_comp, Category.assoc, hιs]
          _ = pullback.fst tgtH srcH ≫ srcH := by
              rw [hcompP]
              simp only [Category.assoc, ← hGRs, GR'.composition_source,
                pullback.lift_fst_assoc]
              rw [hGRs, hιs]
      composition_target := by
        have hliftid : pullback.lift (pullback.fst tgtH srcH)
            (pullback.snd tgtH srcH) pullback.condition =
            𝟙 (pullback tgtH srcH) := by
          apply pullback.hom_ext <;>
            simp only [pullback.lift_fst, pullback.lift_snd, Category.id_comp]
        calc compP ≫ tgtH =
              (pullback.lift (pullback.fst tgtH srcH) (pullback.snd tgtH srcH)
                pullback.condition ≫ compP ≫ ι) ≫ t' := by
              rw [hliftid]
              simp only [Category.id_comp, Category.assoc, hιt]
          _ = pullback.snd tgtH srcH ≫ tgtH := by
              rw [hcompP]
              simp only [Category.assoc, ← hGRt, GR'.composition_target,
                pullback.lift_snd_assoc]
              rw [hGRt, hιt]
      left_unit := by
        intro T f
        apply (cancel_mono ι).1
        rw [Category.assoc, hcompP]
        simp only [Category.assoc, ← hιs, hunitP, ← hGRs]
        simpa only [Category.assoc] using GR'.left_unit (f ≫ ι)
      right_unit := by
        intro T f
        apply (cancel_mono ι).1
        rw [Category.assoc, hcompP]
        simp only [Category.assoc, ← hιt, hunitP, ← hGRt]
        simpa only [Category.assoc] using GR'.right_unit (f ≫ ι)
      left_inverse := by
        intro T f
        apply (cancel_mono ι).1
        rw [Category.assoc, hcompP]
        simp only [Category.assoc, hinvP, ← hιs, hunitP, ← hGRs]
        simpa only [Category.assoc] using GR'.left_inverse (f ≫ ι)
      right_inverse := by
        intro T f
        apply (cancel_mono ι).1
        rw [Category.assoc, hcompP]
        simp only [Category.assoc, hinvP, ← hιt, hunitP, ← hGRt]
        simpa only [Category.assoc] using GR'.right_inverse (f ≫ ι)
      associativity := by
        intro T f g h hfg hgh
        apply (cancel_mono ι).1
        rw [Category.assoc]
        simp only [Category.assoc, hcompP]
        simpa only [Category.assoc] using GR'.associativity (f ≫ ι) (g ≫ ι) (h ≫ ι)
          (by simpa only [Category.assoc, hGRt, hGRs, hιt, hιs] using hfg)
          (by simpa only [Category.assoc, hGRt, hGRs, hιt, hιs] using hgh) }
  haveI : IsFinite H.source.left := hSfin
  haveI : Flat H.source.left := hSflat
  haveI : LocallyOfFinitePresentation H.source.left := hSlfp
  haveI : IsFinite H.target.left := hTfin
  haveI : Flat H.target.left := hTflat
  haveI : LocallyOfFinitePresentation H.target.left := hTlfp
  have hfin_srcH : IsFinite srcH := by
    show IsFinite (H.source.left ≫ eH)
    infer_instance
  have hflat_srcH : Flat srcH := by
    show Flat (H.source.left ≫ eH)
    infer_instance
  have hlfp_srcH : LocallyOfFinitePresentation srcH := by
    show LocallyOfFinitePresentation (H.source.left ≫ eH)
    infer_instance
  have hfin_tgtH : IsFinite tgtH := by
    show IsFinite (H.target.left ≫ eH)
    infer_instance
  have hflat_tgtH : Flat tgtH := by
    show Flat (H.target.left ≫ eH)
    infer_instance
  have hlfp_tgtH : LocallyOfFinitePresentation tgtH := by
    show LocallyOfFinitePresentation (H.target.left ≫ eH)
    infer_instance
  refine ⟨H.arrows.left, ι, hιoi, GP, hιs, hιt, hunitP, hinvP, ?_,
    hfin_srcH, hflat_srcH, hlfp_srcH, hfin_tgtH, hflat_tgtH, hlfp_tgtH, hstabfac⟩
  intro T p q h
  exact (hcompP p q h).symm

end HodgeAtoms.Stack
