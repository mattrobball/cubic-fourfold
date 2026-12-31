module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_field_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import Mathlib.AlgebraicGeometry.Pullbacks

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

set_option maxHeartbeats 1600000 in
/-- Universal closedness of a morphism onto a representable presheaf descends along an étale
surjective base change: the points map over a test scheme factors through the closed points
map of the pulled-back morphism followed by the open surjective points map of the étale
projection, and the relevant closed sets are saturated for that projection by field-point
amalgamation. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.proper_descent.universally_closed"]
theorem isUniversallyClosedHom_of_pullback_snd_etale_surjective {F : SchemePresheaf.{u}}
    {T T' : Scheme.{u}} {q : F ⟶ yoneda.obj T} (e : T' ⟶ T) (he : Etale e) (hes : Surjective e)
    (h : IsUniversallyClosedHom (pullback.snd q (yoneda.map e))) :
    IsUniversallyClosedHom q := by
  haveI := he
  haveI := hes
  -- The scheme-point map is a homeomorphism (port of the library proof).
  have hfield : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S :=
    fun hS => isSpecOfField_subsingleton hS
  have hres : ∀ {S Y : Scheme.{u}}, IsSpecOfField S → ∀ f : S ⟶ Y,
      ∃ (y : Y) (k : S ⟶ Spec (Y.residueField y)), k ≫ Y.fromSpecResidueField y = f := by
    intro S Y hS f
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y (e.inv ≫ f)
    exact ⟨_, e.hom ≫ Spec.map _, by rw [Category.assoc, h, Iso.hom_inv_id_assoc]⟩
  have spHomeo : ∀ Y : Scheme.{u}, IsHomeomorph (schemePoint Y) := by
    intro Y
    classical
    let pt : ∀ a : FieldPoint (yoneda.obj Y), a.S := fun a =>
      Classical.choice (hfield a.isSpecOfField).2
    have hpt : ∀ (a : FieldPoint (yoneda.obj Y)) (s : a.S), s = pt a := fun a s =>
      (hfield a.isSpecOfField).1.elim _ _
    let r : Points (yoneda.obj Y) → Y := Points.lift (fun a => (show a.S ⟶ Y from a.x) (pt a)) (by
      rintro a b ⟨L, hL, i, j, h⟩
      obtain ⟨l⟩ := (hfield hL).2
      have h₀ : i ≫ a.x = j ≫ b.x := h
      have h' := congrArg (fun φ : L ⟶ Y => φ l) h₀
      simp only [Scheme.Hom.comp_apply] at h'
      dsimp only
      rw [← hpt a (i l), ← hpt b (j l), h'])
    have hr : ∀ (U : Scheme.{u}) (v : U ⟶ Y) (z : U),
        r (Points.map (yoneda.map v) (schemePoint U z)) = v z := by
      intro U v z
      simp only [r, schemePoint_eq, Points.map_mk, Points.lift_mk]
      simp
    have hcont : Continuous r := by
      refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
      rw [continuous_coinduced_dom]
      obtain ⟨v, rfl⟩ := yoneda.map_surjective u
      have : (r ∘ fun y => Points.map (yoneda.map v) (schemePoint U y)) = v.base :=
        funext fun z => hr U v z
      rw [this]; exact v.base.hom.continuous
    have hcont' : Continuous (schemePoint Y) := by
      have : (fun y => Points.map (𝟙 (yoneda.obj Y)) (schemePoint Y y)) = schemePoint Y :=
        funext fun y => pointsMap_id _ _
      exact this ▸ continuous_iSup_rng (i := Y) (continuous_iSup_rng (i := 𝟙 _)
        continuous_coinduced_rng)
    have hleft : ∀ y, r (schemePoint Y y) = y := fun y => by
      have := hr Y (𝟙 Y) y
      rwa [yoneda.map_id, pointsMap_id] at this
    have hright : ∀ x, schemePoint Y (r x) = x := by
      refine Points.ind fun a => ?_
      obtain ⟨y, k, hk⟩ := hres a.isSpecOfField a.x
      have hy : (show a.S ⟶ Y from a.x) (pt a) = y := by
        rw [← hk, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
      simp only [r, Points.lift_mk]
      rw [hy, schemePoint_eq]
      exact (Points.sound ⟨a.S, a.isSpecOfField, 𝟙 _, k, by
        change 𝟙 _ ≫ a.x = k ≫ Y.fromSpecResidueField y
        rw [hk, Category.id_comp]⟩).symm
    exact (Homeomorph.mk ⟨schemePoint Y, r, hleft, hright⟩ hcont' hcont).isHomeomorph
  intro V s
  set q' := pullback.snd q (yoneda.map e) with hq'def
  set μ : pullback q' (yoneda.map (pullback.snd s e)) ⟶ pullback q (yoneda.map s) :=
    pullback.map _ _ q (yoneda.map s) (pullback.fst q (yoneda.map e))
      (yoneda.map (pullback.fst s e)) (yoneda.map e)
      (by simp [hq'def, pullback.condition])
      (by
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        rw [pullback.condition]) with hμdef
  have hfact : ∀ y, Points.map (pullback.snd q (yoneda.map s)) (Points.map μ y) =
      Points.map (yoneda.map (pullback.fst s e))
        (Points.map (pullback.snd q' (yoneda.map (pullback.snd s e))) y) := by
    intro y
    rw [← pointsMap_comp, ← pointsMap_comp]
    congr 1
    simp [hμdef, pullback.map]
  have hHclosed : IsClosedMap
      (Points.map (pullback.snd q' (yoneda.map (pullback.snd s e)))) :=
    h _ _
  -- The comparison map on points is surjective, by field-point lifting.
  have hΦsurj : Function.Surjective (Points.map μ) := by
    intro p
    obtain ⟨a, rfl⟩ := Points.exists_rep p
    obtain ⟨ptS⟩ : Nonempty a.S := (hfield a.isSpecOfField).2
    set xF : F.obj (op a.S) := (pullback.fst q (yoneda.map s)).app (op a.S) a.x with hxFdef
    set v : a.S ⟶ V := (pullback.snd q (yoneda.map s)).app (op a.S) a.x with hvdef
    have ha2 : q.app (op a.S) xF = (yoneda.map s).app (op a.S) v := by
      have h := congrArg (fun φ : pullback q (yoneda.map s) ⟶ yoneda.obj T =>
        φ.app (op a.S) a.x) (pullback.condition (f := q) (g := yoneda.map s))
      simpa [hxFdef, hvdef] using h
    obtain ⟨t', ht'⟩ := hes.surj (s (v ptS))
    obtain ⟨w0, hw01, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := s) (g := e)
      (v ptS) t' ht'.symm
    obtain ⟨L, hL, iL, wL, hwL⟩ :=
      exists_fieldPoint_lift a.isSpecOfField v w0 ⟨ptS, hw01⟩
    have hxcond : (yoneda.map iL ≫ yonedaEquiv.symm xF) ≫ q =
        yoneda.map (wL ≫ pullback.snd s e) ≫ yoneda.map e := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      calc q.app (op L) (F.map iL.op xF)
          = (yoneda.obj T).map iL.op (q.app (op a.S) xF) :=
            NatTrans.naturality_apply q iL.op xF
        _ = (yoneda.obj T).map iL.op ((yoneda.map s).app (op a.S) v) := by rw [ha2]
        _ = (yoneda.map s).app (op L) (iL ≫ v) := by simp [hvdef]
        _ = (wL ≫ pullback.snd s e) ≫ e := by
            rw [← hwL]
            simp [Category.assoc, pullback.condition]
    set xL : yoneda.obj L ⟶ pullback q (yoneda.map e) :=
      pullback.lift (yoneda.map iL ≫ yonedaEquiv.symm xF)
        (yoneda.map (wL ≫ pullback.snd s e)) hxcond with hxLdef
    set yx : yoneda.obj L ⟶ pullback q' (yoneda.map (pullback.snd s e)) :=
      pullback.lift xL (yoneda.map wL) (by
        apply yonedaEquiv.injective
        simp only [hq'def, hxLdef, pullback.lift_snd, yonedaEquiv_yoneda_map, ← Functor.map_comp]) with hyxdef
    refine ⟨Points.mk ⟨L, hL, yonedaEquiv yx⟩, ?_⟩
    rw [Points.map_mk]
    apply points_mk_eq_iff.mpr
    refine ⟨L, hL, 𝟙 L, iL, ?_⟩
    apply yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · calc (yonedaEquiv.symm ((pullback q (yoneda.map s)).map (𝟙 L).op
              ((μ).app (op L) (yonedaEquiv yx)))) ≫ pullback.fst q (yoneda.map s)
          = yx ≫ μ ≫ pullback.fst q (yoneda.map s) := by
            rw [yonedaEquiv_symm_map, ← yonedaEquiv_comp, Equiv.symm_apply_apply]
            simp
        _ = yoneda.map iL ≫ yonedaEquiv.symm xF := by
            simp [hyxdef, hxLdef, hμdef, pullback.map, Category.assoc]
        _ = (yonedaEquiv.symm ((pullback q (yoneda.map s)).map iL.op a.x)) ≫
              pullback.fst q (yoneda.map s) := by
            simp only [yonedaEquiv_symm_map, yonedaEquiv_symm_naturality_right, Category.assoc,
              NatTrans.naturality_apply, ← hxFdef]
            exact (yonedaEquiv_symm_map iL.op xF).symm
    · calc (yonedaEquiv.symm ((pullback q (yoneda.map s)).map (𝟙 L).op
              ((μ).app (op L) (yonedaEquiv yx)))) ≫ pullback.snd q (yoneda.map s)
          = yx ≫ μ ≫ pullback.snd q (yoneda.map s) := by
            rw [yonedaEquiv_symm_map, ← yonedaEquiv_comp, Equiv.symm_apply_apply]
            simp
        _ = yoneda.map (wL ≫ pullback.fst s e) := by
            simp [hyxdef, hμdef, pullback.map, Category.assoc]
        _ = yoneda.map iL ≫ yonedaEquiv.symm v := by
            calc yoneda.map (wL ≫ pullback.fst s e)
                = yoneda.map iL ≫ yoneda.map v := by rw [hwL, Functor.map_comp]
              _ = yoneda.map iL ≫ yonedaEquiv.symm v :=
                  congrArg _ ((yonedaEquiv.eq_symm_apply).mpr (yonedaEquiv_yoneda_map v))
        _ = (yonedaEquiv.symm ((pullback q (yoneda.map s)).map iL.op a.x)) ≫
              pullback.snd q (yoneda.map s) := by
            simp only [yonedaEquiv_symm_map, yonedaEquiv_symm_naturality_right, Category.assoc,
              NatTrans.naturality_apply, ← hvdef]
            exact (yonedaEquiv_symm_map (F := yoneda.obj V) iL.op v).symm
  intro Fclosed hFclosed
  set C0 : Set (Points (yoneda.obj (pullback s e))) :=
    Points.map (pullback.snd q' (yoneda.map (pullback.snd s e))) ''
      ((Points.map μ) ⁻¹' Fclosed) with hC0def
  have hC0closed : IsClosed C0 :=
    hHclosed _ (hFclosed.preimage (pointsMap_continuous μ))
  set D : Set ↥(pullback s e) := (schemePoint (pullback s e)) ⁻¹' C0 with hDdef
  have hDclosed : IsClosed D :=
    hC0closed.preimage ((spHomeo _).continuous)
  -- Saturation of `D` for the projection `pullback s e ⟶ V`, by field-point amalgamation.
  have hsat : ∀ z z0 : ↥(pullback s e), z0 ∈ D →
      pullback.fst s e z = pullback.fst s e z0 → z ∈ D := by
    intro z z0 hz0D hzz0
    obtain ⟨a0, ha0F, ha0eq⟩ := hz0D
    obtain ⟨aa, rfl⟩ := Points.exists_rep a0
    have hΦaa : Points.map μ (Points.mk aa) ∈ Fclosed := ha0F
    set x'aa := (pullback.fst q' (yoneda.map (pullback.snd s e))).app (op aa.S) aa.x with hx'aa
    set t'aa : aa.S ⟶ pullback s e :=
      (pullback.snd q' (yoneda.map (pullback.snd s e))).app (op aa.S) aa.x with ht'aa
    set xFaa := (pullback.fst q (yoneda.map e)).app (op aa.S) x'aa with hxFaa
    have hHeq : Points.map (pullback.snd q' (yoneda.map (pullback.snd s e)))
        (Points.mk aa) = schemePoint (pullback s e) z0 := ha0eq
    rw [Points.map_mk, schemePoint_eq] at hHeq
    obtain ⟨L2, hL2, i2, j2, hL2eq⟩ := points_mk_eq_iff.mp hHeq
    have hL2' : i2 ≫ t'aa = j2 ≫ (pullback s e).fromSpecResidueField z0 := by
      simpa [ht'aa] using hL2eq
    obtain ⟨ptz⟩ : Nonempty (Spec ((pullback s e).residueField z)) :=
      (hfield (IsSpecOfField.ofSpec _ (Field.toIsField _))).2
    obtain ⟨ptz0⟩ : Nonempty (Spec ((pullback s e).residueField z0)) :=
      (hfield (IsSpecOfField.ofSpec _ (Field.toIsField _))).2
    obtain ⟨L, hL, i, j, hLj⟩ := exists_fieldPoint_lift
      (a := (pullback s e).fromSpecResidueField z ≫ pullback.fst s e)
      (IsSpecOfField.ofSpec _ (Field.toIsField _))
      ((pullback s e).fromSpecResidueField z0 ≫ pullback.fst s e) ptz
      ⟨ptz0, by simp [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hzz0]⟩
    have hL' : (i ≫ (pullback s e).fromSpecResidueField z0) ≫ pullback.fst s e =
        (j ≫ (pullback s e).fromSpecResidueField z) ≫ pullback.fst s e := by
      simpa [Category.assoc] using hLj.symm
    obtain ⟨ptL⟩ : Nonempty L := (hfield hL).2
    obtain ⟨ptL2⟩ : Nonempty L2 := (hfield hL2).2
    haveI : Subsingleton (Spec ((pullback s e).residueField z0)) :=
      (hfield (IsSpecOfField.ofSpec _ (Field.toIsField _))).1
    obtain ⟨Ω, hΩ, qΩ, p, hpq⟩ := exists_fieldPoint_lift (W := L) (K := L2)
      (V := Spec ((pullback s e).residueField z0)) (a := i) hL2 j2 ptL
      ⟨ptL2, Subsingleton.elim _ _⟩
    have hαeq : (qΩ ≫ i2) ≫ t'aa = p ≫ i ≫ (pullback s e).fromSpecResidueField z0 := by
      calc (qΩ ≫ i2) ≫ t'aa = qΩ ≫ (i2 ≫ t'aa) := by rw [Category.assoc]
        _ = qΩ ≫ (j2 ≫ (pullback s e).fromSpecResidueField z0) := by rw [hL2']
        _ = p ≫ i ≫ (pullback s e).fromSpecResidueField z0 := by
            simp only [← Category.assoc, hpq]
    have hL'' : i ≫ (pullback s e).fromSpecResidueField z0 ≫ pullback.fst s e =
        j ≫ (pullback s e).fromSpecResidueField z ≫ pullback.fst s e := by
      simpa only [Category.assoc] using hL'
    have hαfst : ((qΩ ≫ i2) ≫ t'aa) ≫ pullback.fst s e =
        ((p ≫ j) ≫ (pullback s e).fromSpecResidueField z) ≫ pullback.fst s e := by
      calc ((qΩ ≫ i2) ≫ t'aa) ≫ pullback.fst s e
          = ((p ≫ i) ≫ (pullback s e).fromSpecResidueField z0) ≫ pullback.fst s e := by
            rw [hαeq]
            simp only [Category.assoc]
        _ = ((p ≫ j) ≫ (pullback s e).fromSpecResidueField z) ≫ pullback.fst s e := by
            simp only [Category.assoc]
            rw [hL'']
    have h1 : q.app (op aa.S) xFaa =
        (yoneda.map e).app (op aa.S) (t'aa ≫ pullback.snd s e) := by
      have hc1 := congrArg (fun φ : pullback q (yoneda.map e) ⟶ yoneda.obj T =>
        φ.app (op aa.S) x'aa) (pullback.condition (f := q) (g := yoneda.map e))
      have hc2 := congrArg (fun φ : pullback q' (yoneda.map (pullback.snd s e)) ⟶
          yoneda.obj T' => φ.app (op aa.S) aa.x)
        (pullback.condition (f := q') (g := yoneda.map (pullback.snd s e)))
      have hc1' : q.app (op aa.S) xFaa =
          (yoneda.map e).app (op aa.S) ((pullback.snd q (yoneda.map e)).app (op aa.S) x'aa) := by
        simpa [hxFaa] using hc1
      have hc2' : (pullback.snd q (yoneda.map e)).app (op aa.S) x'aa =
          t'aa ≫ pullback.snd s e := by
        simpa [hq'def, ← hx'aa, ← ht'aa] using hc2
      rw [hc1', hc2']
    have hxcond : (yoneda.map (qΩ ≫ i2) ≫ yonedaEquiv.symm xFaa) ≫ q =
        yoneda.map ((p ≫ j) ≫ (pullback s e).fromSpecResidueField z ≫ pullback.snd s e) ≫
          yoneda.map e := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      have h2 : (i ≫ (pullback s e).fromSpecResidueField z0) ≫ pullback.snd s e ≫ e =
          (j ≫ (pullback s e).fromSpecResidueField z) ≫ pullback.snd s e ≫ e := by
        calc (i ≫ (pullback s e).fromSpecResidueField z0) ≫ pullback.snd s e ≫ e
            = ((i ≫ (pullback s e).fromSpecResidueField z0) ≫ pullback.fst s e) ≫ s := by
              rw [← pullback.condition (f := s) (g := e)]
              simp only [Category.assoc]
          _ = ((j ≫ (pullback s e).fromSpecResidueField z) ≫ pullback.fst s e) ≫ s := by
              rw [hL']
          _ = (j ≫ (pullback s e).fromSpecResidueField z) ≫ pullback.snd s e ≫ e := by
              simp only [Category.assoc]
              rw [pullback.condition (f := s) (g := e)]
      calc q.app (op Ω) (F.map (qΩ ≫ i2).op xFaa)
          = (yoneda.obj T).map (qΩ ≫ i2).op (q.app (op aa.S) xFaa) :=
            NatTrans.naturality_apply q _ _
        _ = (yoneda.obj T).map (qΩ ≫ i2).op
              ((yoneda.map e).app (op aa.S) (t'aa ≫ pullback.snd s e)) := by rw [h1]
        _ = (yoneda.map e).app (op Ω) ((qΩ ≫ i2) ≫ t'aa ≫ pullback.snd s e) := by
            change (qΩ ≫ i2) ≫ ((t'aa ≫ pullback.snd s e) ≫ e) =
              ((qΩ ≫ i2) ≫ t'aa ≫ pullback.snd s e) ≫ e
            simp only [Category.assoc]
        _ = ((p ≫ j) ≫ (pullback s e).fromSpecResidueField z ≫ pullback.snd s e) ≫ e := by
            calc ((qΩ ≫ i2) ≫ t'aa ≫ pullback.snd s e) ≫ e
                = (p ≫ (i ≫ (pullback s e).fromSpecResidueField z0)) ≫ pullback.snd s e ≫ e := by
                  have h := congrArg (· ≫ pullback.snd s e ≫ e) hαeq
                  simpa only [Category.assoc] using h
              _ = (p ≫ (j ≫ (pullback s e).fromSpecResidueField z)) ≫ pullback.snd s e ≫ e := by
                  have h := congrArg (p ≫ ·) h2
                  simpa only [Category.assoc] using h
              _ = ((p ≫ j) ≫ (pullback s e).fromSpecResidueField z ≫ pullback.snd s e) ≫ e := by
                  simp only [Category.assoc]
    set xL : yoneda.obj Ω ⟶ pullback q (yoneda.map e) :=
      pullback.lift (yoneda.map (qΩ ≫ i2) ≫ yonedaEquiv.symm xFaa)
        (yoneda.map ((p ≫ j) ≫ (pullback s e).fromSpecResidueField z ≫ pullback.snd s e))
        hxcond with hxLdef
    set yx : yoneda.obj Ω ⟶ pullback q' (yoneda.map (pullback.snd s e)) :=
      pullback.lift xL (yoneda.map ((p ≫ j) ≫ (pullback s e).fromSpecResidueField z)) (by
        apply yonedaEquiv.injective
        simp only [hq'def, hxLdef, pullback.lift_snd, yonedaEquiv_yoneda_map, ← Functor.map_comp]
        simp [Category.assoc]) with hyxdef
    have hΦyx : Points.map μ (Points.mk ⟨Ω, hΩ, yonedaEquiv yx⟩) ∈ Fclosed := by
      have heq : Points.map μ (Points.mk ⟨Ω, hΩ, yonedaEquiv yx⟩) =
          Points.map μ (Points.mk aa) := by
        rw [Points.map_mk, Points.map_mk]
        apply points_mk_eq_iff.mpr
        refine ⟨Ω, hΩ, 𝟙 Ω, qΩ ≫ i2, ?_⟩
        apply yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · calc (yonedaEquiv.symm ((pullback q (yoneda.map s)).map (𝟙 Ω).op
                  ((μ).app (op Ω) (yonedaEquiv yx)))) ≫ pullback.fst q (yoneda.map s)
              = yx ≫ μ ≫ pullback.fst q (yoneda.map s) := by
                rw [yonedaEquiv_symm_map, ← yonedaEquiv_comp, Equiv.symm_apply_apply]
                simp
            _ = yoneda.map (qΩ ≫ i2) ≫ yonedaEquiv.symm xFaa := by
                simp [hyxdef, hxLdef, hμdef, pullback.map, Category.assoc]
            _ = (yonedaEquiv.symm ((pullback q (yoneda.map s)).map (qΩ ≫ i2).op
                  ((μ).app (op aa.S) aa.x))) ≫ pullback.fst q (yoneda.map s) := by
                rw [yonedaEquiv_symm_map]
                simp only [Category.assoc, yonedaEquiv_symm_naturality_right,
                  ← NatTrans.comp_app, hμdef, pullback.map, pullback.lift_fst]
                rw [← types_comp_apply, ← NatTrans.comp_app, pullback.lift_fst, NatTrans.comp_app, types_comp_apply, ← hx'aa, ← hxFaa]
                rfl
        · calc (yonedaEquiv.symm ((pullback q (yoneda.map s)).map (𝟙 Ω).op
                  ((μ).app (op Ω) (yonedaEquiv yx)))) ≫ pullback.snd q (yoneda.map s)
              = yx ≫ μ ≫ pullback.snd q (yoneda.map s) := by
                rw [yonedaEquiv_symm_map, ← yonedaEquiv_comp, Equiv.symm_apply_apply]
                simp
            _ = yoneda.map (((p ≫ j) ≫ (pullback s e).fromSpecResidueField z) ≫
                  pullback.fst s e) := by
                simp [hyxdef, hμdef, pullback.map, Category.assoc]
            _ = yoneda.map (qΩ ≫ i2) ≫ yonedaEquiv.symm (t'aa ≫ pullback.fst s e) := by
                calc yoneda.map (((p ≫ j) ≫ (pullback s e).fromSpecResidueField z) ≫
                      pullback.fst s e)
                    = yoneda.map ((qΩ ≫ i2) ≫ t'aa ≫ pullback.fst s e) := by
                      congr 1
                      simpa only [Category.assoc] using hαfst.symm
                  _ = yoneda.map (qΩ ≫ i2) ≫ yonedaEquiv.symm (t'aa ≫ pullback.fst s e) := by
                      rw [show yonedaEquiv.symm (t'aa ≫ pullback.fst s e) =
                        yoneda.map (t'aa ≫ pullback.fst s e) from
                        (yonedaEquiv.eq_symm_apply).mpr (yonedaEquiv_yoneda_map _),
                        ← Functor.map_comp]
            _ = (yonedaEquiv.symm ((pullback q (yoneda.map s)).map (qΩ ≫ i2).op
                  ((μ).app (op aa.S) aa.x))) ≫ pullback.snd q (yoneda.map s) := by
                have hμsnd : μ ≫ pullback.snd q (yoneda.map s) =
                    pullback.snd q' (yoneda.map (pullback.snd s e)) ≫
                      yoneda.map (pullback.fst s e) := by
                  rw [hμdef]
                  exact pullback.lift_snd _ _ _
                clear_value μ
                have hsndapp : (pullback.snd q (yoneda.map s)).app (op aa.S)
                    (μ.app (op aa.S) aa.x) = t'aa ≫ pullback.fst s e := by
                  have h := congrArg (fun φ : pullback q' (yoneda.map (pullback.snd s e)) ⟶
                    yoneda.obj V => φ.app (op aa.S) aa.x) hμsnd
                  rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply,
                    ← ht'aa] at h
                  exact h
                rw [yonedaEquiv_symm_map, Category.assoc, yonedaEquiv_symm_naturality_right, hsndapp]
                rfl
      rw [heq]
      exact hΦaa
    have hHyx : Points.map (pullback.snd q' (yoneda.map (pullback.snd s e)))
        (Points.mk ⟨Ω, hΩ, yonedaEquiv yx⟩) = schemePoint (pullback s e) z := by
      rw [Points.map_mk, schemePoint_eq]
      apply points_mk_eq_iff.mpr
      refine ⟨Ω, hΩ, 𝟙 Ω, p ≫ j, ?_⟩
      have h1yx : yx ≫ pullback.snd q' (yoneda.map (pullback.snd s e)) =
          yoneda.map ((p ≫ j) ≫ (pullback s e).fromSpecResidueField z) :=
        pullback.lift_snd _ _ _
      clear_value yx
      calc (yoneda.obj (pullback s e)).map (𝟙 Ω).op
            ((pullback.snd q' (yoneda.map (pullback.snd s e))).app (op Ω) (yonedaEquiv yx))
          = (p ≫ j) ≫ (pullback s e).fromSpecResidueField z := by
            rw [← yonedaEquiv_comp, h1yx, yonedaEquiv_yoneda_map]
            simp
        _ = (yoneda.obj (pullback s e)).map (p ≫ j).op
              ((pullback s e).fromSpecResidueField z) := rfl
    exact ⟨Points.mk ⟨Ω, hΩ, yonedaEquiv yx⟩, hΦyx, hHyx⟩
  -- The image of `D` under the projection is closed, by saturation and openness.
  have himageclosed : IsClosed ((pullback.fst s e) '' D) := by
    have hcompl : ((pullback.fst s e) '' D)ᶜ = (pullback.fst s e) '' Dᶜ := by
      ext v
      constructor
      · intro hv
        obtain ⟨z, hz⟩ := (inferInstance : Surjective (pullback.fst s e)).surj v
        refine ⟨z, ?_, hz⟩
        intro hzD
        exact hv ⟨z, hzD, hz⟩
      · rintro ⟨z, hzD, rfl⟩
        rintro ⟨z0, hz0D, hz0eq⟩
        exact hzD (hsat z z0 hz0D hz0eq.symm)
    rw [← isOpen_compl_iff, hcompl]
    exact (pullback.fst s e).isOpenMap _ hDclosed.isOpen_compl
  -- Assemble: the points map over `V` is closed.
  have hgF : Points.map (pullback.snd q (yoneda.map s)) '' Fclosed =
      ⇑((spHomeo V).homeomorph) '' ((pullback.fst s e) '' D) := by
    have hfunext : (Points.map (pullback.snd q (yoneda.map s))) ∘ (Points.map μ) =
        (Points.map (yoneda.map (pullback.fst s e))) ∘
          (Points.map (pullback.snd q' (yoneda.map (pullback.snd s e)))) :=
      funext hfact
    calc Points.map (pullback.snd q (yoneda.map s)) '' Fclosed
        = (Points.map (pullback.snd q (yoneda.map s)) ∘ Points.map μ) ''
            ((Points.map μ) ⁻¹' Fclosed) := by
          nth_rewrite 1 [← Function.Surjective.image_preimage hΦsurj Fclosed]
          simp only [Set.image_image, Function.comp_def]
      _ = (Points.map (yoneda.map (pullback.fst s e)) ∘
            Points.map (pullback.snd q' (yoneda.map (pullback.snd s e)))) ''
            ((Points.map μ) ⁻¹' Fclosed) := by rw [hfunext]
      _ = Points.map (yoneda.map (pullback.fst s e)) '' C0 := by
          simp only [hC0def, Set.image_image, Function.comp_def]
      _ = ⇑((spHomeo V).homeomorph) '' ((pullback.fst s e) '' D) := by
          have hΨfun : Points.map (yoneda.map (pullback.fst s e)) =
              ⇑((spHomeo V).homeomorph) ∘ ⇑(pullback.fst s e) ∘
                ⇑((spHomeo (pullback s e)).homeomorph.symm) := by
            funext y
            simp only [Function.comp_apply, (spHomeo _).homeomorph_apply]
            rw [← schemePoint_map]
            congr 1
            rw [← (spHomeo _).homeomorph_apply]
            exact ((spHomeo _).homeomorph.apply_symm_apply y).symm
          have himg : ⇑((spHomeo (pullback s e)).homeomorph.symm) '' C0 = D := by
            rw [hDdef]
            ext x
            constructor
            · rintro ⟨y, hyC0, rfl⟩
              have hxy : schemePoint (pullback s e)
                  ((spHomeo (pullback s e)).homeomorph.symm y) = y := by
                rw [← (spHomeo _).homeomorph_apply]
                exact (spHomeo _).homeomorph.apply_symm_apply y
              show schemePoint (pullback s e)
                ((spHomeo (pullback s e)).homeomorph.symm y) ∈ C0
              rw [hxy]
              exact hyC0
            · intro hx
              refine ⟨schemePoint (pullback s e) x, hx, ?_⟩
              rw [← (spHomeo _).homeomorph_apply]
              exact (spHomeo _).homeomorph.symm_apply_apply x
          calc Points.map (yoneda.map (pullback.fst s e)) '' C0
              = (⇑((spHomeo V).homeomorph) ∘ ⇑(pullback.fst s e) ∘
                  ⇑((spHomeo (pullback s e)).homeomorph.symm)) '' C0 := by rw [hΨfun]
            _ = ⇑((spHomeo V).homeomorph) '' ((pullback.fst s e) ''
                  (⇑((spHomeo (pullback s e)).homeomorph.symm) '' C0)) := by
                ext y
                simp [hC0def, Set.mem_image]
            _ = ⇑((spHomeo V).homeomorph) '' ((pullback.fst s e) '' D) := by rw [himg]
  rw [hgF]
  exact (spHomeo V).homeomorph.isClosedMap _ himageclosed

end HodgeAtoms.Stack
