module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom.api.isClosedMap_of_uc

/-! # Universal closedness of a composite from universal closedness of representable base
changes -/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If every base change of `φ : X ⟶ Y` along a morphism from a representable presheaf has a
universally closed projection to the test scheme, and `r : Y ⟶ h_T` is universally closed, then
the composite `φ ≫ r` is universally closed. -/
@[blueprint "universally_closed_comp_of_pullbacks"]
theorem isUniversallyClosedHom_comp_of_pullbacks {X Y : SchemePresheaf.{u}} {T : Scheme.{u}}
    (φ : X ⟶ Y) (r : Y ⟶ yoneda.obj T)
    (hr : IsUniversallyClosedHom r)
    (hφ : ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ Y),
      ∃ (W : SchemePresheaf.{u}) (k : W ⟶ X) (q : W ⟶ yoneda.obj Z),
        IsPullback k q φ z ∧ IsUniversallyClosedHom q) :
    IsUniversallyClosedHom (φ ≫ r) := by
  intro T' s
  -- the canonical pullback squares, as `IsPullback`s
  have hWsq : IsPullback (pullback.fst (φ ≫ r) (yoneda.map s))
      (pullback.snd (φ ≫ r) (yoneda.map s)) (φ ≫ r) (yoneda.map s) :=
    IsPullback.of_isLimit' ⟨pullback.condition⟩
      (pullbackIsPullback (φ ≫ r) (yoneda.map s))
  have hPsq : IsPullback (pullback.fst r (yoneda.map s)) (pullback.snd r (yoneda.map s)) r
      (yoneda.map s) :=
    IsPullback.of_isLimit' ⟨pullback.condition⟩ (pullbackIsPullback r (yoneda.map s))
  -- the factorization of the second projection through the intermediate pullback
  let fMap : pullback (φ ≫ r) (yoneda.map s) ⟶ pullback r (yoneda.map s) :=
    pullback.lift (pullback.fst (φ ≫ r) (yoneda.map s) ≫ φ)
      (pullback.snd (φ ≫ r) (yoneda.map s)) (by
        rw [Category.assoc, pullback.condition])
  have hfst : fMap ≫ pullback.fst r (yoneda.map s) =
      pullback.fst (φ ≫ r) (yoneda.map s) ≫ φ := pullback.lift_fst _ _ _
  have hsnd : fMap ≫ pullback.snd r (yoneda.map s) =
      pullback.snd (φ ≫ r) (yoneda.map s) := pullback.lift_snd _ _ _
  have hcomp : Points.map (pullback.snd (φ ≫ r) (yoneda.map s)) =
      Points.map (pullback.snd r (yoneda.map s)) ∘ Points.map fMap := by
    funext x
    exact (by rw [← hsnd] : Points.map (pullback.snd (φ ≫ r) (yoneda.map s)) x =
      Points.map (fMap ≫ pullback.snd r (yoneda.map s)) x).trans (pointsMap_comp fMap _ x)
  rw [hcomp]
  refine IsClosedMap.comp (hr T' s) ?_
  intro C hC
  -- closedness of `Points.map fMap` read on the coinduced point topology
  have hmain : ∀ (U : Scheme.{u}) (u : yoneda.obj U ⟶ pullback r (yoneda.map s)),
      IsClosed ((fun y0 : U => Points.map u (schemePoint U y0)) ⁻¹'
        (Points.map fMap '' C)) := by
    intro U u
    set ψ : U → Points (pullback r (yoneda.map s)) :=
      fun y0 => Points.map u (schemePoint U y0) with hψdef
    -- the chart pullback of φ along the composite of u with the first projection of P
    obtain ⟨Wc, k, qW, hpbW, hqWUC⟩ := hφ U (u ≫ pullback.fst r (yoneda.map s))
    have hPysq : IsPullback (pullback.fst φ (u ≫ pullback.fst r (yoneda.map s)))
        (pullback.snd φ (u ≫ pullback.fst r (yoneda.map s))) φ
        (u ≫ pullback.fst r (yoneda.map s)) :=
      IsPullback.of_isLimit' ⟨pullback.condition⟩
        (pullbackIsPullback φ (u ≫ pullback.fst r (yoneda.map s)))
    have hyr : (u ≫ pullback.fst r (yoneda.map s)) ≫ r =
        u ≫ pullback.snd r (yoneda.map s) ≫ yoneda.map s := by
      rw [Category.assoc, pullback.condition]
    have hvm : pullback.fst φ (u ≫ pullback.fst r (yoneda.map s)) ≫ (φ ≫ r) =
        (pullback.snd φ (u ≫ pullback.fst r (yoneda.map s)) ≫ u ≫
          pullback.snd r (yoneda.map s)) ≫ yoneda.map s := by
      rw [← Category.assoc, pullback.condition, Category.assoc, hyr]
      simp only [Category.assoc]
    let vMap : pullback φ (u ≫ pullback.fst r (yoneda.map s)) ⟶
        pullback (φ ≫ r) (yoneda.map s) :=
      pullback.lift (pullback.fst φ (u ≫ pullback.fst r (yoneda.map s)))
        (pullback.snd φ (u ≫ pullback.fst r (yoneda.map s)) ≫ u ≫
          pullback.snd r (yoneda.map s)) hvm
    have hvfst : vMap ≫ pullback.fst (φ ≫ r) (yoneda.map s) =
        pullback.fst φ (u ≫ pullback.fst r (yoneda.map s)) := pullback.lift_fst _ _ _
    have hvsnd : vMap ≫ pullback.snd (φ ≫ r) (yoneda.map s) =
        pullback.snd φ (u ≫ pullback.fst r (yoneda.map s)) ≫ u ≫
          pullback.snd r (yoneda.map s) := pullback.lift_snd _ _ _
    -- the chart projection is a closed map on points
    have hchartClosed : IsClosedMap
        (Points.map (pullback.snd φ (u ≫ pullback.fst r (yoneda.map s)))) := by
      let α : pullback φ (u ≫ pullback.fst r (yoneda.map s)) ⟶ Wc :=
        hpbW.lift (pullback.fst φ (u ≫ pullback.fst r (yoneda.map s)))
          (pullback.snd φ (u ≫ pullback.fst r (yoneda.map s))) pullback.condition
      have hαk : α ≫ k = pullback.fst φ (u ≫ pullback.fst r (yoneda.map s)) :=
        hpbW.lift_fst _ _ _
      have hαq : α ≫ qW = pullback.snd φ (u ≫ pullback.fst r (yoneda.map s)) :=
        hpbW.lift_snd _ _ _
      have hαIso : IsIso α := by
        refine ⟨pullback.lift k qW hpbW.w, ?_, ?_⟩
        · apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, hαk, Category.id_comp]
          · rw [Category.assoc, pullback.lift_snd, hαq, Category.id_comp]
        · apply hpbW.hom_ext
          · rw [Category.assoc, hαk, pullback.lift_fst, Category.id_comp]
          · rw [Category.assoc, hαq, pullback.lift_snd, Category.id_comp]
      have hmap : Points.map (pullback.snd φ (u ≫ pullback.fst r (yoneda.map s))) =
          Points.map qW ∘ Points.map α := by
        funext x
        exact (by rw [← hαq] : Points.map
          (pullback.snd φ (u ≫ pullback.fst r (yoneda.map s))) x =
          Points.map (α ≫ qW) x).trans (pointsMap_comp α _ x)
      rw [hmap]
      exact (isClosedMap_of_isUniversallyClosedHom qW hqWUC).comp
        (isClosedMap_points_of_iso α)
    -- the set equality on preimages
    have hpre : ψ ⁻¹' (Points.map fMap '' C) =
        (schemePoint U) ⁻¹'
          (Points.map (pullback.snd φ (u ≫ pullback.fst r (yoneda.map s))) ''
            (Points.map vMap ⁻¹' C)) := by
      ext y0
      have hspy : schemePoint U y0 = Points.mk ⟨Spec (U.residueField y0),
        ⟨U.residueField y0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        U.fromSpecResidueField y0⟩ := rfl
      have hspy' : ψ y0 =
          Points.mk ⟨Spec (U.residueField y0),
            ⟨U.residueField y0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            u.app (op (Spec (U.residueField y0))) (U.fromSpecResidueField y0)⟩ := by
        simp only [hψdef, hspy, Points.map_mk]
      constructor
      · -- a point of the image restricts to the chart
        rintro ⟨c, hcC, hc⟩
        obtain ⟨a, rfl⟩ := Points.exists_rep c
        obtain ⟨S, hSspec, x⟩ := a
        obtain ⟨x₁, hx₁⟩ : ∃ x₁, (pullback.fst (φ ≫ r) (yoneda.map s)).app (op S) x = x₁ :=
          ⟨_, rfl⟩
        obtain ⟨τ, hτ⟩ : ∃ τ, (pullback.snd (φ ≫ r) (yoneda.map s)).app (op S) x = τ :=
          ⟨_, rfl⟩
        have hc' : Points.mk ⟨S, hSspec, fMap.app (op S) x⟩ =
            Points.mk ⟨Spec (U.residueField y0),
              ⟨U.residueField y0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              u.app (op (Spec (U.residueField y0))) (U.fromSpecResidueField y0)⟩ := by
          simp only [Points.map_mk] at hc
          rw [hspy'] at hc
          exact hc
        obtain ⟨L, hLspec, i, j, hP⟩ := (points_mk_eq_iff).1 hc'
        -- the two components of the composite image
        have hfc1 : (pullback.fst r (yoneda.map s)).app (op S) (fMap.app (op S) x) =
            φ.app (op S) x₁ := by
          have hh := ConcreteCategory.congr_hom (NatTrans.congr_app hfst (op S)) x
          rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hx₁] at hh
          exact hh
        have hfc2 : (pullback.snd r (yoneda.map s)).app (op S) (fMap.app (op S) x) =
            τ := by
          have hh := ConcreteCategory.congr_hom (NatTrans.congr_app hsnd (op S)) x
          rw [NatTrans.comp_app_apply, hτ] at hh
          exact hh
        have e1 : Y.map i.op (φ.app (op S) x₁) =
            Y.map j.op ((u ≫ pullback.fst r (yoneda.map s)).app
              (op (Spec (U.residueField y0))) (U.fromSpecResidueField y0)) := by
          have h1 : (pullback.fst r (yoneda.map s)).app (op L)
              ((pullback r (yoneda.map s)).map i.op (fMap.app (op S) x)) =
              (pullback.fst r (yoneda.map s)).app (op L)
                ((pullback r (yoneda.map s)).map j.op
                  (u.app (op (Spec (U.residueField y0))) (U.fromSpecResidueField y0))) :=
            congrArg (fun w : (pullback r (yoneda.map s)).obj (op L) =>
              (pullback.fst r (yoneda.map s)).app (op L) w) hP
          rw [NatTrans.naturality_apply (pullback.fst r (yoneda.map s)) i.op _,
            NatTrans.naturality_apply (pullback.fst r (yoneda.map s)) j.op _, hfc1] at h1
          simpa only [NatTrans.comp_app_apply] using h1
        have e2 : (yoneda.obj T').map i.op τ =
            (yoneda.obj T').map j.op
              ((pullback.snd r (yoneda.map s)).app
                (op (Spec (U.residueField y0))) (u.app (op (Spec (U.residueField y0)))
                  (U.fromSpecResidueField y0))) := by
          have h1 : (pullback.snd r (yoneda.map s)).app (op L)
              ((pullback r (yoneda.map s)).map i.op (fMap.app (op S) x)) =
              (pullback.snd r (yoneda.map s)).app (op L)
                ((pullback r (yoneda.map s)).map j.op
                  (u.app (op (Spec (U.residueField y0))) (U.fromSpecResidueField y0))) :=
            congrArg (fun w : (pullback r (yoneda.map s)).obj (op L) =>
              (pullback.snd r (yoneda.map s)).app (op L) w) hP
          rw [NatTrans.naturality_apply (pullback.snd r (yoneda.map s)) i.op _,
            NatTrans.naturality_apply (pullback.snd r (yoneda.map s)) j.op _, hfc2] at h1
          exact h1
        -- the point of the chart pullback over the common refinement
        have hage : φ.app (op L) (X.map i.op x₁) =
            (u ≫ pullback.fst r (yoneda.map s)).app
              (op L) ((yoneda.obj U).map j.op (U.fromSpecResidueField y0)) := by
          rw [NatTrans.naturality_apply φ i.op x₁, e1,
            ← NatTrans.naturality_apply (u ≫ pullback.fst r (yoneda.map s)) j.op
              (U.fromSpecResidueField y0)]
        obtain ⟨x', hx'fst, hx'snd⟩ :=
          (Types.exists_of_isPullback (hPysq.app (op L)))
            (X.map i.op x₁) ((yoneda.obj U).map j.op (U.fromSpecResidueField y0)) hage
        refine ⟨Points.mk ⟨L, hLspec, x'⟩, ?_, ?_⟩
        · -- its image under vMap is c
          have hval : vMap.app (op L) x' =
              (pullback (φ ≫ r) (yoneda.map s)).map i.op x := by
            refine (Types.ext_of_isPullback (hWsq.app (op L))) ?_ ?_
            · rw [← NatTrans.comp_app_apply, hvfst, hx'fst,
                NatTrans.naturality_apply (pullback.fst (φ ≫ r) (yoneda.map s)) i.op x,
                hx₁]
            · rw [← NatTrans.comp_app_apply, hvsnd, NatTrans.comp_app_apply,
                NatTrans.comp_app_apply, hx'snd,
                NatTrans.naturality_apply u j.op (U.fromSpecResidueField y0),
                NatTrans.naturality_apply (pullback.snd r (yoneda.map s)) j.op
                  (u.app (op (Spec (U.residueField y0))) (U.fromSpecResidueField y0)),
                NatTrans.naturality_apply (pullback.snd (φ ≫ r) (yoneda.map s)) i.op x,
                hτ, e2]
          have heq : Points.map vMap (Points.mk ⟨L, hLspec, x'⟩) =
              Points.mk ⟨S, hSspec, x⟩ := by
            have hrel : Points.Rel (⟨L, hLspec, vMap.app (op L) x'⟩ :
                FieldPoint (pullback (φ ≫ r) (yoneda.map s)))
                (⟨S, hSspec, x⟩ : FieldPoint (pullback (φ ≫ r) (yoneda.map s))) := by
              refine ⟨L, hLspec, 𝟙 L, i, ?_⟩
              change (pullback (φ ≫ r) (yoneda.map s)).map (𝟙 L).op (vMap.app (op L) x') =
                (pullback (φ ≫ r) (yoneda.map s)).map i.op x
              rw [hval]
              simp
            simp only [Points.map_mk]
            exact Points.sound hrel
          rw [Set.mem_preimage, heq]
          exact hcC
        · -- its chart component is the scheme point of y0
          simp only [Points.map_mk, hspy]
          refine Points.sound ⟨L, hLspec, 𝟙 L, j, ?_⟩
          change (yoneda.obj U).map (𝟙 L).op
            ((pullback.snd φ (u ≫ pullback.fst r (yoneda.map s))).app (op L) x') =
            (yoneda.obj U).map j.op (U.fromSpecResidueField y0)
          rw [hx'snd]
          simp
      · -- a point over the chart lifts into the image
        rintro ⟨c', hc'v, hc'c⟩
        obtain ⟨a, rfl⟩ := Points.exists_rep c'
        obtain ⟨S, hSspec, x'⟩ := a
        simp only [Points.map_mk] at hc'c
        rw [hspy] at hc'c
        -- hc'c : the chart component of x' is the scheme point of y0
        obtain ⟨L, hLspec, i, j, hν⟩ := (points_mk_eq_iff).1 hc'c
        -- the agreement of x'
        have hage : φ.app (op S)
            ((pullback.fst φ (u ≫ pullback.fst r (yoneda.map s))).app (op S) x') =
            (u ≫ pullback.fst r (yoneda.map s)).app (op S)
              ((pullback.snd φ (u ≫ pullback.fst r (yoneda.map s))).app (op S) x') := by
          have hh := ConcreteCategory.congr_hom (NatTrans.congr_app hPysq.w (op S)) x'
          rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at hh
          exact hh
        -- the two components of the image of vMap.app x'
        have hw1 : (pullback.fst (φ ≫ r) (yoneda.map s)).app (op S) (vMap.app (op S) x') =
            (pullback.fst φ (u ≫ pullback.fst r (yoneda.map s))).app (op S) x' := by
          rw [← NatTrans.comp_app_apply, hvfst]
        have hw2 : (pullback.snd (φ ≫ r) (yoneda.map s)).app (op S) (vMap.app (op S) x') =
            (pullback.snd r (yoneda.map s)).app (op S)
              (u.app (op S) ((pullback.snd φ (u ≫ pullback.fst r (yoneda.map s))).app
                (op S) x')) := by
          rw [← NatTrans.comp_app_apply, hvsnd, NatTrans.comp_app_apply,
            NatTrans.comp_app_apply]
        -- the relation at P
        have hurel : (pullback r (yoneda.map s)).map i.op (u.app (op S)
            ((pullback.snd φ (u ≫ pullback.fst r (yoneda.map s))).app (op S) x')) =
            (pullback r (yoneda.map s)).map j.op
              (u.app (op (Spec (U.residueField y0))) (U.fromSpecResidueField y0)) := by
          rw [← NatTrans.naturality_apply u i.op
            ((pullback.snd φ (u ≫ pullback.fst r (yoneda.map s))).app (op S) x'),
            hν, NatTrans.naturality_apply u j.op (U.fromSpecResidueField y0)]
        have hm1 : (yoneda.obj T').map i.op
            ((pullback.snd r (yoneda.map s)).app (op S)
              (u.app (op S) ((pullback.snd φ (u ≫ pullback.fst r (yoneda.map s))).app
                (op S) x'))) =
            (yoneda.obj T').map j.op
              ((pullback.snd r (yoneda.map s)).app
                (op (Spec (U.residueField y0)))
                (u.app (op (Spec (U.residueField y0))) (U.fromSpecResidueField y0))) := by
          rw [← NatTrans.naturality_apply (pullback.snd r (yoneda.map s)) i.op
            (u.app (op S) ((pullback.snd φ (u ≫ pullback.fst r (yoneda.map s))).app
              (op S) x')),
            hurel, NatTrans.naturality_apply (pullback.snd r (yoneda.map s)) j.op
              (u.app (op (Spec (U.residueField y0))) (U.fromSpecResidueField y0))]
        have hPrel : (pullback r (yoneda.map s)).map i.op
            (fMap.app (op S) (vMap.app (op S) x')) =
            (pullback r (yoneda.map s)).map j.op
              (u.app (op (Spec (U.residueField y0))) (U.fromSpecResidueField y0)) := by
          refine (Types.ext_of_isPullback (hPsq.app (op L))) ?_ ?_
          · rw [NatTrans.naturality_apply (pullback.fst r (yoneda.map s)) i.op _,
              NatTrans.naturality_apply (pullback.fst r (yoneda.map s)) j.op _,
              ← NatTrans.comp_app_apply, hfst, NatTrans.comp_app_apply, hw1,
              ← NatTrans.naturality_apply φ i.op _]
            have hage' : φ.app (op L)
                (X.map i.op
                  ((pullback.fst φ (u ≫ pullback.fst r (yoneda.map s))).app (op S) x')) =
                (u ≫ pullback.fst r (yoneda.map s)).app (op L)
                  ((yoneda.obj U).map i.op
                    ((pullback.snd φ (u ≫ pullback.fst r (yoneda.map s))).app (op S) x')) := by
              rw [NatTrans.naturality_apply φ i.op _, hage,
                ← NatTrans.naturality_apply (u ≫ pullback.fst r (yoneda.map s)) i.op _]
            rw [hage', hν,
              NatTrans.naturality_apply (u ≫ pullback.fst r (yoneda.map s)) j.op
                (U.fromSpecResidueField y0), ← NatTrans.comp_app_apply]
          · rw [NatTrans.naturality_apply (pullback.snd r (yoneda.map s)) i.op _,
              ← NatTrans.comp_app_apply, hsnd, hw2, hm1,
              NatTrans.naturality_apply (pullback.snd r (yoneda.map s)) j.op
                (u.app (op (Spec (U.residueField y0))) (U.fromSpecResidueField y0))]
        refine ⟨Points.map vMap (Points.mk ⟨S, hSspec, x'⟩), hc'v, ?_⟩
        simp only [Points.map_mk, hspy', Points.map_mk]
        exact Points.sound ⟨L, hLspec, i, j, hPrel⟩
    rw [hpre]
    have hsp : Continuous (schemePoint U) := by
      rw [show (schemePoint U) =
          fun y0 : U => Points.map (𝟙 (yoneda.obj U)) (schemePoint U y0) from
          funext fun y0 => by rw [pointsMap_id]]
      exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := 𝟙 (yoneda.obj U))
        continuous_coinduced_rng)
    exact (hchartClosed _ (hC.preimage (pointsMap_continuous vMap))).preimage hsp
  have hopen : IsOpen (Points.map fMap '' C)ᶜ := by
    rw [isOpen_iSup_iff]
    intro U
    rw [isOpen_iSup_iff]
    intro u
    rw [isOpen_coinduced, Set.preimage_compl]
    exact isOpen_compl_iff.mpr (hmain U u)
  exact isOpen_compl_iff.mp hopen

end HodgeAtoms.Stack
