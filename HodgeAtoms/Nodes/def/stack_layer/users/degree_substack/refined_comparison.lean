module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_groupoids

/-! # The comparison assembly over the saturated base -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- Comparison assembly: given the saturated marked-map object `ηB` with its comparison iso to the
descended curve, and a prestable map whose curve, markings, and map are identified with the
descended data, the comparison to the refined pullback, the comparison `q` to the original
pullback and the refined comparison `eU` are the canonical ones, satisfying all the marking and
map compatibilities. -/
@[blueprint "def.stack_layer.users.degree_substack.refined_comparison"]
theorem refined_comparison
    (T0 T1 T2 T : Scheme.{u}) (S0 : Scheme.{u})
    (Y : Scheme.{u}) (sY : Y ⟶ S0) (n : ℕ)
    (C0 : Scheme.{u})
    (π0 : C0 ⟶ T0)
    (φ01 : T1 ⟶ T0) (ν : T2 ⟶ T1) (φ' : T ⟶ T2) (φ0 : T ⟶ T0)
    (sT1 : T1 ⟶ S0) (sT2 : T2 ⟶ S0)
    (F : TauCeti.AlgebraicGeometry.PrestableMap (Limits.pullback.snd sY sT1) n)
    (P : TauCeti.AlgebraicGeometry.PointedPrestableFamily T1 n)
    (i : P.total ≅ Limits.pullback π0 φ01)
    (hi : i.hom ≫ Limits.pullback.snd π0 φ01 = P.toBase)
    (x0 : Fin n → (T0 ⟶ C0))
    (hsection : ∀ i, x0 i ≫ π0 = 𝟙 _)
    (x1p : Fin n → (T1 ⟶ Limits.pullback π0 φ01))
    (h1fst : ∀ i, x1p i ≫ Limits.pullback.fst π0 φ01 = φ01 ≫ x0 i)
    (hmarkP : ∀ i', x1p i' ≫ i.inv = P.marking i')
    (f0 : C0 ⟶ Y)
    (hFdesc : ∃ iF : F.curve.total ≅ P.total,
      iF.hom ≫ P.toBase = F.curve.toBase ∧
      (∀ i', F.curve.marking i' ≫ iF.hom = P.marking i') ∧
      iF.inv ≫ (F.map ≫ Limits.pullback.fst sY sT1) =
        i.hom ≫ Limits.pullback.fst π0 φ01 ≫ f0)
    (hG : φ' ≫ (ν ≫ φ01) = φ0)
    (ηB : MarkedMapObject sY sT2 n)
    (iB : Limits.pullback F.curve.toBase ν ≅ ηB.of.obj.curve.total)
    (hiBbase : iB.hom ≫ ηB.of.obj.curve.toBase = Limits.pullback.snd F.curve.toBase ν)
    (hMarkB : ∀ i, ∃ x : T2 ⟶ Limits.pullback F.curve.toBase ν,
      x ≫ Limits.pullback.fst F.curve.toBase ν = ν ≫ F.curve.marking i ∧
      x ≫ Limits.pullback.snd F.curve.toBase ν = 𝟙 _ ∧
      x ≫ iB.hom = ηB.of.obj.curve.marking i)
    (hMapB : iB.hom ≫ (ηB.of.obj.map ≫ Limits.pullback.fst sY sT2) =
      (Limits.pullback.fst F.curve.toBase ν ≫ F.map) ≫
        Limits.pullback.fst sY sT1)
    (sT : T ⟶ S0) (ξ : MarkedMapObject sY sT n)
    (e : Limits.pullback π0 φ0 ≅ ξ.of.obj.curve.total)
    (hebase : e.hom ≫ ξ.of.obj.curve.toBase = Limits.pullback.snd π0 φ0)
    (xU : Fin n → (T ⟶ Limits.pullback π0 φ0))
    (hxUfst : ∀ i, xU i ≫ Limits.pullback.fst π0 φ0 = φ0 ≫ x0 i)
    (hxUsnd : ∀ i, xU i ≫ Limits.pullback.snd π0 φ0 = 𝟙 _)
    (hex : ∀ i, xU i ≫ e.hom = ξ.of.obj.curve.marking i)
    (hef : e.hom ≫ (ξ.of.obj.map ≫ Limits.pullback.fst _ _) =
      Limits.pullback.fst π0 φ0 ≫ f0) :
    ∃ e1 : Limits.pullback π0 (ν ≫ φ01) ≅ ηB.of.obj.curve.total,
      e1.hom ≫ ηB.of.obj.curve.toBase = Limits.pullback.snd π0 (ν ≫ φ01) ∧
      (∀ i, ∃ x1 : T2 ⟶ Limits.pullback π0 (ν ≫ φ01),
        x1 ≫ Limits.pullback.fst π0 (ν ≫ φ01) = (ν ≫ φ01) ≫ x0 i ∧
        x1 ≫ Limits.pullback.snd π0 (ν ≫ φ01) = 𝟙 _ ∧
        x1 ≫ e1.hom = ηB.of.obj.curve.marking i) ∧
      e1.hom ≫ (ηB.of.obj.map ≫ Limits.pullback.fst _ _) =
        Limits.pullback.fst π0 (ν ≫ φ01) ≫ f0 ∧
      ∃ q : Limits.pullback ηB.of.obj.curve.toBase φ' ≅ Limits.pullback π0 φ0,
        q.hom ≫ Limits.pullback.fst π0 φ0 =
          Limits.pullback.fst ηB.of.obj.curve.toBase φ' ≫ e1.inv ≫
            Limits.pullback.fst π0 (ν ≫ φ01) ∧
        q.hom ≫ Limits.pullback.snd π0 φ0 =
          Limits.pullback.snd ηB.of.obj.curve.toBase φ' ∧
        ∃ eU : Limits.pullback ηB.of.obj.curve.toBase φ' ≅ ξ.of.obj.curve.total,
          eU.hom = q.hom ≫ e.hom ∧
          eU.hom ≫ ξ.of.obj.curve.toBase =
            Limits.pullback.snd ηB.of.obj.curve.toBase φ' ∧
          (∀ i, ∃ xU1 : T ⟶ Limits.pullback ηB.of.obj.curve.toBase φ',
            xU1 ≫ Limits.pullback.fst ηB.of.obj.curve.toBase φ' =
              φ' ≫ ηB.of.obj.curve.marking i ∧
            xU1 ≫ Limits.pullback.snd ηB.of.obj.curve.toBase φ' = 𝟙 _ ∧
            xU1 ≫ eU.hom = ξ.of.obj.curve.marking i) ∧
      eU.hom ≫ (ξ.of.obj.map ≫ Limits.pullback.fst _ _) =
            Limits.pullback.fst ηB.of.obj.curve.toBase φ' ≫
              (ηB.of.obj.map ≫ Limits.pullback.fst _ _) := by
  obtain ⟨iF, hFtoBase, hFmark, hFfst⟩ := hFdesc
  have hiT : (iF.hom ≫ i.hom) ≫ Limits.pullback.snd π0 φ01 = F.curve.toBase := by
    calc (iF.hom ≫ i.hom) ≫ Limits.pullback.snd π0 φ01
      _ = iF.hom ≫ (i.hom ≫ Limits.pullback.snd π0 φ01) := Category.assoc _ _ _
      _ = iF.hom ≫ P.toBase := by rw [hi]
      _ = F.curve.toBase := hFtoBase
  have hsqT : IsPullback (iF.hom ≫ i.hom) F.curve.toBase (Limits.pullback.snd π0 φ01) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [hiT, Category.comp_id]⟩
  -- Pasted square for assoc : pullback Fbase ν ≅ pullback π0 (ν ≫ φ01).
  have hPasteA : IsPullback
      (Limits.pullback.fst F.curve.toBase ν ≫ (iF.hom ≫ i.hom) ≫ Limits.pullback.fst π0 φ01)
      (Limits.pullback.snd F.curve.toBase ν) π0 (ν ≫ φ01) := by
    have h1 := (IsPullback.of_hasPullback F.curve.toBase ν).paste_horiz hsqT
    have h2 := h1.paste_horiz (IsPullback.of_hasPullback π0 φ01)
    have hG2 : (ν ≫ 𝟙 _) ≫ φ01 = ν ≫ φ01 := by rw [Category.comp_id]
    rw [hG2] at h2
    exact h2
  set assoc : Limits.pullback F.curve.toBase ν ≅ Limits.pullback π0 (ν ≫ φ01) :=
    hPasteA.isoIsPullback _ _ (IsPullback.of_hasPullback π0 (ν ≫ φ01)) with hassocDef
  have hAfst : assoc.hom ≫ Limits.pullback.fst π0 (ν ≫ φ01) =
      Limits.pullback.fst F.curve.toBase ν ≫ (iF.hom ≫ i.hom) ≫ Limits.pullback.fst π0 φ01 :=
    IsPullback.isoIsPullback_hom_fst _ _ hPasteA (IsPullback.of_hasPullback π0 (ν ≫ φ01))
  have hAsnd : assoc.hom ≫ Limits.pullback.snd π0 (ν ≫ φ01) =
      Limits.pullback.snd F.curve.toBase ν :=
    IsPullback.isoIsPullback_hom_snd _ _ hPasteA (IsPullback.of_hasPullback π0 (ν ≫ φ01))
  have hAinvFst : assoc.inv ≫
      (Limits.pullback.fst F.curve.toBase ν ≫ (iF.hom ≫ i.hom) ≫ Limits.pullback.fst π0 φ01) =
      Limits.pullback.fst π0 (ν ≫ φ01) :=
    IsPullback.isoIsPullback_inv_fst _ _ hPasteA (IsPullback.of_hasPullback π0 (ν ≫ φ01))
  have hAinvSnd : assoc.inv ≫ Limits.pullback.snd F.curve.toBase ν =
      Limits.pullback.snd π0 (ν ≫ φ01) :=
    IsPullback.isoIsPullback_inv_snd _ _ hPasteA (IsPullback.of_hasPullback π0 (ν ≫ φ01))
  -- e1
  set e1 : Limits.pullback π0 (ν ≫ φ01) ≅ ηB.of.obj.curve.total := assoc.symm ≪≫ iB with he1Def
  have he1base : e1.hom ≫ ηB.of.obj.curve.toBase = Limits.pullback.snd π0 (ν ≫ φ01) := by
    calc e1.hom ≫ ηB.of.obj.curve.toBase
        = (assoc.inv ≫ iB.hom) ≫ ηB.of.obj.curve.toBase := rfl
      _ = assoc.inv ≫ (iB.hom ≫ ηB.of.obj.curve.toBase) := Category.assoc _ _ _
      _ = assoc.inv ≫ Limits.pullback.snd F.curve.toBase ν := by rw [hiBbase]
      _ = Limits.pullback.snd π0 (ν ≫ φ01) := hAinvSnd
  have hFF : F.map ≫ Limits.pullback.fst sY sT1 =
      iF.hom ≫ (i.hom ≫ Limits.pullback.fst π0 φ01 ≫ f0) := by
    calc F.map ≫ Limits.pullback.fst sY sT1
        = iF.hom ≫ (iF.inv ≫ (F.map ≫ Limits.pullback.fst sY sT1)) := by
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      _ = iF.hom ≫ (i.hom ≫ Limits.pullback.fst π0 φ01 ≫ f0) := by rw [hFfst]
  have he1map : e1.hom ≫ (ηB.of.obj.map ≫ Limits.pullback.fst _ _) =
      Limits.pullback.fst π0 (ν ≫ φ01) ≫ f0 := by
    have hFac : assoc.inv ≫ (Limits.pullback.fst F.curve.toBase ν ≫
        (iF.hom ≫ (i.hom ≫ (Limits.pullback.fst π0 φ01 ≫ f0)))) =
        (assoc.inv ≫ (Limits.pullback.fst F.curve.toBase ν ≫
          (iF.hom ≫ (i.hom ≫ Limits.pullback.fst π0 φ01)))) ≫ f0 := by
      simp only [Category.assoc]
    have hMid : assoc.inv ≫ (Limits.pullback.fst F.curve.toBase ν ≫ (iF.hom ≫
        (i.hom ≫ Limits.pullback.fst π0 φ01))) = Limits.pullback.fst π0 (ν ≫ φ01) := by
      have h := hAinvFst
      simp only [Category.assoc] at h
      exact h
    calc e1.hom ≫ (ηB.of.obj.map ≫ Limits.pullback.fst _ _)
        = assoc.inv ≫ (iB.hom ≫ (ηB.of.obj.map ≫ Limits.pullback.fst _ _)) := rfl
      _ = assoc.inv ≫ ((Limits.pullback.fst F.curve.toBase ν ≫ F.map) ≫
          Limits.pullback.fst sY sT1) := by rw [hMapB]
      _ = assoc.inv ≫ (Limits.pullback.fst F.curve.toBase ν ≫
          (iF.hom ≫ (i.hom ≫ Limits.pullback.fst π0 φ01 ≫ f0))) := by
          rw [Category.assoc, hFF]
      _ = (assoc.inv ≫ (Limits.pullback.fst F.curve.toBase ν ≫
          (iF.hom ≫ (i.hom ≫ Limits.pullback.fst π0 φ01)))) ≫ f0 := hFac
      _ = Limits.pullback.fst π0 (ν ≫ φ01) ≫ f0 := by rw [hMid]
  have he1mark : ∀ j, ∃ x1 : T2 ⟶ Limits.pullback π0 (ν ≫ φ01),
      x1 ≫ Limits.pullback.fst π0 (ν ≫ φ01) = (ν ≫ φ01) ≫ x0 j ∧
      x1 ≫ Limits.pullback.snd π0 (ν ≫ φ01) = 𝟙 _ ∧
      x1 ≫ e1.hom = ηB.of.obj.curve.marking j := by
    intro j
    obtain ⟨y, hyfst, hysnd, hyim⟩ := hMarkB j
    have hcond : ((ν ≫ φ01) ≫ x0 j) ≫ π0 = 𝟙 _ ≫ (ν ≫ φ01) := by
      simp only [Category.assoc, hsection j, Category.comp_id, Category.id_comp]
    have hxy : (Limits.pullback.lift ((ν ≫ φ01) ≫ x0 j) (𝟙 _) hcond) ≫ assoc.inv = y := by
      have h1 : y ≫ assoc.hom = Limits.pullback.lift ((ν ≫ φ01) ≫ x0 j) (𝟙 _) hcond := by
        apply Limits.pullback.hom_ext
        · calc (y ≫ assoc.hom) ≫ Limits.pullback.fst π0 (ν ≫ φ01)
            = y ≫ (assoc.hom ≫ Limits.pullback.fst π0 (ν ≫ φ01)) := Category.assoc _ _ _
          _ = y ≫ (Limits.pullback.fst F.curve.toBase ν ≫ (iF.hom ≫ i.hom) ≫
              Limits.pullback.fst π0 φ01) := by rw [hAfst]
          _ = (y ≫ Limits.pullback.fst F.curve.toBase ν) ≫ (iF.hom ≫ i.hom) ≫
              Limits.pullback.fst π0 φ01 := by simp only [Category.assoc]
          _ = (ν ≫ F.curve.marking j) ≫ (iF.hom ≫ i.hom) ≫
              Limits.pullback.fst π0 φ01 := by rw [hyfst]
          _ = ν ≫ ((F.curve.marking j ≫ iF.hom) ≫ i.hom) ≫
              Limits.pullback.fst π0 φ01 := by simp only [Category.assoc]
          _ = ν ≫ (P.marking j ≫ i.hom) ≫ Limits.pullback.fst π0 φ01 := by rw [hFmark j]
          _ = ν ≫ ((x1p j ≫ i.inv) ≫ i.hom) ≫ Limits.pullback.fst π0 φ01 := by rw [hmarkP j]
          _ = ν ≫ (x1p j ≫ Limits.pullback.fst π0 φ01) := by
              simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          _ = ν ≫ (φ01 ≫ x0 j) := by rw [h1fst j]
          _ = ((ν ≫ φ01) ≫ x0 j) := by simp only [← Category.assoc]
          _ = (Limits.pullback.lift ((ν ≫ φ01) ≫ x0 j) (𝟙 _) hcond) ≫
              Limits.pullback.fst π0 (ν ≫ φ01) := (Limits.pullback.lift_fst _ _ _).symm
        · calc (y ≫ assoc.hom) ≫ Limits.pullback.snd π0 (ν ≫ φ01)
            = y ≫ (assoc.hom ≫ Limits.pullback.snd π0 (ν ≫ φ01)) := Category.assoc _ _ _
          _ = y ≫ Limits.pullback.snd F.curve.toBase ν := by rw [hAsnd]
          _ = 𝟙 _ := hysnd
          _ = (Limits.pullback.lift ((ν ≫ φ01) ≫ x0 j) (𝟙 _) hcond) ≫
              Limits.pullback.snd π0 (ν ≫ φ01) := (Limits.pullback.lift_snd _ _ _).symm
      have h2 : ((Limits.pullback.lift ((ν ≫ φ01) ≫ x0 j) (𝟙 _) hcond) ≫ assoc.inv) ≫
          assoc.hom = y ≫ assoc.hom := by
        calc ((Limits.pullback.lift ((ν ≫ φ01) ≫ x0 j) (𝟙 _) hcond) ≫ assoc.inv) ≫ assoc.hom
            = (Limits.pullback.lift ((ν ≫ φ01) ≫ x0 j) (𝟙 _) hcond) ≫ (assoc.inv ≫ assoc.hom) :=
              Category.assoc _ _ _
          _ = (Limits.pullback.lift ((ν ≫ φ01) ≫ x0 j) (𝟙 _) hcond) ≫ (𝟙 _) := by
              rw [Iso.inv_hom_id]
          _ = Limits.pullback.lift ((ν ≫ φ01) ≫ x0 j) (𝟙 _) hcond := by
              rw [Category.comp_id]
          _ = y ≫ assoc.hom := h1.symm
      exact Mono.right_cancellation _ _ h2
    refine ⟨Limits.pullback.lift ((ν ≫ φ01) ≫ x0 j) (𝟙 _) hcond,
      Limits.pullback.lift_fst _ _ _, Limits.pullback.lift_snd _ _ _, ?_⟩
    rw [show e1.hom = assoc.inv ≫ iB.hom from rfl]
    calc (Limits.pullback.lift ((ν ≫ φ01) ≫ x0 j) (𝟙 _) hcond) ≫ (assoc.inv ≫ iB.hom)
        = ((Limits.pullback.lift ((ν ≫ φ01) ≫ x0 j) (𝟙 _) hcond) ≫ assoc.inv) ≫ iB.hom :=
          by simp only [← Category.assoc]
      _ = y ≫ iB.hom := by rw [hxy]
      _ = ηB.of.obj.curve.marking j := hyim
  -- q: the comparison between the two iterated pullbacks, domain over T.
  have hsqB : IsPullback iB.inv ηB.of.obj.curve.toBase (Limits.pullback.snd F.curve.toBase ν)
      (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [← hiBbase, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp, Category.comp_id]⟩
  have hPasteQ : IsPullback
      (Limits.pullback.fst ηB.of.obj.curve.toBase φ' ≫ iB.inv ≫
        (Limits.pullback.fst F.curve.toBase ν ≫ (iF.hom ≫ i.hom)) ≫
        Limits.pullback.fst π0 φ01)
      (Limits.pullback.snd ηB.of.obj.curve.toBase φ') π0 φ0 := by
    have h1 := (IsPullback.of_hasPullback ηB.of.obj.curve.toBase φ').paste_horiz hsqB
    have h2 := h1.paste_horiz hPasteA
    have hG3 : (φ' ≫ 𝟙 _) ≫ (ν ≫ φ01) = φ0 := by rw [Category.comp_id]; exact hG
    rw [hG3] at h2
    exact h2
  set q : Limits.pullback ηB.of.obj.curve.toBase φ' ≅ Limits.pullback π0 φ0 :=
    hPasteQ.isoIsPullback _ _ (IsPullback.of_hasPullback π0 φ0) with hqDef
  have hqFst : q.hom ≫ Limits.pullback.fst π0 φ0 =
      Limits.pullback.fst ηB.of.obj.curve.toBase φ' ≫ iB.inv ≫
        (Limits.pullback.fst F.curve.toBase ν ≫ (iF.hom ≫ i.hom)) ≫
          Limits.pullback.fst π0 φ01 :=
    IsPullback.isoIsPullback_hom_fst _ _ hPasteQ (IsPullback.of_hasPullback π0 φ0)
  have hqSnd : q.hom ≫ Limits.pullback.snd π0 φ0 =
      Limits.pullback.snd ηB.of.obj.curve.toBase φ' :=
    IsPullback.isoIsPullback_hom_snd _ _ hPasteQ (IsPullback.of_hasPullback π0 φ0)
  have hqfste1 : q.hom ≫ Limits.pullback.fst π0 φ0 =
      Limits.pullback.fst ηB.of.obj.curve.toBase φ' ≫ e1.inv ≫
        Limits.pullback.fst π0 (ν ≫ φ01) := by
    calc q.hom ≫ Limits.pullback.fst π0 φ0
        = Limits.pullback.fst ηB.of.obj.curve.toBase φ' ≫ iB.inv ≫
          (Limits.pullback.fst F.curve.toBase ν ≫ (iF.hom ≫ i.hom)) ≫
            Limits.pullback.fst π0 φ01 := hqFst
      _ = Limits.pullback.fst ηB.of.obj.curve.toBase φ' ≫ e1.inv ≫
          Limits.pullback.fst π0 (ν ≫ φ01) := by
            rw [show e1.inv = iB.inv ≫ assoc.hom from rfl,
              Category.assoc iB.inv assoc.hom (Limits.pullback.fst π0 (ν ≫ φ01)), hAfst]
            simp only [Category.assoc]
  -- eU
  set eU : Limits.pullback ηB.of.obj.curve.toBase φ' ≅ ξ.of.obj.curve.total := q ≪≫ e with heUDef
  have heUbase : eU.hom ≫ ξ.of.obj.curve.toBase =
      Limits.pullback.snd ηB.of.obj.curve.toBase φ' := by
    calc eU.hom ≫ ξ.of.obj.curve.toBase
        = (q.hom ≫ e.hom) ≫ ξ.of.obj.curve.toBase := rfl
      _ = q.hom ≫ (e.hom ≫ ξ.of.obj.curve.toBase) := Category.assoc _ _ _
      _ = q.hom ≫ Limits.pullback.snd π0 φ0 := by rw [hebase]
      _ = Limits.pullback.snd ηB.of.obj.curve.toBase φ' := hqSnd
  have heUmap : eU.hom ≫ (ξ.of.obj.map ≫ Limits.pullback.fst _ _) =
      Limits.pullback.fst ηB.of.obj.curve.toBase φ' ≫
        (ηB.of.obj.map ≫ Limits.pullback.fst _ _) := by
    calc eU.hom ≫ (ξ.of.obj.map ≫ Limits.pullback.fst _ _)
        = (q.hom ≫ e.hom) ≫ (ξ.of.obj.map ≫ Limits.pullback.fst _ _) := rfl
      _ = q.hom ≫ (e.hom ≫ (ξ.of.obj.map ≫ Limits.pullback.fst _ _)) :=
          Category.assoc _ _ _
      _ = q.hom ≫ (Limits.pullback.fst π0 φ0 ≫ f0) := by rw [hef]
      _ = (q.hom ≫ Limits.pullback.fst π0 φ0) ≫ f0 := (Category.assoc _ _ _).symm
      _ = (Limits.pullback.fst ηB.of.obj.curve.toBase φ' ≫ iB.inv ≫
          (Limits.pullback.fst F.curve.toBase ν ≫ (iF.hom ≫ i.hom)) ≫
            Limits.pullback.fst π0 φ01) ≫ f0 := by rw [hqFst]
      _ = Limits.pullback.fst ηB.of.obj.curve.toBase φ' ≫ (ηB.of.obj.map ≫
          Limits.pullback.fst sY sT2) := by
            have hη : ηB.of.obj.map ≫ Limits.pullback.fst sY sT2 =
                iB.inv ≫ (Limits.pullback.fst F.curve.toBase ν ≫
                  (iF.hom ≫ (i.hom ≫ (Limits.pullback.fst π0 φ01 ≫ f0)))) := by
              calc ηB.of.obj.map ≫ Limits.pullback.fst sY sT2
                  = iB.inv ≫ (iB.hom ≫ (ηB.of.obj.map ≫ Limits.pullback.fst sY sT2)) := by
                    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
                _ = iB.inv ≫ ((Limits.pullback.fst F.curve.toBase ν ≫ F.map) ≫
                      Limits.pullback.fst sY sT1) := by rw [hMapB]
                _ = iB.inv ≫ (Limits.pullback.fst F.curve.toBase ν ≫
                      (iF.hom ≫ (i.hom ≫ (Limits.pullback.fst π0 φ01 ≫ f0)))) := by
                      rw [Category.assoc, hFF]
            rw [hη]
            simp only [Category.assoc]
  have heUmark : ∀ j, ∃ xU1 : T ⟶ Limits.pullback ηB.of.obj.curve.toBase φ',
      xU1 ≫ Limits.pullback.fst ηB.of.obj.curve.toBase φ' =
        φ' ≫ ηB.of.obj.curve.marking j ∧
      xU1 ≫ Limits.pullback.snd ηB.of.obj.curve.toBase φ' = 𝟙 _ ∧
      xU1 ≫ eU.hom = ξ.of.obj.curve.marking j := by
    intro j
    obtain ⟨y, hyfst, hysnd, hyim⟩ := hMarkB j
    have hcond : (φ' ≫ ηB.of.obj.curve.marking j) ≫ ηB.of.obj.curve.toBase = 𝟙 _ ≫ φ' := by
      rw [Category.assoc, ηB.of.obj.curve.marking_comp_toBase, Category.comp_id,
        Category.id_comp]
    let xU1 : T ⟶ Limits.pullback ηB.of.obj.curve.toBase φ' :=
      Limits.pullback.lift (φ' ≫ ηB.of.obj.curve.marking j) (𝟙 _) hcond
    have hmi : ηB.of.obj.curve.marking j ≫ iB.inv = y := by
      calc ηB.of.obj.curve.marking j ≫ iB.inv = (y ≫ iB.hom) ≫ iB.inv := by rw [hyim]
        _ = y ≫ (iB.hom ≫ iB.inv) := Category.assoc _ _ _
        _ = y ≫ (𝟙 _) := by rw [Iso.hom_inv_id]
        _ = y := by rw [Category.comp_id]
    have hx : xU1 ≫ q.hom = xU j := by
      apply Limits.pullback.hom_ext
      · calc (xU1 ≫ q.hom) ≫ Limits.pullback.fst π0 φ0
            = xU1 ≫ (q.hom ≫ Limits.pullback.fst π0 φ0) := Category.assoc _ _ _
          _ = xU1 ≫ (Limits.pullback.fst ηB.of.obj.curve.toBase φ' ≫ iB.inv ≫
              (Limits.pullback.fst F.curve.toBase ν ≫ (iF.hom ≫ i.hom)) ≫
                Limits.pullback.fst π0 φ01) := by rw [hqFst]
          _ = (xU1 ≫ Limits.pullback.fst ηB.of.obj.curve.toBase φ') ≫
              (iB.inv ≫ (Limits.pullback.fst F.curve.toBase ν ≫ (iF.hom ≫ i.hom)) ≫
                Limits.pullback.fst π0 φ01) := by simp only [Category.assoc]
          _ = (φ' ≫ ηB.of.obj.curve.marking j) ≫ (iB.inv ≫
              (Limits.pullback.fst F.curve.toBase ν ≫ (iF.hom ≫ i.hom)) ≫
                Limits.pullback.fst π0 φ01) :=
              by rw [show xU1 ≫ Limits.pullback.fst ηB.of.obj.curve.toBase φ' =
                φ' ≫ ηB.of.obj.curve.marking j from Limits.pullback.lift_fst _ _ _]
          _ = φ' ≫ (ηB.of.obj.curve.marking j ≫ (iB.inv ≫
              ((Limits.pullback.fst F.curve.toBase ν ≫ (iF.hom ≫ i.hom)) ≫
                Limits.pullback.fst π0 φ01))) := (Category.assoc _ _ _).symm
          _ = φ' ≫ ((ηB.of.obj.curve.marking j ≫ iB.inv) ≫
              ((Limits.pullback.fst F.curve.toBase ν ≫ (iF.hom ≫ i.hom)) ≫
                Limits.pullback.fst π0 φ01)) := by
              simp only [Category.assoc]
          _ = φ' ≫ (y ≫ ((Limits.pullback.fst F.curve.toBase ν ≫ (iF.hom ≫ i.hom)) ≫
                Limits.pullback.fst π0 φ01)) := by
              rw [hmi]
          _ = φ' ≫ ((ν ≫ F.curve.marking j) ≫ (iF.hom ≫ i.hom) ≫
                Limits.pullback.fst π0 φ01) := by
                simp only [← Category.assoc, hyfst]
          _ = φ' ≫ (ν ≫ ((F.curve.marking j ≫ iF.hom) ≫ i.hom) ≫
                Limits.pullback.fst π0 φ01) := by simp only [Category.assoc]
          _ = φ' ≫ (ν ≫ (P.marking j ≫ i.hom) ≫ Limits.pullback.fst π0 φ01) := by
                rw [hFmark j]
          _ = φ' ≫ (ν ≫ (x1p j) ≫ Limits.pullback.fst π0 φ01) := by
                rw [← hmarkP j]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          _ = φ' ≫ (ν ≫ (φ01 ≫ x0 j)) := by rw [h1fst j]
          _ = φ' ≫ ((ν ≫ φ01) ≫ x0 j) := by simp only [Category.assoc]
          _ = ((φ' ≫ (ν ≫ φ01)) ≫ x0 j) := (Category.assoc _ _ _).symm
          _ = (φ0 ≫ x0 j) := by rw [hG]
          _ = xU j ≫ Limits.pullback.fst π0 φ0 := (hxUfst j).symm
      · calc (xU1 ≫ q.hom) ≫ Limits.pullback.snd π0 φ0
            = xU1 ≫ (q.hom ≫ Limits.pullback.snd π0 φ0) := Category.assoc _ _ _
          _ = xU1 ≫ Limits.pullback.snd ηB.of.obj.curve.toBase φ' := by rw [hqSnd]
          _ = 𝟙 _ := Limits.pullback.lift_snd _ _ _
          _ = xU j ≫ Limits.pullback.snd π0 φ0 := by rw [hxUsnd j]
    refine ⟨xU1, Limits.pullback.lift_fst _ _ _, Limits.pullback.lift_snd _ _ _, ?_⟩
    calc xU1 ≫ eU.hom = (xU1 ≫ q.hom) ≫ e.hom := rfl
      _ = xU j ≫ e.hom := by rw [hx]
      _ = ξ.of.obj.curve.marking j := hex j
  exact ⟨e1, he1base, he1mark, he1map, q, hqfste1, hqSnd, q ≪≫ e, rfl, heUbase, heUmark, heUmap⟩


end HodgeAtoms.Stack
