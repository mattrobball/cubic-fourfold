module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Snc.Defs
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import Hironaka.Algebra.Local.RegularQuotientDim
import Hironaka.Scheme.BlowUp.Descent
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.ProductCenter
import Hironaka.Scheme.BlowUp.Transform.StrictTransform
import Hironaka.Scheme.IdealSheaf.StalkIdeal
import Hironaka.Scheme.Smooth.AdaptedCoordinates
import Hironaka.Scheme.Snc.Coordinates
import Hironaka.Scheme.Snc.Family
import Hironaka.Scheme.Snc.HasSncWith
import Hironaka.Scheme.Snc.TotalTransformChartComputation
import Hironaka.Scheme.Snc.TotalTransformSmoothBlowUp
import Hironaka.Scheme.Snc.TotalTransformSnc
import Hironaka.Scheme.Snc.TrivialTotalTransform
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.RingTheory.RegularLocalRing.Basic

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- For a smooth closed center in a smooth projective complex variety, the exceptional divisor of
the blow-up of the product along the center in the zero fiber and the strict transform of that
fiber meet transversely along the exceptional divisor of the blow-up of the variety. The strict
transform is canonically the blow-up of the center, and the two local boundary ideals are generated
by disjoint subsets of a regular system of parameters. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection"]
theorem HodgeAtoms.transverse_exceptional_intersection
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (fX : X ⟶ Spec (.of ℂ))
    (fZ : I.subscheme ⟶ Spec (.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    (zero : Spec (.of ℂ) ⟶ ProjectiveSpace (Fin 2) (Spec (.of ℂ)))
    [IsClosedImmersion zero]
    (hzero : zero ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) = 𝟙 _) :
    let p := ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
    let slice : X ⟶ pullback fX p :=
      pullback.lift (𝟙 X) (fX ≫ zero) (by
        change 𝟙 X ≫ fX = (fX ≫ zero) ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
        rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
    let J := slice.ker
    let K := I.comap (pullback.fst fX p) ⊔ J
    let W := K.blowUp
    let T := J.strictTransform K
    let E := K.exceptionalDivisor
    E.IsSncBoundaryWith T ∧
      ∃ eT : I.blowUp ≅ T.subscheme,
        eT.hom ≫ T.subschemeι ≫ K.blowUpπ = I.blowUpπ ≫ slice ∧
        (E.comap T.subschemeι).comap eT.hom = I.exceptionalDivisor ∧
        ∀ x : I.blowUp, x ∈ I.exceptionalDivisor.support →
          ∃ (n : ℕ) (z : Fin n → W.presheaf.stalk ((eT.hom ≫ T.subschemeι) x)),
            IsLocalRing.IsRegularSystemOfParameters z ∧
            ∃ sE sT : Finset (Fin n),
              (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal E) ((eT.hom ≫ T.subschemeι) x) = Ideal.span (z '' ↑sE) ∧
              (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal T) ((eT.hom ≫ T.subschemeι) x) = Ideal.span (z '' ↑sT) ∧
              Disjoint sE sT := by
  classical
  extract_lets p slice J K W T E
  -- Step 1: Identify `J.subscheme` with `X`, `T.subscheme` with `I.blowUp`,
  -- and the pullback of `E` along `eT.hom ≫ T.subschemeι` with `I.exceptionalDivisor`.
  have hfst : slice ≫ pullback.fst fX p = 𝟙 X := by
    rw [pullback.lift_fst]
  have hsliceCI : IsClosedImmersion slice := by
    have houter : IsPullback (slice ≫ pullback.fst fX p) fX fX (zero ≫ p) := by
      have hsq : IsPullback (𝟙 X) fX fX (𝟙 (Spec (.of ℂ))) :=
        IsPullback.of_horiz_isIso ⟨by simp⟩
      rw [← hfst, ← hzero] at hsq
      exact hsq
    have hright : IsPullback (pullback.fst fX p) (pullback.snd fX p) fX p :=
      IsPullback.of_hasPullback fX p
    have hcomm : slice ≫ pullback.snd fX p = fX ≫ zero := by
      rw [pullback.lift_snd]
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_right houter hcomm hright).flip inferInstance
  let _ : IsClosedImmersion slice := hsliceCI
  have hker : J.subschemeι.ker = slice.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
  let eLift : X ⟶ J.subscheme := IsClosedImmersion.lift J.subschemeι slice hker.le
  let _ : IsIso eLift := IsClosedImmersion.isIso_lift J.subschemeι slice hker
  let eSlice : X ≅ J.subscheme := asIso eLift
  have heSlice : eSlice.hom ≫ J.subschemeι = slice :=
    IsClosedImmersion.lift_fac _ _ _
  have hKslice : K.comap slice = I := by
    have hJbot : J.comap slice = ⊥ := by
      rw [← heSlice, Scheme.IdealSheafData.comap_comp,
        Scheme.IdealSheafData.comap_subschemeι_eq_bot, Scheme.IdealSheafData.comap_bot]
    rw [Scheme.IdealSheafData.comap_sup, ← Scheme.IdealSheafData.comap_comp, hJbot, hfst,
      Scheme.IdealSheafData.comap_id, sup_bot_eq]
  have hrest : K.comap J.subschemeι = I.comap eSlice.inv := by
    have hcomapHom : (K.comap J.subschemeι).comap eSlice.hom = I := by
      rw [← Scheme.IdealSheafData.comap_comp, heSlice, hKslice]
    rw [← Scheme.IdealSheafData.comap_id (K.comap J.subschemeι), ← eSlice.inv_hom_id,
      Scheme.IdealSheafData.comap_comp, hcomapHom]
  have hπ' : IsBlowUp (K.comap J.subschemeι) (I.blowUpπ ≫ eSlice.hom) := by
    rw [hrest]
    exact IsBlowUp.comp_iso (Scheme.IdealSheafData.blowUp.isBlowUp (I := I)) eSlice
  obtain ⟨eT₀, heT⟩ := exists_iso_strictTransform_subscheme
    (Scheme.IdealSheafData.blowUp.isBlowUp (I := K)) hπ'
  let eT : I.blowUp ≅ T.subscheme := eT₀
  have hE : E = K.comap K.blowUpπ := rfl
  have hTι : T.subschemeι =
      (J.strictTransformAlong K.blowUpπ (K.comap K.blowUpπ)).subschemeι := rfl
  have hIE : I.exceptionalDivisor = I.comap I.blowUpπ := rfl
  have heT_comm : eT.hom ≫ T.subschemeι ≫ K.blowUpπ = I.blowUpπ ≫ slice :=
    heT.trans (by rw [Category.assoc, heSlice])
  have heT_exc : (E.comap T.subschemeι).comap eT.hom = I.exceptionalDivisor := by
    calc
      (E.comap T.subschemeι).comap eT.hom
          = (K.comap (T.subschemeι ≫ K.blowUpπ)).comap eT.hom := by
            rw [hE, Scheme.IdealSheafData.comap_comp]
      _ = K.comap (eT.hom ≫ T.subschemeι ≫ K.blowUpπ) :=
            (Scheme.IdealSheafData.comap_comp K eT.hom (T.subschemeι ≫ K.blowUpπ)).symm
      _ = K.comap (I.blowUpπ ≫ slice) := by
            rw [heT_comm]
      _ = (K.comap slice).comap I.blowUpπ :=
            Scheme.IdealSheafData.comap_comp K I.blowUpπ slice
      _ = I.comap I.blowUpπ := by
            rw [hKslice]
      _ = I.exceptionalDivisor := hIE.symm
  -- Step 2: Apply `totalTransform_isSnc` to the single-component divisor family `F = {J}` on
  -- `Y = X ×_ℂ ℙ¹` and the center `K = Z × {0}`.
  let Y : Scheme.{0} := pullback fX p
  let fY : Y ⟶ Spec (.of ℂ) := pullback.fst fX p ≫ fX
  let _ : SmoothOfRelativeDimension 1 p :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  let _ : SmoothOfRelativeDimension 1 (pullback.fst fX p) := inferInstance
  let _ : Smooth (pullback.fst fX p) := SmoothOfRelativeDimension.smooth 1 (pullback.fst fX p)
  have hfY_smooth : Smooth fY := inferInstance
  let _ : Smooth fY := hfY_smooth
  let _ : SmoothOfRelativeDimension 1 ((⊤ : Y.Opens).ι ≫ pullback.fst fX p) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) ((⊤ : Y.Opens).ι ≫ pullback.fst fX p))
  have hJ_cartier : J.IsEffectiveCartier :=
    Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id slice hfst ⊤ (Set.subset_univ _)
  have hJfY : J.subschemeι ≫ fY = eSlice.inv ≫ fX := by
    have hJι : J.subschemeι = eSlice.inv ≫ slice := by
      rw [Iso.eq_inv_comp, heSlice]
    rw [hJι]
    simp only [fY, Category.assoc]
    rw [← Category.assoc slice, hfst, Category.id_comp]
  have hJsub_smooth : Smooth (J.subschemeι ≫ fY) := by
    rw [hJfY]
    infer_instance
  let _ : Smooth (J.subschemeι ≫ fY) := hJsub_smooth
  have hJ_stalk_gen : ∀ y ∈ J.support,
      ∃ t : Y.presheaf.stalk y,
        t ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk y) ∧
        t ∉ IsLocalRing.maximalIdeal (Y.presheaf.stalk y) ^ 2 ∧
        (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y = Ideal.span {t} ∧
        ringKrullDim (Y.presheaf.stalk y ⧸ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y) + 1 =
          ringKrullDim (Y.presheaf.stalk y) := by
    intro y hy
    let _ : IsRegularLocalRing (Y.presheaf.stalk y) := isRegularLocalRing_stalk fY y
    let _ : IsRegularLocalRing (Y.presheaf.stalk y ⧸ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y) :=
      isRegularLocalRing_quotient_stalkIdeal J fY hy
    obtain ⟨n, c, x, hcn, hn, hmax, hJspan, hdim⟩ :=
      IsLocalRing.exists_regularSystemOfParameters_of_quotient_and_ringKrullDim ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J)
          y)
    obtain ⟨_, ⟨U, hU, rfl⟩, hyU, _⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (show y ∈ (⊤ : Y.Opens) from trivial) isOpen_univ
    obtain ⟨g, hg_reg, hg_map⟩ := hJ_cartier.exists_map_germ_eq_span_singleton ⟨U, hU⟩ hyU
    have hg_stalk : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y = Ideal.span {g} :=
      (Scheme.IdealSheafData.stalkIdeal_eq_map_germ J ⟨U, hU⟩ hyU).trans hg_map
    have hg_nzd : g ∈ nonZeroDivisors (Y.presheaf.stalk y) :=
      mem_nonZeroDivisors_iff_right.mpr fun b hb => hg_reg (by simpa [smul_eq_mul, mul_comm] using hb)
    let s : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < c)
    have hs_coe : (s : Set (Fin n)) = {j : Fin n | j.val < c} := by
      ext j
      simp [s]
    have hspan_eq : Ideal.span (x '' (s : Set (Fin n))) = Ideal.span {g} := by
      rw [hs_coe, ← hJspan, hg_stalk]
    obtain ⟨j, hsj⟩ := exists_eq_singleton_of_span_image_eq_span_singleton hmax hn hg_nzd hspan_eq
    have hc_eq : c = 1 := by
      have hcard : s.card = c := by
        have hbij : s = (Finset.univ : Finset (Fin c)).map ⟨Fin.castLE hcn, Fin.castLE_injective hcn⟩ := by
          ext k
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hk
            exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
          · rintro ⟨a, rfl⟩
            exact a.isLt
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [hsj, Finset.card_singleton] at hcard
      exact hcard.symm
    have hJxj : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y = Ideal.span {x j} := by
      rw [hJspan, ← hs_coe, hsj, Finset.coe_singleton, Set.image_singleton]
    have hxj := mem_maximalIdeal_and_notMem_sq_of_span_eq ⟨hmax.symm, hn⟩ j
    refine ⟨x j, hxj.1, hxj.2, hJxj, ?_⟩
    simpa [hc_eq] using hdim
  have hJ_smoothDivisor : IsSmoothDivisor J :=
    ⟨⟨fun z => isRegularLocalRing_stalk (J.subschemeι ≫ fY) z⟩, fun y hy => by
      obtain ⟨t, ht1, ht2, ht3, _⟩ := hJ_stalk_gen y hy
      exact ⟨t, ht1, ht2, ht3⟩⟩
  let F : Scheme.DivisorFamily Y :=
    { ι := PUnit.{1}
      component := fun _ => J }
  have hF_isSnc : F.IsSnc :=
    ⟨fun _ => hJ_smoothDivisor.1, fun y => by
      let _ : IsRegularLocalRing (Y.presheaf.stalk y) := isRegularLocalRing_stalk fY y
      exact exists_snc_data_of_unique F.component J (fun _ => rfl) hJ_smoothDivisor⟩
  have hKsub_smooth : Smooth (K.subschemeι ≫ fY) := by
    have hle_ker_of_comap_bot :
        ∀ {A B : Scheme.{0}} (L : B.IdealSheafData) (g : A ⟶ B),
          L.comap g = ⊥ → L ≤ g.ker := by
      intro A B L g hbot
      rw [Scheme.IdealSheafData.le_ker_iff]
      intro U V hVU a ha
      have hmem : (g.appLE U.1 V.1 hVU).hom a ∈ (L.comap g).ideal V := by
        rw [Scheme.IdealSheafData.ideal_comap_of_le L g U V hVU]
        exact Ideal.mem_map_of_mem _ ha
      rw [hbot] at hmem
      exact (Submodule.mem_bot _).mp hmem
    have hJK : J ≤ K := le_sup_right
    let incJK : K.subscheme ⟶ J.subscheme := Scheme.IdealSheafData.inclusion hJK
    have hincJK : incJK ≫ J.subschemeι = K.subschemeι :=
      Scheme.IdealSheafData.inclusion_subschemeι hJK
    have hK_to_X_comp : (incJK ≫ eSlice.inv) ≫ slice = K.subschemeι := by
      rw [Category.assoc, ← heSlice, Iso.inv_hom_id_assoc, hincJK]
    have hI_le : I ≤ (incJK ≫ eSlice.inv).ker :=
      hle_ker_of_comap_bot I (incJK ≫ eSlice.inv) (by
        rw [← hKslice, ← Scheme.IdealSheafData.comap_comp, hK_to_X_comp,
          Scheme.IdealSheafData.comap_subschemeι_eq_bot])
    have hI_ker_le : I.subschemeι.ker ≤ (incJK ≫ eSlice.inv).ker := by
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact hI_le
    let u : K.subscheme ⟶ I.subscheme :=
      IsClosedImmersion.lift I.subschemeι (incJK ≫ eSlice.inv) hI_ker_le
    have hu : u ≫ I.subschemeι = incJK ≫ eSlice.inv := IsClosedImmersion.lift_fac _ _ _
    have hK_le : K ≤ (I.subschemeι ≫ slice).ker :=
      hle_ker_of_comap_bot K (I.subschemeι ≫ slice) (by
        rw [Scheme.IdealSheafData.comap_comp, hKslice,
          Scheme.IdealSheafData.comap_subschemeι_eq_bot])
    have hK_ker_le : K.subschemeι.ker ≤ (I.subschemeι ≫ slice).ker := by
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact hK_le
    let v : I.subscheme ⟶ K.subscheme :=
      IsClosedImmersion.lift K.subschemeι (I.subschemeι ≫ slice) hK_ker_le
    have hv : v ≫ K.subschemeι = I.subschemeι ≫ slice := IsClosedImmersion.lift_fac _ _ _
    have huv : u ≫ v = 𝟙 K.subscheme := by
      rw [← cancel_mono K.subschemeι, Category.assoc, hv, Category.id_comp, ← Category.assoc,
        hu, hK_to_X_comp]
    have hvu : v ≫ u = 𝟙 I.subscheme := by
      rw [← cancel_mono (I.subschemeι ≫ slice), Category.id_comp]
      calc
        (v ≫ u) ≫ I.subschemeι ≫ slice = v ≫ (u ≫ I.subschemeι) ≫ slice := by
          simp only [Category.assoc]
        _ = v ≫ K.subschemeι := by rw [hu, hK_to_X_comp]
        _ = I.subschemeι ≫ slice := hv
    let eK : K.subscheme ≅ I.subscheme := ⟨u, v, huv, hvu⟩
    let _ : IsIso eK.hom := eK.isIso_hom
    have hKfY : K.subschemeι ≫ fY = eK.hom ≫ fZ := by
      calc
        K.subschemeι ≫ fY = ((incJK ≫ eSlice.inv) ≫ slice) ≫ pullback.fst fX p ≫ fX := by
          rw [hK_to_X_comp]
        _ = (u ≫ I.subschemeι) ≫ (slice ≫ pullback.fst fX p) ≫ fX := by
          rw [← hu]
          simp only [Category.assoc]
        _ = eK.hom ≫ fZ := by
          rw [hfst, Category.id_comp, Category.assoc, hcompat]
    rw [hKfY]
    infer_instance
  let _ : Smooth (K.subschemeι ≫ fY) := hKsub_smooth
  have hF_hasSncWith_K : F.HasSncWith K := by
    intro y hyK
    have hJK : J ≤ K := le_sup_right
    have hyJ : y ∈ J.support := Scheme.IdealSheafData.support_antitone hJK hyK
    let _ : IsRegularLocalRing (Y.presheaf.stalk y) := isRegularLocalRing_stalk fY y
    let _ : IsRegularLocalRing (Y.presheaf.stalk y ⧸ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y) :=
      isRegularLocalRing_quotient_stalkIdeal J fY hyJ
    let _ : IsRegularLocalRing (Y.presheaf.stalk y ⧸ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal K) y) :=
      isRegularLocalRing_quotient_stalkIdeal K fY hyK
    obtain ⟨t, ht_mem, _, hJt, hdimJ⟩ := hJ_stalk_gen y hyJ
    let R := Y.presheaf.stalk y
    let q : R →+* R ⧸ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y := Ideal.Quotient.mk ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y)
    let Kbar : Ideal (R ⧸ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y) := Ideal.map q ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal K) y)
    have hJK_stalk : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y ≤ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal K) y :=
      Scheme.IdealSheafData.stalkIdeal_mono hJK y
    let eQuot : (R ⧸ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y) ⧸ Kbar ≃+* R ⧸ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal K) y :=
      DoubleQuot.quotQuotEquivQuotOfLE hJK_stalk
    let _ : IsRegularLocalRing ((R ⧸ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y) ⧸ Kbar) :=
      IsRegularLocalRing.of_ringEquiv eQuot.symm
    obtain ⟨m, c, wbar, hcm, hm, hwbar_max, hwbar_K, _⟩ :=
      IsLocalRing.exists_regularSystemOfParameters_of_quotient_and_ringKrullDim Kbar
    have hlift : ∀ j : Fin m, ∃ r : R, q r = wbar j ∧ (j.val < c → r ∈ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal K) y) := by
      intro j
      by_cases hj : j.val < c
      · have hwj : wbar j ∈ Kbar := by
          rw [hwbar_K]
          exact Ideal.subset_span ⟨j, hj, rfl⟩
        obtain ⟨r, hrK, hrq⟩ :=
          (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hwj
        exact ⟨r, hrq, fun _ => hrK⟩
      · obtain ⟨r, hrq⟩ := Ideal.Quotient.mk_surjective (wbar j)
        exact ⟨r, hrq, fun h => absurd h hj⟩
    choose w hwq hwK using hlift
    let z : Fin (m + 1) → R := Fin.cons t w
    have hspan_z : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        refine Fin.cases ?_ ?_ i
        · exact ht_mem
        · intro j
          have hmem_bar : q (w j) ∈ IsLocalRing.maximalIdeal (R ⧸ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y) := by
            rw [hwq j, hwbar_max]
            exact Ideal.subset_span ⟨j, rfl⟩
          by_contra hnot
          have hu : IsUnit (w j) :=
            (IsLocalRing.notMem_maximalIdeal.mp hnot)
          have hqu : IsUnit (q (w j)) := hu.map q
          exact IsLocalRing.notMem_maximalIdeal.mpr hqu hmem_bar
      · intro a ha
        have ha_bar : q a ∈ Ideal.map q (Ideal.span (Set.range w)) := by
          rw [Ideal.map_span, ← Set.range_comp]
          have hcomp : q ∘ w = wbar := funext hwq
          rw [hcomp, ← hwbar_max]
          have ha_nonunit : ¬ IsUnit a := IsLocalRing.mem_maximalIdeal a |>.mp ha
          refine (IsLocalRing.mem_maximalIdeal (q a)).mpr fun hqu => ha_nonunit ?_
          obtain ⟨u, hu⟩ := hqu
          obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y)ˣ).1
          have h1 : q (a * b - 1) = 0 := by
            rw [map_sub, map_mul, map_one, ← hu, hb]
            simp
          have hmemJ : a * b - 1 ∈ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y := Ideal.Quotient.eq_zero_iff_mem.mp h1
          have hmemMax : a * b - 1 ∈ IsLocalRing.maximalIdeal R := by
            rw [hJt] at hmemJ
            exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht_mem) hmemJ
          have h1not : (1 : R) ∉ IsLocalRing.maximalIdeal R := fun h =>
            (IsLocalRing.maximalIdeal.isMaximal R).ne_top
              (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
          have hab_unit : IsUnit (a * b) := by
            by_contra hab
            have habm : a * b ∈ IsLocalRing.maximalIdeal R :=
              (IsLocalRing.mem_maximalIdeal _).mpr hab
            exact h1not (by simpa using sub_mem habm hmemMax)
          exact isUnit_of_mul_isUnit_left hab_unit
        obtain ⟨b, hb_span, hqb⟩ :=
          (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp ha_bar
        have hsubJ : a - b ∈ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y :=
          Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hqb, sub_self])
        have hsub_span : a - b ∈ Ideal.span (Set.range z) := by
          rw [hJt] at hsubJ
          exact Ideal.span_mono (by
            rintro _ rfl
            exact ⟨0, rfl⟩) hsubJ
        have hb_span_z : b ∈ Ideal.span (Set.range z) :=
          Ideal.span_mono (by
            rintro _ ⟨j, rfl⟩
            exact ⟨j.succ, rfl⟩) hb_span
        simpa using add_mem hsub_span hb_span_z
    have hdim_z : ((m + 1 : ℕ) : WithBot ℕ∞) = ringKrullDim R := by
      rw [Nat.cast_add, Nat.cast_one, hm, hdimJ]
    let sK : Finset (Fin (m + 1)) :=
      insert 0 ((Finset.univ.filter (fun j : Fin m => j.val < c)).map
        ⟨Fin.succ, Fin.succ_injective m⟩)
    have hK_span : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal K) y = Ideal.span (z '' (sK : Set (Fin (m + 1)))) := by
      apply le_antisymm
      · intro a haK
        have ha_bar : q a ∈ Ideal.map q (Ideal.span (w '' {j : Fin m | j.val < c})) := by
          rw [Ideal.map_span, ← Set.image_comp]
          have hcomp : q ∘ w = wbar := funext hwq
          rw [hcomp, ← hwbar_K]
          exact Ideal.mem_map_of_mem q haK
        obtain ⟨b, hb_span, hqb⟩ :=
          (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp ha_bar
        have hsubJ : a - b ∈ (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) y :=
          Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hqb, sub_self])
        have hsub_span : a - b ∈ Ideal.span (z '' (sK : Set (Fin (m + 1)))) := by
          rw [hJt] at hsubJ
          exact Ideal.span_mono (by
            rintro _ rfl
            exact ⟨0, Finset.mem_coe.mpr (Finset.mem_insert_self 0 _), rfl⟩) hsubJ
        have hb_span_z : b ∈ Ideal.span (z '' (sK : Set (Fin (m + 1)))) :=
          Ideal.span_mono (by
            rintro _ ⟨j, hj, rfl⟩
            refine ⟨j.succ, Finset.mem_coe.mpr (Finset.mem_insert_of_mem ?_), rfl⟩
            exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩)
            hb_span
        simpa using add_mem hsub_span hb_span_z
      · rw [Ideal.span_le]
        rintro _ ⟨i, hi, rfl⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hi) with rfl | hi'
        · exact hJK_stalk (hJt ▸ Ideal.mem_span_singleton_self t)
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi'
          exact hwK j (Finset.mem_filter.mp hj).2
    refine ⟨m + 1, z, ⟨⟨hspan_z, hdim_z⟩, fun _ => 0,
      fun a b _ => Subtype.ext (Subsingleton.elim a.1 b.1), fun _ => hJt⟩, sK, hK_span⟩
  have hTot_isSnc : (F.totalTransform K).IsSnc :=
    totalTransform_isSnc fY F K hF_isSnc hF_hasSncWith_K
  -- Step 3: Deduce `E.IsSncBoundaryWith T` and disjoint regular parameters along `D` from `hTot_isSnc`.
  refine ⟨?hSnc, eT, heT_comm, heT_exc, ?hParams⟩
  · intro w hwT
    obtain ⟨n, z, hz_reg, c, hc_inj, hc_eq⟩ := hTot_isSnc.2 w
    let iT : Fin n := c ⟨toLex (Sum.inl PUnit.unit), hwT⟩
    have hT_stalk : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal T) w = Ideal.span {z iT} := hc_eq ⟨toLex (Sum.inl PUnit.unit),
        hwT⟩
    refine ⟨n, z, hz_reg, ?_, {iT}, ?_⟩
    · intro P hP
      by_cases hwE : w ∈ E.support
      · let iE : Fin n := c ⟨toLex (Sum.inr PUnit.unit), hwE⟩
        have hE_stalk : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal E) w = Ideal.span {z iE} :=
          hc_eq ⟨toLex (Sum.inr PUnit.unit), hwE⟩
        let _ : IsRegularLocalRing (W.presheaf.stalk w) :=
          isRegularLocalRing_stalk_blowUp' fY F.component K (hasSncWith_data F K hF_hasSncWith_K) w
        have hprime : (Ideal.span {z iE}).IsPrime := by
          have hm := mem_maximalIdeal_and_notMem_sq_of_span_eq hz_reg iE
          exact TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hm.1 hm.2
        rw [hE_stalk] at hP
        have hPeq : P = Ideal.span {z iE} := by
          have hmem := Ideal.minimalPrimes_eq_subsingleton_self (I := Ideal.span {z iE})
          rw [hmem] at hP
          exact Set.mem_singleton_iff.mp hP
        exact ⟨iE, hPeq⟩
      · have htop : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal E) w = ⊤ :=
          AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal_eq_top_of_notMem_support E hwE
        rw [htop] at hP
        exact absurd (top_le_iff.mp hP.1.2) hP.1.1.ne_top
    · simp only [Finset.coe_singleton, Set.image_singleton]
      exact hT_stalk
  · intro x hx
    have hwT : (eT.hom ≫ T.subschemeι) x ∈ T.support := subschemeι_mem_support T (eT.hom x)
    have hwE : (eT.hom ≫ T.subschemeι) x ∈ E.support := by
      have hx1 : x ∈ ((E.comap T.subschemeι).comap eT.hom).support := by
        rw [heT_exc]
        exact hx
      have hx2 : eT.hom x ∈ (E.comap T.subschemeι).support := by
        rw [Scheme.IdealSheafData.support_comap (E.comap T.subschemeι) eT.hom] at hx1
        exact hx1
      exact (mem_support_comap_iff T (eT.hom x) E).mp hx2
    obtain ⟨n, z, hz_reg, c, hc_inj, hc_eq⟩ := hTot_isSnc.2 ((eT.hom ≫ T.subschemeι) x)
    let iT : Fin n := c ⟨toLex (Sum.inl PUnit.unit), hwT⟩
    let iE : Fin n := c ⟨toLex (Sum.inr PUnit.unit), hwE⟩
    have hE_stalk : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal E) ((eT.hom ≫ T.subschemeι) x) = Ideal.span {z iE} :=
      hc_eq ⟨toLex (Sum.inr PUnit.unit), hwE⟩
    have hT_stalk : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal T) ((eT.hom ≫ T.subschemeι) x) = Ideal.span {z iT} :=
      hc_eq ⟨toLex (Sum.inl PUnit.unit), hwT⟩
    have hne : iE ≠ iT := by
      intro h
      have hsub := hc_inj h
      have hval := congrArg Subtype.val hsub
      exact Sum.inr_ne_inl (ofLex.congr_arg hval)
    have hImgSingleton : ∀ {α β : Type} (f : α → β) (a : α),
        f '' ↑({a} : Finset α) = {f a} := by
      intro α β f a
      rw [Finset.coe_singleton, Set.image_singleton]
    refine ⟨n, z, hz_reg, {iE}, {iT}, ?_, ?_, Finset.disjoint_singleton.mpr hne⟩
    · exact hE_stalk.trans (congrArg Ideal.span (hImgSingleton z iE).symm)
    · exact hT_stalk.trans (congrArg Ideal.span (hImgSingleton z iT).symm)

end
