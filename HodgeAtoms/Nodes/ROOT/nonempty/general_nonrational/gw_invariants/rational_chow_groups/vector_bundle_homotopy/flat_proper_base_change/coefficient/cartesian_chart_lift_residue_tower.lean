module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import TauCeti.AlgebraicGeometry.ResidueField
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.LocalStructure.OpenCopies
public import StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldMapFromSpec
public import StacksFrontier.AlgebraicGeometry.Flatness.PureModules.PurityLimitStageBaseChange
public import StacksFrontier.RingTheory.Seminormalization.SeminormalizationInitial.GluedFactorization

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Residue-field algebraicity at a point of the fibre product
`C ×_UT Spec κ(fT c)` over `κ(fT c)`, from étaleness of the comparison to
`TS` at that point and algebraicity of the residue fields of `TS` over the
residue field of `Spec κ(fT c)`. Step of `cartesian_chart_lift_residue`. -/
theorem cartesianChartLift_residue_tower_fibre {C UT TS : Scheme.{u}} (fT : C ⟶ UT) (c : C)
    (gTS : TS ⟶ Spec (UT.residueField (fT c)))
    (θ : Limits.pullback fT (UT.fromSpecResidueField (fT c)) ⟶ TS)
    (hθb : θ ≫ gTS = Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)))
    (c0 : ↥(Limits.pullback fT (UT.fromSpecResidueField (fT c))))
    (hEt : Stacks.AlgebraicGeometry.EtaleAt θ c0)
    (halg : ∀ τ : TS,
      letI := (gTS.residueFieldMap τ).hom.toAlgebra;
      Algebra.IsAlgebraic ((Spec (UT.residueField (fT c))).residueField (gTS τ))
        (TS.residueField τ)) :
    (letI := (((Limits.pullback.snd fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0).hom.comp
      (((UT.residueFieldCongr (UT.fromSpecResidueField_apply (fT c)
        (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0))).inv ≫
        (UT.fromSpecResidueField (fT c)).residueFieldMap
          (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0)).hom)).toAlgebra;
      Algebra.IsAlgebraic (UT.residueField (fT c))
        ((Limits.pullback fT (UT.fromSpecResidueField (fT c))).residueField c0)) := by
  classical
  have hθb_pt : gTS (θ c0) =
      Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0 := by
    have h := congrArg (fun φ : Limits.pullback fT (UT.fromSpecResidueField (fT c)) ⟶
      Spec (UT.residueField (fT c)) => φ c0) hθb
    simpa [Scheme.Hom.comp_apply] using h
  have hg_snd : UT.fromSpecResidueField (fT c)
      (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0) = fT c :=
    UT.fromSpecResidueField_apply (fT c) _
  haveI hιiso : IsIso ((UT.fromSpecResidueField (fT c)).residueFieldMap
      (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0)) :=
    Stacks.AlgebraicGeometry.isIso_residueFieldMap_fromSpecResidueField UT (fT c) _
  let eF' : ↥(UT.residueField (fT c)) ≃+*
      ↥((Spec (UT.residueField (fT c))).residueField
        (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0)) :=
    ((UT.residueFieldCongr hg_snd).symm.trans
      (asIso ((UT.fromSpecResidueField (fT c)).residueFieldMap _))).commRingCatIsoToRingEquiv
  let eF : ↥(UT.residueField (fT c)) ≃+*
      ↥((Spec (UT.residueField (fT c))).residueField (gTS (θ c0))) :=
    eF'.trans ((Spec (UT.residueField (fT c))).residueFieldCongr hθb_pt.symm).commRingCatIsoToRingEquiv
  -- The residue field at `θ c0` is algebraic over `κ(fT c)`.
  letI : Algebra (UT.residueField (fT c)) (TS.residueField (θ c0)) :=
    ((gTS.residueFieldMap (θ c0)).hom.comp eF.toRingHom).toAlgebra
  letI : Algebra ((Spec (UT.residueField (fT c))).residueField (gTS (θ c0)))
      (TS.residueField (θ c0)) :=
    (gTS.residueFieldMap (θ c0)).hom.toAlgebra
  have h1 : Algebra.IsAlgebraic (UT.residueField (fT c)) (TS.residueField (θ c0)) := by
    haveI := halg (θ c0)
    have hcomp :
        RingHom.comp (algebraMap (UT.residueField (fT c)) (TS.residueField (θ c0)))
          eF.symm.toRingHom =
        RingHom.comp (RingEquiv.refl (TS.residueField (θ c0))).toRingHom
          (algebraMap ((Spec (UT.residueField (fT c))).residueField (gTS (θ c0)))
            (TS.residueField (θ c0))) := by
      ext a
      change (gTS.residueFieldMap (θ c0)).hom (eF (eF.symm a)) =
        (gTS.residueFieldMap (θ c0)).hom a
      simp
    exact Algebra.IsAlgebraic.ringHom_of_comp_eq eF.symm (RingEquiv.refl _)
      eF.symm.injective (RingEquiv.refl _).surjective hcomp
  haveI := h1
  -- Finiteness of the residue field of the fibre product over that of `TS`.
  obtain ⟨Ω, hpΩ, hEtΩ⟩ := Stacks.AlgebraicGeometry.exists_open_etale_of_etaleAt θ hEt
  haveI : Etale (Ω.ι ≫ θ) := hEtΩ
  haveI hιΩiso : IsIso (Ω.ι.residueFieldMap ⟨c0, hpΩ⟩) :=
    Stacks.AlgebraicGeometry.residueFieldMap_isIso_opens_inclusion Ω ⟨c0, hpΩ⟩
  letI : Algebra (TS.residueField (θ c0)) (Ω.toScheme.residueField ⟨c0, hpΩ⟩) :=
    (((Ω.ι ≫ θ).residueFieldMap ⟨c0, hpΩ⟩).hom).toAlgebra
  letI : Algebra (TS.residueField (θ c0))
      ((Limits.pullback fT (UT.fromSpecResidueField (fT c))).residueField c0) :=
    (θ.residueFieldMap c0).hom.toAlgebra
  haveI hfinΩ : Module.Finite (TS.residueField (θ c0)) (Ω.toScheme.residueField ⟨c0, hpΩ⟩) :=
    Scheme.Hom.finite_residueField (Ω.ι ≫ θ) ⟨c0, hpΩ⟩
  have hcancel : ∀ b : ↥((Limits.pullback fT (UT.fromSpecResidueField (fT c))).residueField c0),
      ((asIso (Ω.ι.residueFieldMap ⟨c0, hpΩ⟩)).symm.hom).hom
        ((Ω.ι.residueFieldMap ⟨c0, hpΩ⟩).hom b) = b := by
    intro b
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Iso.hom_inv_id (asIso (Ω.ι.residueFieldMap ⟨c0, hpΩ⟩)))) b
    simp only [CommRingCat.comp_apply] at h
    exact h
  let φ : Ω.toScheme.residueField ⟨c0, hpΩ⟩ →ₐ[TS.residueField (θ c0)]
      ((Limits.pullback fT (UT.fromSpecResidueField (fT c))).residueField c0) :=
    { toRingHom :=
        ((asIso (Ω.ι.residueFieldMap ⟨c0, hpΩ⟩)).symm.commRingCatIsoToRingEquiv).toRingHom
      commutes' := by
        intro a
        have h2 := congr($(Scheme.residueFieldMap_comp Ω.ι θ ⟨c0, hpΩ⟩) a)
        simp only [CommRingCat.comp_apply, Scheme.Opens.ι_apply] at h2
        show ((asIso (Ω.ι.residueFieldMap ⟨c0, hpΩ⟩)).symm.commRingCatIsoToRingEquiv).toRingHom
            (((Ω.ι ≫ θ).residueFieldMap ⟨c0, hpΩ⟩).hom a) =
          (θ.residueFieldMap c0).hom a
        rw [h2]
        show ((asIso (Ω.ι.residueFieldMap ⟨c0, hpΩ⟩)).symm.commRingCatIsoToRingEquiv).toRingHom
            ((Ω.ι.residueFieldMap ⟨c0, hpΩ⟩).hom ((θ.residueFieldMap c0).hom a)) =
          (θ.residueFieldMap c0).hom a
        exact hcancel _ }
  have hfin : Module.Finite (TS.residueField (θ c0))
      ((Limits.pullback fT (UT.fromSpecResidueField (fT c))).residueField c0) :=
    Module.Finite.of_surjective φ.toLinearMap
      (fun y => ⟨((asIso (Ω.ι.residueFieldMap ⟨c0, hpΩ⟩)).symm.commRingCatIsoToRingEquiv).symm y,
        by
          show ((asIso (Ω.ι.residueFieldMap ⟨c0, hpΩ⟩)).symm.commRingCatIsoToRingEquiv).toRingHom
              (((asIso (Ω.ι.residueFieldMap ⟨c0, hpΩ⟩)).symm.commRingCatIsoToRingEquiv).symm y) = y
          exact RingEquiv.apply_symm_apply _ y⟩)
  haveI := hfin
  have h2 : Algebra.IsAlgebraic (TS.residueField (θ c0))
      ((Limits.pullback fT (UT.fromSpecResidueField (fT c))).residueField c0) :=
    ⟨fun y => IsAlgebraic.of_finite _ y⟩
  haveI := h2
  -- The tower `κ(fT c) -> κ(θ c0) -> κ(c0)`.
  letI : Algebra (UT.residueField (fT c))
      ((Limits.pullback fT (UT.fromSpecResidueField (fT c))).residueField c0) :=
    (((Limits.pullback.snd fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0).hom.comp
      eF'.toRingHom).toAlgebra
  have heF : ∀ a : ↥(UT.residueField (fT c)),
      eF' a = ((Spec (UT.residueField (fT c))).residueFieldCongr hθb_pt).hom.hom (eF a) := by
    intro a
    have hcong : ∀ {x y : ↥(Spec (UT.residueField (fT c)))} (h : x = y)
        (b : ↥((Spec (UT.residueField (fT c))).residueField y)),
        ((Spec (UT.residueField (fT c))).residueFieldCongr h).hom.hom
          (((Spec (UT.residueField (fT c))).residueFieldCongr h.symm).hom.hom b) = b := by
      intro x y h b
      cases h
      simp [Scheme.residueFieldCongr]
    show eF' a = ((Spec (UT.residueField (fT c))).residueFieldCongr hθb_pt).hom.hom
      (eF'.trans ((Spec (UT.residueField (fT c))).residueFieldCongr
        hθb_pt.symm).commRingCatIsoToRingEquiv a)
    exact (hcong hθb_pt (eF' a)).symm
  have htower : IsScalarTower (UT.residueField (fT c)) (TS.residueField (θ c0))
      ((Limits.pullback fT (UT.fromSpecResidueField (fT c))).residueField c0) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    have h3 := congr($(Scheme.residueFieldMap_comp θ gTS c0) (eF a))
    have h4 := congr($(Scheme.Hom.residueFieldMap_congr hθb c0) (eF a))
    simp only [CommRingCat.comp_apply] at h3 h4
    simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
    exact (congrArg ((Limits.pullback.snd fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0).hom
      (heF a)).trans (h3.symm.trans h4).symm
  haveI := htower
  exact Algebra.IsAlgebraic.trans ↥(UT.residueField (fT c)) ↥(TS.residueField (θ c0))
    ↥((Limits.pullback fT (UT.fromSpecResidueField (fT c))).residueField c0)

/-- Transport of residue-field algebraicity from the fibre product
`C ×_UT Spec κ(fT c)` to `C` along the first projection. Step of
`cartesian_chart_lift_residue`. -/
theorem cartesianChartLift_residue_tower_transport {C UT : Scheme.{u}} (fT : C ⟶ UT) (c : C)
    (c0 : ↥(Limits.pullback fT (UT.fromSpecResidueField (fT c))))
    (hc0 : Limits.pullback.fst fT (UT.fromSpecResidueField (fT c)) c0 = c)
    (halg : letI := (((Limits.pullback.snd fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0).hom.comp
      (((UT.residueFieldCongr (UT.fromSpecResidueField_apply (fT c)
        (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0))).inv ≫
        (UT.fromSpecResidueField (fT c)).residueFieldMap
          (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0)).hom)).toAlgebra;
      Algebra.IsAlgebraic (UT.residueField (fT c))
        ((Limits.pullback fT (UT.fromSpecResidueField (fT c))).residueField c0)) :
    (letI := (fT.residueFieldMap c).hom.toAlgebra;
      Algebra.IsAlgebraic (UT.residueField (fT c)) (C.residueField c)) := by
  classical
  have hg_snd : UT.fromSpecResidueField (fT c)
      (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0) = fT c :=
    UT.fromSpecResidueField_apply (fT c) _
  haveI hιiso : IsIso ((UT.fromSpecResidueField (fT c)).residueFieldMap
      (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0)) :=
    Stacks.AlgebraicGeometry.isIso_residueFieldMap_fromSpecResidueField UT (fT c) _
  haveI hfstiso : IsIso ((Limits.pullback.fst fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0) :=
    Stacks.AlgebraicGeometry.isIso_pullback_fst_residueFieldMap_of_isIso fT _ c0 hιiso
  let eC : ↥((Limits.pullback fT (UT.fromSpecResidueField (fT c))).residueField c0) ≃+*
      ↥(C.residueField c) :=
    ((asIso ((Limits.pullback.fst fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0)).symm.trans
      (C.residueFieldCongr hc0)).commRingCatIsoToRingEquiv
  have hcomp_snd :
      (UT.residueFieldCongr hg_snd).inv ≫
        ((Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) ≫
          UT.fromSpecResidueField (fT c)).residueFieldMap c0)
      = (UT.residueFieldCongr hg_snd).inv ≫
          (UT.fromSpecResidueField (fT c)).residueFieldMap
            (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0) ≫
          (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0 := by
    simp only [Scheme.residueFieldMap_comp, Category.assoc]
  have hcomp_fst :
      (UT.residueFieldCongr (congrArg fT hc0)).inv ≫
        ((Limits.pullback.fst fT (UT.fromSpecResidueField (fT c)) ≫ fT).residueFieldMap c0)
      = fT.residueFieldMap c ≫ (C.residueFieldCongr hc0).inv ≫
          (Limits.pullback.fst fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0 := by
    have h := AlgebraicGeometry.Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp
      (Limits.pullback.fst fT (UT.fromSpecResidueField (fT c))) fT
      (hf := hc0) (hg := rfl) (hfg := congrArg fT hc0)
    simpa [Category.assoc] using h
  have heq :
      (UT.residueFieldCongr hg_snd).inv ≫
        ((Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) ≫
          UT.fromSpecResidueField (fT c)).residueFieldMap c0)
      = (UT.residueFieldCongr (congrArg fT hc0)).inv ≫
          ((Limits.pullback.fst fT (UT.fromSpecResidueField (fT c)) ≫ fT).residueFieldMap c0) :=
    AlgebraicGeometry.Scheme.Hom.residueFieldCongr_inv_residueFieldMap_congr
      Limits.pullback.condition.symm hg_snd (congrArg fT hc0)
  have hroute :
      (UT.residueFieldCongr hg_snd).inv ≫
          (UT.fromSpecResidueField (fT c)).residueFieldMap
            (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0) ≫
          (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0
      = fT.residueFieldMap c ≫ (C.residueFieldCongr hc0).inv ≫
          (Limits.pullback.fst fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0 := by
    rw [← hcomp_snd, heq, hcomp_fst]
  have hroute_left :
      ((UT.residueFieldCongr hg_snd).inv ≫
          (UT.fromSpecResidueField (fT c)).residueFieldMap
            (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0)) ≫
          (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0
      = (fT.residueFieldMap c ≫ (C.residueFieldCongr hc0).inv) ≫
          (Limits.pullback.fst fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0 :=
    (Category.assoc _ _ _).trans (hroute.trans (Category.assoc _ _ _).symm)
  have key :
      ((UT.residueFieldCongr hg_snd).inv ≫
            (UT.fromSpecResidueField (fT c)).residueFieldMap
              (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0)) ≫
          (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0 ≫
        ((asIso ((Limits.pullback.fst fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0)).inv ≫
          (C.residueFieldCongr hc0).hom)
      = fT.residueFieldMap c := by
    rw [← Category.assoc, hroute_left]
    simp [Category.assoc]
  have heC : ∀ b : ↥((Limits.pullback fT (UT.fromSpecResidueField (fT c))).residueField c0),
      eC b = ((asIso ((Limits.pullback.fst fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0)).inv ≫
        (C.residueFieldCongr hc0).hom).hom b :=
    fun b => rfl
  haveI := halg
  letI : Algebra (UT.residueField (fT c))
      ((Limits.pullback fT (UT.fromSpecResidueField (fT c))).residueField c0) :=
    (((Limits.pullback.snd fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0).hom.comp
      (((UT.residueFieldCongr hg_snd).inv ≫
        (UT.fromSpecResidueField (fT c)).residueFieldMap
          (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0)).hom)).toAlgebra
  letI : Algebra (UT.residueField (fT c)) (C.residueField c) :=
    (fT.residueFieldMap c).hom.toAlgebra
  have hcomp :
      RingHom.comp (algebraMap (UT.residueField (fT c)) (C.residueField c))
        (RingEquiv.refl _).toRingHom =
      RingHom.comp eC.toRingHom
        (algebraMap (UT.residueField (fT c))
          ((Limits.pullback fT (UT.fromSpecResidueField (fT c))).residueField c0)) := by
    ext a
    have happ := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom key) a
    simp only [CommRingCat.comp_apply] at happ
    change (fT.residueFieldMap c).hom a =
      eC ((((Limits.pullback.snd fT (UT.fromSpecResidueField (fT c))).residueFieldMap c0).hom.comp
        (((UT.residueFieldCongr hg_snd).inv ≫
          (UT.fromSpecResidueField (fT c)).residueFieldMap
            (Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)) c0)).hom) a))
    rw [heC]
    exact happ.symm
  exact Algebra.IsAlgebraic.ringHom_of_comp_eq (RingEquiv.refl _) eC
    (RingEquiv.refl _).injective eC.surjective hcomp

/-- Residue-field algebraicity over the fibre product `C ×_UT Spec κ(fT c)`:
if `θ` is étale at `c0` and every residue field of `TS` is algebraic over the
residue field of `Spec κ(fT c)` at its image, then `κ_C(c)` is algebraic over
`κ_UT(fT c)`. Step of `cartesian_chart_lift_residue`. -/
@[blueprint "cartesian_chart_lift_residue_tower"]
theorem cartesianChartLift_residue_tower {C UT TS : Scheme.{u}} (fT : C ⟶ UT) (c : C)
    (gTS : TS ⟶ Spec (UT.residueField (fT c)))
    (θ : Limits.pullback fT (UT.fromSpecResidueField (fT c)) ⟶ TS)
    (hθb : θ ≫ gTS = Limits.pullback.snd fT (UT.fromSpecResidueField (fT c)))
    (c0 : ↥(Limits.pullback fT (UT.fromSpecResidueField (fT c))))
    (hc0 : Limits.pullback.fst fT (UT.fromSpecResidueField (fT c)) c0 = c)
    (hEt : Stacks.AlgebraicGeometry.EtaleAt θ c0)
    (halg : ∀ τ : TS,
      letI := (gTS.residueFieldMap τ).hom.toAlgebra;
      Algebra.IsAlgebraic ((Spec (UT.residueField (fT c))).residueField (gTS τ))
        (TS.residueField τ)) :
    (letI := (fT.residueFieldMap c).hom.toAlgebra;
      Algebra.IsAlgebraic (UT.residueField (fT c)) (C.residueField c)) :=
  cartesianChartLift_residue_tower_transport fT c c0 hc0
    (cartesianChartLift_residue_tower_fibre fT c gTS θ hθb c0 hEt halg)

end HodgeAtoms
