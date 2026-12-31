module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_locally_ringed_space
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.oka_affine_stalk_conv
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import Oka.ComplexSpace
import TauCeti.Geometry.Manifold.ContMDiff.Analytic
import Hironaka.Manifold.StructureSheaf.Defs
import Mathlib.Topology.Category.TopCat.OpenNhds

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

/-- Pullback of ambient affine stalks along the local complex chart is surjective onto the
holomorphic stalk at a smooth complex point. -/
@[blueprint "holomorphic_stalk_surjective_from_etale_chart"]
theorem holomorphicStalkSurjectiveFromEtaleChart
    (Y : Over (Spec (CommRingCat.of ℂ))) (m : ℕ) [SmoothOfRelativeDimension m Y.hom]
    (z : complexPointLocallyRingedSpace Y m) :
    let χ := ComplexPoint.localChart Y m (z : ComplexPoint Y)
    let χu : ComplexPoint Y → ULift.{0} (Fin m) → ℂ := fun w i => χ w i.down
    ∃ (φ : (complexSpace (ULift.{0} (Fin m))).presheaf.stalk (χu z) →+*
        (complexPointLocallyRingedSpace Y m).presheaf.stalk z),
      (∀ (U : Opens (ULift.{0} (Fin m) → ℂ)) (hU : χu z ∈ U) (f : OkaRing U),
        ∃ (W : Opens (TopCat.of (ComplexPoint Y))) (hzW : (z : ComplexPoint Y) ∈ W)
          (g : (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj (op W)),
          (∀ w ∈ W, w ∈ χ.source) ∧
          (∃ (hWU : ∀ w ∈ W, χu w ∈ U),
            ∀ w : W, g w = OkaRing.evalHom (hWU w.1 w.2) f) ∧
          φ ((complexSpace (ULift.{0} (Fin m))).presheaf.germ U (χu z) hU f) =
            (complexPointLocallyRingedSpace Y m).presheaf.germ W z hzW g) ∧
      Function.Surjective φ := by
  classical
  intro χ χu
  set z0 : ComplexPoint Y := (z : ComplexPoint Y) with hz0def
  have hzχ : z0 ∈ χ.source := ComplexPoint.mem_localChart_source Y m z0
  have hχmax : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint Y) := by
    have hchart : chartAt (Fin m → ℂ) z0 = χ := rfl
    rw [← hchart]
    exact IsManifold.chart_mem_maximalAtlas z0
  have hχcont : ContMDiffOn 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ω χ χ.source :=
    contMDiffOn_of_mem_maximalAtlas hχmax
  let Φlin : (Fin m → ℂ) →L[ℂ] (ULift (Fin m) → ℂ) :=
    ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i.down
  let Ψlin : (ULift (Fin m) → ℂ) →L[ℂ] (Fin m → ℂ) :=
    ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ULift (Fin m) => ℂ) (ULift.up i)
  have hΦapply : ∀ (v : Fin m → ℂ) (i : ULift (Fin m)), Φlin v i = v i.down := fun v i => rfl
  have hΨapply : ∀ (u : ULift (Fin m) → ℂ) (i : Fin m), Ψlin u i = u (ULift.up i) :=
    fun u i => rfl
  have hΨΦ : ∀ v : Fin m → ℂ, Ψlin (Φlin v) = v := by
    intro v
    funext i
    show Φlin v (ULift.up i) = v i
    rw [hΦapply]
  have hΦΨ : ∀ u : ULift (Fin m) → ℂ, Φlin (Ψlin u) = u := by
    intro u
    funext i
    show Ψlin u i.down = u i
    rw [hΨapply]
  have hχu_eq : ∀ w : ComplexPoint Y, χu w = Φlin (χ w) := fun w => funext fun i => rfl
  have hχu_pre : ∀ U : Opens (ULift (Fin m) → ℂ),
      χu ⁻¹' (U : Set (ULift (Fin m) → ℂ)) =
        χ ⁻¹' (⇑Φlin ⁻¹' (U : Set (ULift (Fin m) → ℂ))) := by
    intro U
    ext w
    show χu w ∈ (U : Set (ULift (Fin m) → ℂ)) ↔ Φlin (χ w) ∈ (U : Set (ULift (Fin m) → ℂ))
    rw [hχu_eq w]
  let Wof : Opens (ULift (Fin m) → ℂ) → Opens (TopCat.of (ComplexPoint Y)) := fun U =>
    ⟨χ.source ∩ χu ⁻¹' (U : Set _), by
      rw [hχu_pre U]
      exact χ.isOpen_inter_preimage (Φlin.continuous.isOpen_preimage _ U.2)⟩
  have hzWof : ∀ (U : Opens (ULift (Fin m) → ℂ)), χu z0 ∈ U → z0 ∈ Wof U := by
    intro U hU
    exact ⟨hzχ, hU⟩
  have hps : ∀ (U : Opens (ULift (Fin m) → ℂ)) (hU : χu z0 ∈ U) (f : OkaRing U),
      ∃ g : (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj (op (Wof U)),
        ∀ w : Wof U, g w = OkaRing.evalHom w.2.2 f := by
    intro U hU f
    have hF : AnalyticOn ℂ (Function.extend Subtype.val f.toFun 0) U := f.2
    refine ⟨⟨fun w => Function.extend Subtype.val f.toFun 0 (χu w.1), fun w => ?_⟩, fun w => ?_⟩
    · have h1 : ContMDiffAt 𝓘(ℂ, ULift (Fin m) → ℂ) 𝓘(ℂ) ω
          (Function.extend Subtype.val f.toFun 0) (χu w.1) :=
        (AnalyticOn.analyticAt (U.2.mem_nhds w.2.2) hF).contDiffAt.contMDiffAt
      have h2 : ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ULift (Fin m) → ℂ) ω χu w.1 := by
        have hcomp := (Φlin.contMDiffAt).comp w.1
          (hχcont.contMDiffAt (χ.open_source.mem_nhds w.2.1))
        exact hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext hχu_eq))
      exact (h1.comp w.1 h2).comp w contMDiff_subtypeVal.contMDiffAt
    · show Function.extend Subtype.val f.toFun 0 (χu w.1) = OkaRing.evalHom w.2.2 f
      exact Subtype.val_injective.extend_apply _ _ (⟨χu w.1, w.2.2⟩ : ↥U)
  let pullbackSection : ∀ (U : Opens (ULift (Fin m) → ℂ)) (hU : χu z0 ∈ U) (f : OkaRing U),
      (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj (op (Wof U)) :=
    fun U hU f => Classical.choose (hps U hU f)
  have pullbackSection_apply : ∀ (U : Opens (ULift (Fin m) → ℂ)) (hU : χu z0 ∈ U)
      (f : OkaRing U) (w : Wof U),
      pullbackSection U hU f w = OkaRing.evalHom w.2.2 f :=
    fun U hU f w => Classical.choose_spec (hps U hU f) w
  let pullbackHom : ∀ (U : Opens (ULift (Fin m) → ℂ)) (hU : χu z0 ∈ U),
      OkaRing U →+* (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj
        (op (Wof U)) :=
    fun U hU =>
      { toFun := pullbackSection U hU
        map_one' := by
          apply Subtype.ext
          funext w
          show pullbackSection U hU 1 w = 1
          rw [pullbackSection_apply U hU 1 w]
          exact map_one _
        map_mul' := by
          intro f g
          apply Subtype.ext
          funext w
          show pullbackSection U hU (f * g) w =
            pullbackSection U hU f w * pullbackSection U hU g w
          rw [pullbackSection_apply U hU (f * g) w, pullbackSection_apply U hU f w,
            pullbackSection_apply U hU g w]
          exact map_mul _ _ _
        map_zero' := by
          apply Subtype.ext
          funext w
          show pullbackSection U hU 0 w = 0
          rw [pullbackSection_apply U hU 0 w]
          exact map_zero _
        map_add' := by
          intro f g
          apply Subtype.ext
          funext w
          show pullbackSection U hU (f + g) w =
            pullbackSection U hU f w + pullbackSection U hU g w
          rw [pullbackSection_apply U hU (f + g) w, pullbackSection_apply U hU f w,
            pullbackSection_apply U hU g w]
          exact map_add _ _ _ }
  let pullbackMap : ∀ (U : Opens (ULift (Fin m) → ℂ)) (hU : χu z0 ∈ U),
      OkaRing U →+* (complexPointLocallyRingedSpace Y m).presheaf.stalk z0 :=
    fun U hU => ((complexPointLocallyRingedSpace Y m).presheaf.germ (Wof U) z0
      (hzWof U hU)).hom.comp (pullbackHom U hU)
  have hWof_mono : ∀ {U V : Opens (ULift (Fin m) → ℂ)}, V ≤ U → Wof V ≤ Wof U := by
    intro U V hle w hw
    exact ⟨hw.1, hle hw.2⟩
  have hnat : ∀ (U : Opens (ULift (Fin m) → ℂ)) (hU : χu z0 ∈ U)
      (V : Opens (ULift (Fin m) → ℂ)) (hV : χu z0 ∈ V) (hle : V ≤ U) (f : OkaRing U),
      pullbackMap V hV ((complexSpace (ULift (Fin m))).presheaf.map (homOfLE hle).op f) =
        pullbackMap U hU f := by
    intro U hU V hV hle f
    show (complexPointLocallyRingedSpace Y m).presheaf.germ (Wof V) z0 (hzWof V hV)
        (pullbackSection V hV ((complexSpace (ULift (Fin m))).presheaf.map (homOfLE hle).op f)) =
      (complexPointLocallyRingedSpace Y m).presheaf.germ (Wof U) z0 (hzWof U hU)
        (pullbackSection U hU f)
    refine TopCat.Presheaf.germ_ext _ (Wof V) (hzWof V hV) (homOfLE le_rfl)
      (homOfLE (hWof_mono hle)) ?_
    apply Subtype.ext
    funext ⟨w, hw⟩
    show pullbackSection V hV ((complexSpace (ULift (Fin m))).presheaf.map (homOfLE hle).op f)
        ⟨w, hw⟩ = pullbackSection U hU f ⟨w, hWof_mono hle hw⟩
    rw [pullbackSection_apply V hV
        ((complexSpace (ULift (Fin m))).presheaf.map (homOfLE hle).op f) ⟨w, hw⟩,
      pullbackSection_apply U hU f ⟨w, hWof_mono hle hw⟩]
    rfl
  let coc : CategoryTheory.Limits.Cocone
      ((OpenNhds.inclusion (X := TopCat.of (ULift (Fin m) → ℂ)) (χu z0)).op ⋙
        (complexSpace (ULift (Fin m))).presheaf) := {
    pt := (complexPointLocallyRingedSpace Y m).presheaf.stalk z0
    ι :=
      { app := fun U => CommRingCat.ofHom (pullbackMap (unop U).1 (unop U).2)
        naturality := by
          intro U V i
          ext f
          exact hnat (unop U).1 (unop U).2 (unop V).1 (unop V).2
            (leOfHom ((OpenNhds.inclusion (X := TopCat.of (ULift (Fin m) → ℂ))
              (χu z0)).map i.unop)) f } }
  let phi : (complexSpace (ULift (Fin m))).presheaf.stalk (χu z0) →+*
      (complexPointLocallyRingedSpace Y m).presheaf.stalk z0 :=
    (CategoryTheory.Limits.colimit.desc _ coc).hom
  have hgerm : ∀ (U : Opens (ULift (Fin m) → ℂ)) (hU : χu z0 ∈ U) (f : OkaRing U),
      phi ((complexSpace (ULift (Fin m))).presheaf.germ U (χu z0) hU f) =
        pullbackMap U hU f := by
    intro U hU f
    exact ConcreteCategory.congr_hom (CategoryTheory.Limits.colimit.ι_desc coc
      (op (⟨U, hU⟩ : @OpenNhds (TopCat.of (ULift (Fin m) → ℂ)) (χu z0)))) f
  have hformula : ∀ (U : Opens (ULift (Fin m) → ℂ)) (hU : χu z0 ∈ U) (f : OkaRing U),
      ∃ (W : Opens (TopCat.of (ComplexPoint Y))) (hzW : z0 ∈ W)
        (g : (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj (op W)),
        (∀ w ∈ W, w ∈ χ.source) ∧
        (∃ (hWU : ∀ w ∈ W, χu w ∈ U), ∀ w : W, g w = OkaRing.evalHom (hWU w.1 w.2) f) ∧
        phi ((complexSpace (ULift (Fin m))).presheaf.germ U (χu z0) hU f) =
          (complexPointLocallyRingedSpace Y m).presheaf.germ W z0 hzW g := by
    intro U hU f
    refine ⟨Wof U, hzWof U hU, pullbackSection U hU f,
      fun w hw => (show w ∈ χ.source ∧ χu w ∈ (U : Set (ULift (Fin m) → ℂ)) from hw).1,
      ⟨fun w hw => (show w ∈ χ.source ∧ χu w ∈ (U : Set (ULift (Fin m) → ℂ)) from hw).2,
        fun w => pullbackSection_apply U hU f w⟩, ?_⟩
    rw [hgerm U hU f]
    rfl
  have hsurj : Function.Surjective phi := by
    intro s
    obtain ⟨W1, hW1src, hzW1, h1, hs⟩ :=
      (complexPointLocallyRingedSpace Y m).presheaf.exists_le_germ_eq
        (V := ⟨χ.source, χ.open_source⟩) s hzχ
    let h1' : (Manifold.structureSheaf ℂ (Fin m → ℂ) (ComplexPoint Y)).presheaf.obj
        (op W1) := h1
    let U' : Opens (ULift (Fin m) → ℂ) := ⟨⇑Φlin '' (⇑χ '' (show Set (ComplexPoint Y) from W1.carrier)), by
      have hopen : IsOpen (⇑χ '' (show Set (ComplexPoint Y) from W1.carrier)) :=
        χ.isOpen_image_of_subset_source W1.2 (fun w hw => hW1src hw)
      have himg : ⇑Φlin '' (⇑χ '' (show Set (ComplexPoint Y) from W1.carrier)) =
          ⇑Ψlin ⁻¹' (⇑χ '' (show Set (ComplexPoint Y) from W1.carrier)) := by
        ext y
        constructor
        · rintro ⟨v, hv, rfl⟩
          show Ψlin (Φlin v) ∈ ⇑χ '' (show Set (ComplexPoint Y) from W1.carrier)
          rw [hΨΦ]
          exact hv
        · intro hy
          exact ⟨Ψlin y, hy, hΦΨ y⟩
      rw [himg]
      exact Ψlin.continuous.isOpen_preimage _ hopen⟩
    have hzU' : χu z0 ∈ U' := ⟨χ z0, ⟨z0, hzW1, rfl⟩, funext fun i => rfl⟩
    have hφinv : ∀ y : U', χ.symm (Ψlin y.1) ∈ W1 := by
      intro y
      obtain ⟨v, hv, hvy⟩ := y.2
      obtain ⟨w, hw, rfl⟩ := hv
      have hws : w ∈ χ.source := hW1src hw
      rw [← hvy, hΨΦ, χ.left_inv hws]
      exact hw
    have hTau : AnalyticOnNhd ℂ
        (fun v => Manifold.extendBy0 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint Y) h1' (χ.symm v))
        (⇑χ '' (show Set (ComplexPoint Y) from W1.carrier)) := by
      have hcd : ContMDiffOn 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) ω
          (Manifold.extendBy0 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint Y) h1')
          (show Set (ComplexPoint Y) from W1.carrier) :=
        Manifold.contMDiffOn_extendBy0 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint Y) h1'
      have h2 := (TauCeti.contMDiffOn_omega_iff_analyticOnNhd_of_mem_maximalAtlas hχmax W1.2
        (fun w hw => hW1src hw)).mp hcd
      rwa [OpenPartialHomeomorph.extend_modelWithCornersSelf] at h2
    have hF : AnalyticOnNhd ℂ
        ((fun v => Manifold.extendBy0 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint Y) h1' (χ.symm v)) ∘
          ⇑Ψlin) (U' : Set (ULift (Fin m) → ℂ)) :=
      hTau.comp (Ψlin.analyticOnNhd _) (fun y hy => by
        obtain ⟨v, hv, hvy⟩ := hy
        rw [← hvy, hΨΦ]
        exact hv)
    have hf' : OkaAnalytic (fun y : U' => h1' ⟨χ.symm (Ψlin y.1), hφinv y⟩) := by
      show AnalyticOn ℂ (Function.extend Subtype.val
        (fun y : U' => h1' ⟨χ.symm (Ψlin y.1), hφinv y⟩) 0) (U' : Set (ULift (Fin m) → ℂ))
      refine hF.analyticOn.congr ?_
      intro y hy
      have hext : Function.extend Subtype.val
          (fun y : U' => h1' ⟨χ.symm (Ψlin y.1), hφinv y⟩) 0 y =
          h1' ⟨χ.symm (Ψlin y), hφinv ⟨y, hy⟩⟩ :=
        Subtype.val_injective.extend_apply _ _ ⟨y, hy⟩
      rw [hext]
      show h1' ⟨χ.symm (Ψlin y), hφinv ⟨y, hy⟩⟩ =
        Manifold.extendBy0 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint Y) h1' (χ.symm (Ψlin y))
      rw [Manifold.extendBy0_of_mem 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint Y) h1'
        (hφinv ⟨y, hy⟩)]
    refine ⟨(complexSpace (ULift (Fin m))).presheaf.germ U' (χu z0) hzU'
      (OkaRing.mk _ hf'), ?_⟩
    rw [hgerm, ← hs]
    show (complexPointLocallyRingedSpace Y m).presheaf.germ (Wof U') z0 (hzWof U' hzU')
        (pullbackSection U' hzU' (OkaRing.mk _ hf')) =
      (complexPointLocallyRingedSpace Y m).presheaf.germ W1 z0 hzW1 h1'
    refine TopCat.Presheaf.germ_ext _ (Wof U' ⊓ W1) ⟨hzWof U' hzU', hzW1⟩
      (homOfLE inf_le_left) (homOfLE inf_le_right) ?_
    apply Subtype.ext
    funext ⟨w, hw⟩
    show pullbackSection U' hzU' (OkaRing.mk _ hf') ⟨w, hw.1⟩ = h1' ⟨w, hw.2⟩
    rw [pullbackSection_apply U' hzU' (OkaRing.mk _ hf') ⟨w, hw.1⟩]
    show h1' ⟨χ.symm (Ψlin (χu w)), hφinv ⟨χu w, hw.1.2⟩⟩ = h1' ⟨w, hw.2⟩
    have hww : χ.symm (Ψlin (χu w)) = w := by
      have e1 : Ψlin (χu w) = χ w := by
        rw [hχu_eq w]
        exact hΨΦ _
      rw [e1]
      exact χ.left_inv hw.1.1
    have hww' : (⟨χ.symm (Ψlin (χu w)), hφinv ⟨χu w, hw.1.2⟩⟩ : ↥W1) =
        ⟨w, hw.2⟩ := Subtype.ext hww
    exact congrArg (fun x => h1' x) hww'
  exact ⟨phi, hformula, hsurj⟩

end HodgeAtoms
