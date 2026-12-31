module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.ambient_projection_locally_finite_type
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.application_base_locally_noetherian
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor
public import Hironaka.Scheme.Smooth.ExceptionalBaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universal_hypersurface

public section

open AlgebraicGeometry CategoryTheory Limits

/-- Let `P(V)` be the projective space of cubic forms in six variables over
`ℂ`, let `P⁵_ℂ` be projective five-space, and let `P` be their fiber product
over `Spec ℂ`, with first projection `p₁`. The tautological evaluation
section of `p₁* O(1) ⊗ p₂* O(3)` cuts out the universal cubic hypersurface
`U`. The morphism `π : U → P(V)` is the composite of its closed immersion
into `P` with `p₁`, and is flat. The existing `universal_hypersurface`
declaration is precisely this canonical `Over.hom`; the existing chart-ideal
comparison identifies its chart construction with the zero scheme of the
evaluation section. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.flat» :
    AlgebraicGeometry.Flat
      «def.parameter_space_of_cubics.universal_hypersurface».hom := by
  classical
  -- Pulling back the map `𝒪 ⟶ L` of a section gives the map of the pulled-back section.
  have hpb : ∀ {X Y : Scheme.{0}} (j : Y ⟶ X) (L : X.Modules) (s : Γ(L, ⊤)),
      (Scheme.Modules.pullback j).map ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop L).symm s) =
        (Scheme.Modules.pullbackObjUnitIso j).hom ≫
          (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback j).obj L)).symm
            (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app L).app ⊤ s) := by
    intro X Y j L s
    let adj := Scheme.Modules.pullbackPushforwardAdjunction j
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let Ly : Y.Modules := (Scheme.Modules.pullback j).obj L
    let φ : O ⟶ L := (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop L).symm s
    let c : (Scheme.Modules.pullback j).obj O ⟶ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) :=
      (Scheme.Modules.pullbackObjUnitIso j).hom
    let ψ : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ Ly :=
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop Ly).symm ((adj.unit.app L).app ⊤ s)
    let u : O ⟶ (Scheme.Modules.pushforward j).obj
        (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) :=
      SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
    have h1 : adj.homEquiv O Ly ((Scheme.Modules.pullback j).map φ) = φ ≫ adj.unit.app L :=
      (adj.homEquiv_unit _ _ _).trans (adj.unit_naturality φ)
    have h2 : adj.homEquiv O Ly (c ≫ ψ) = adj.homEquiv O _ c ≫
        (Scheme.Modules.pushforward j).map ψ :=
      Adjunction.homEquiv_naturality_right adj c ψ
    have h3 : adj.homEquiv O _ c = u :=
      Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom j
    have hL : AlgebraicGeometry.Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pushforward j).obj Ly) (φ ≫ adj.unit.app L) =
        (adj.unit.app L).app ⊤ s := by
      rw [Scheme.Modules.unitHomEquivTop_comp]
      exact congrArg _ ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop L).apply_symm_apply s)
    have hR : AlgebraicGeometry.Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pushforward j).obj Ly)
        (u ≫ (Scheme.Modules.pushforward j).map ψ) = (adj.unit.app L).app ⊤ s := by
      rw [Scheme.Modules.unitHomEquivTop_apply]
      change ψ.val.app (Opposite.op ⊤)
        (u.val.app (Opposite.op ⊤) (1 : X.ringCatSheaf.obj.obj (Opposite.op ⊤))) = _
      have hu : u.val.app (Opposite.op ⊤) (1 : X.ringCatSheaf.obj.obj (Opposite.op ⊤)) =
          (1 : Y.ringCatSheaf.obj.obj (Opposite.op ⊤)) :=
        (SheafOfModules.unitToPushforwardObjUnit_val_app_apply j.toRingCatSheafHom
          (X := Opposite.op ⊤) 1).trans (map_one (j.toRingCatSheafHom.hom.app (Opposite.op ⊤)).hom)
      refine (congrArg (fun z => ψ.val.app (Opposite.op ⊤) z) hu).trans ?_
      exact (Ly.unitHomEquivTop_apply ψ).symm.trans ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop Ly).apply_symm_apply _)
    apply (adj.homEquiv O Ly).injective
    refine h1.trans (Eq.trans ?_ (h2.trans (congrArg (· ≫ _) h3)).symm)
    exact (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pushforward j).obj Ly)).injective (hL.trans hR.symm)
  -- A trivialization on an affine open gives a linear equivalence of sections.
  have hframe : ∀ {X : Scheme.{0}} (L : X.Modules) (W : X.Opens)
      (_ : (Scheme.Modules.restrictFunctor W.ι).obj L ≅
        SheafOfModules.unit W.toScheme.ringCatSheaf)
      (V : W.toScheme.affineOpens),
      Nonempty (Γ(L, W.ι ''ᵁ V.1) ≃ₗ[Γ(X, W.ι ''ᵁ V.1)] Γ(X, W.ι ''ᵁ V.1)) := by
    intro X L W frame V
    let R := Γ(X, W.ι ''ᵁ V.1)
    let M := Γ(L, W.ι ''ᵁ V.1)
    let coeff : M → R := fun x =>
      (W.ι.appIso V.1).inv (frame.hom.app V.1 ((L.restrictAppIso W.ι V.1).inv x))
    let invCoeff : R → M := fun y =>
      (L.restrictAppIso W.ι V.1).hom (frame.inv.app V.1 ((W.ι.appIso V.1).hom y))
    have hframe₁ : frame.inv.app V.1 ≫ frame.hom.app V.1 = 𝟙 _ :=
      congrArg (fun f => f.app V.1) frame.inv_hom_id
    have hframe₂ : frame.hom.app V.1 ≫ frame.inv.app V.1 = 𝟙 _ :=
      congrArg (fun f => f.app V.1) frame.hom_inv_id
    have hleft : ∀ x : M, invCoeff (coeff x) = x := by
      intro x
      dsimp only [coeff, invCoeff]
      erw [Iso.inv_hom_id_apply (W.ι.appIso V.1)]
      change (L.restrictAppIso W.ι V.1).hom
        ((frame.hom.app V.1 ≫ frame.inv.app V.1)
          ((L.restrictAppIso W.ι V.1).inv x)) = x
      rw [hframe₂]
      change (L.restrictAppIso W.ι V.1).hom ((L.restrictAppIso W.ι V.1).inv x) = x
      exact Iso.inv_hom_id_apply _ x
    have hright : ∀ y : R, coeff (invCoeff y) = y := by
      intro y
      dsimp only [coeff, invCoeff]
      erw [Iso.inv_hom_id_apply]
      change (W.ι.appIso V.1).inv
        ((frame.inv.app V.1 ≫ frame.hom.app V.1) ((W.ι.appIso V.1).hom y)) = y
      rw [hframe₁]
      change (W.ι.appIso V.1).inv ((W.ι.appIso V.1).hom y) = y
      exact Iso.hom_inv_id_apply _ y
    let coeffLinear : M →ₗ[R] R :=
      { toFun := coeff
        map_add' := by
          intro x y
          dsimp only [coeff]
          rw [map_add, map_add]
          exact (W.ι.appIso V.1).inv.hom.map_add _ _
        map_smul' := by
          intro r x
          dsimp only [coeff]
          rw [Scheme.Modules.smul_restrictAppIso_inv_apply]
          erw [Scheme.Modules.Hom.app_smul]
          change (W.ι.appIso V.1).inv.hom ((W.ι.appIso V.1).hom.hom r * _) = r * _
          erw [map_mul]
          erw [Iso.hom_inv_id_apply] }
    exact ⟨LinearEquiv.ofBijective coeffLinear
      ⟨fun x y hxy => by
        have h := congrArg invCoeff hxy
        change invCoeff (coeff x) = invCoeff (coeff y) at h
        simpa only [hleft] using h,
       fun y => ⟨invCoeff y, hright y⟩⟩⟩
  -- The ideal of all dual evaluations of `m` is generated by its coordinate.
  have hspan : ∀ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] R) (m : M),
      Ideal.span (Set.range fun φ : Module.Dual R M => φ m) = Ideal.span {e m} := by
    intro R M _ _ _ e m
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨φ, rfl⟩
      have hm : m = e m • e.symm 1 := by
        apply e.injective
        simp
      have hφ : φ m = e m * φ (e.symm 1) := by
        calc φ m = φ (e m • e.symm 1) := congrArg φ hm
          _ = e m * φ (e.symm 1) := by rw [map_smul, smul_eq_mul]
      change φ m ∈ _
      rw [hφ]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · refine Ideal.span_le.mpr ?_
      rintro _ rfl
      exact Ideal.subset_span ⟨e.toLinearMap, rfl⟩
  have key : ∀ {X S : Scheme.{0}} (f : X ⟶ S) [Flat f] [LocallyOfFiniteType f]
      [IsLocallyNoetherian S] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
      (s : Γ(L.obj, ⊤)) (I : X.IdealSheafData)
      (_ : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
        Nonempty ((Scheme.Modules.restrictFunctor U.1.ι).obj L.obj ≅
          SheafOfModules.unit U.1.toScheme.ringCatSheaf))
      (_ : I = Classical.choose («ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal» X L s))
      (_ : ∀ y : S, Mono ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback (f.fiberι y)).obj L.obj)).symm
        (((Scheme.Modules.pullbackPushforwardAdjunction (f.fiberι y)).unit.app L.obj).app ⊤ s))),
      Flat (I.subschemeι ≫ f) := by
    intro X S f _ _ _ L s I hloc hI hfib
    have hideal := (Classical.choose_spec («ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal» X L s)).2.1
    rw [← hI] at hideal
    refine «def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1»
      f L.obj (L.obj.sectionsEquivTop.symm s) I ?_ ?_
    · intro x
      obtain ⟨U, hx, ⟨frame⟩⟩ := hloc x
      have : IsAffine U.1.toScheme := U.2
      let V : U.1.toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
      obtain ⟨e⟩ := hframe L.obj U.1 frame V
      let U' : X.affineOpens := ⟨U.1.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion U.1.ι⟩
      refine ⟨U', ⟨⟨x, hx⟩, trivial, rfl⟩, e, ?_⟩
      have hv : (L.obj.sectionsEquivTop.symm s).val (Opposite.op U'.1) =
          L.obj.presheaf.map (homOfLE (show U'.1 ≤ ⊤ from le_top)).op s :=
        Scheme.Modules.sectionsEquivTop_symm_val _ _ _
      rw [hv]
      exact (hideal U').trans (hspan e _)
    · intro y
      have h := hpb (f.fiberι y) L.obj s
      have hsymm : (SheafOfModules.unitHomEquiv L.obj).symm (L.obj.sectionsEquivTop.symm s) =
          (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop L.obj).symm s := by
        rw [Equiv.eq_symm_apply, Scheme.Modules.unitHomEquivTop_apply]
        have hc := SheafOfModules.unitHomEquiv_apply_coe L.obj
          ((SheafOfModules.unitHomEquiv L.obj).symm (L.obj.sectionsEquivTop.symm s))
          (Opposite.op ⊤)
        rw [Equiv.apply_symm_apply] at hc
        exact hc.symm.trans ((L.obj.sectionsEquivTop_apply _).symm.trans
          (L.obj.sectionsEquivTop.apply_symm_apply s))
      rw [hsymm, h]
      exact mono_comp' inferInstance (hfib y)
  obtain ⟨-, -, hInv, -, -⟩ :=
    «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme»
  have := «def.parameter_space_of_cubics.smooth_fiber_locus.flat.application_base_locally_noetherian»
  let _ : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) := MvPolynomial.gradedAlgebra
  have hlft := «def.parameter_space_of_cubics.smooth_fiber_locus.flat.ambient_projection_locally_finite_type»
  have hfib := «def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor»
  have hP5 : Flat (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom := AlgebraicGeometry.flat_of_field _
  have hflat : Flat (pullback.fst
      «def.parameter_space_of_cubics.projective_space_of_forms».hom
      (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom) := inferInstance
  let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
  let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
  let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
  let P := pullback PV.hom P5.hom
  let L := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1
  let σ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».2
  let LB : TauCeti.AlgebraicGeometry.InvertibleSheaf P := ⟨L, by
    apply (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover).2
    let W : P → P.Opens := fun x => (Classical.choose (hInv x)).1
    have hCover : TopologicalSpace.IsOpenCover W :=
      TopologicalSpace.IsOpenCover.mk (top_unique fun x _ =>
        TopologicalSpace.Opens.mem_iSup.mpr ⟨x, (Classical.choose_spec (hInv x)).1⟩)
    refine ⟨P, W, hCover, ?_⟩
    intro x
    exact ⟨(Classical.choice (Classical.choose_spec (hInv x)).2).symm⟩⟩
  have hI_new : HodgeAtoms.sectionZeroSchemeIdeal P L σ =
    Classical.choose
      («ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal» P LB σ) := by
    rw [HodgeAtoms.sectionZeroSchemeIdeal_def]
    apply Scheme.IdealSheafData.ext
    funext U
    rw [«ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal.affine_recovery» P L hInv σ U,
      (Classical.choose_spec («ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal» P LB σ)).2.1 U]
  exact key _ _ _ _ hInv hI_new hfib
