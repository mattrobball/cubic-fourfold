module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.kahler_differentials.affine_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation.kahler_differentials_quasicoherent.affine_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation.affine_local_qc_module_frames.quasicoherent_affine_frame_transport
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import all TauCeti.AlgebraicGeometry.Modules.GlobalSections
import Mathlib.RingTheory.Localization.Free

public section

open CategoryTheory Opposite AlgebraicGeometry

/-- A finitely presented module which is free of rank `d` at every prime is free
of that rank after restricting to a principal neighborhood of each prime. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation.affine_local_qc_module_frames.localized_finite_presentation_neighborhood_free"]
theorem localized_finite_presentation_neighborhood_free
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] (d : ℕ)
    (hrank : ∀ p : PrimeSpectrum R,
      Module.Free (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl M) ∧
      Module.finrank (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl M) = d) :
    ∀ p : PrimeSpectrum R, ∃ r : R, r ∉ p.asIdeal ∧
      Module.Finite (Localization (Submonoid.powers r))
        (LocalizedModule.Away r M) ∧
      Module.Free (Localization (Submonoid.powers r))
        (LocalizedModule.Away r M) ∧
      Module.finrank (Localization (Submonoid.powers r))
        (LocalizedModule.Away r M) = d := by
  intro p
  let f := LocalizedModule.mkLinearMap p.asIdeal.primeCompl M
  have hfree : Module.Free (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl M) := (hrank p).1
  obtain ⟨r, hr, hfreeAway, hrank'⟩ :=
    @Module.FinitePresentation.exists_free_localizedModule_powers
      R M _ _ _ p.asIdeal.primeCompl (LocalizedModule p.asIdeal.primeCompl M) _ _ f _
      (Localization.AtPrime p.asIdeal)
      _ _ _ _ _ _ inferInstance hfree
  have hfinite : Module.Finite (Localization (Submonoid.powers r))
      (LocalizedModule.Away r M) := by infer_instance
  exact ⟨r, hr, hfinite, hfreeAway, hrank'.trans (hrank p).2⟩

/-- For a quasi-coherent module sheaf on a scheme, finite presentation and a primewise
free basis of fixed finite rank on an affine cover yield actual local free frames of
that rank. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation.affine_local_qc_module_frames"]
theorem affine_local_qc_module_frames.{u, v}
    (Y : Scheme.{u})
    [∀ V : Y.Opens, HasWeakSheafify ((Opens.grothendieckTopology Y).over V) AddCommGrpCat]
    [∀ V : Y.Opens, ((Opens.grothendieckTopology Y).over V).WEqualsLocallyBijective AddCommGrpCat]
    (M : Y.Modules) [M.IsQuasicoherent] {ι : Type v} (U : ι → Y.affineOpens)
    (hcover : (⨆ i, (U i : Y.Opens)) = ⊤) (d : ℕ)
    (hfp : ∀ i, Module.FinitePresentation
      Γ(Y, (U i : Y.Opens)) Γ(M, (U i : Y.Opens)))
    (hrank : ∀ i (p : PrimeSpectrum Γ(Y, (U i : Y.Opens))),
      Module.Free (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl (Γ(M, (U i : Y.Opens)))) ∧
      Module.finrank (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl (Γ(M, (U i : Y.Opens)))) = d) :
    ∃ q : SheafOfModules.LocalGeneratorsData.{u} M,
      q.IsLocallyFreeData ∧
      ∀ j : q.I, Nonempty ((q.generators j).I ≃ Fin d) := by
  have hlocal : ∀ i (p : PrimeSpectrum Γ(Y, (U i : Y.Opens))),
      ∃ r : Γ(Y, (U i : Y.Opens)), r ∉ p.asIdeal ∧
        Module.Finite (Localization (Submonoid.powers r))
          (LocalizedModule.Away r (Γ(M, (U i : Y.Opens)))) ∧
        Module.Free (Localization (Submonoid.powers r))
          (LocalizedModule.Away r (Γ(M, (U i : Y.Opens)))) ∧
        Module.finrank (Localization (Submonoid.powers r))
          (LocalizedModule.Away r (Γ(M, (U i : Y.Opens)))) = d := by
    intro i p
    obtain ⟨r, hr, hfinite, hfree, hrank⟩ :=
      localized_finite_presentation_neighborhood_free d (hrank i) p
    exact ⟨r, hr, hfinite, hfree, hrank⟩
  exact quasicoherent_affine_frame_transport Y M U hcover d hfp hlocal

/-- A map from a presheaf to a sheaf which is an isomorphism on a topological
basis makes the sheafification unit an isomorphism on every member of that basis. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation.kahler_affine_comparison_natural.sheafification_unit_on_basis"]
theorem sheafification_unit_on_basis
    {X : TopCat} {C : Type*} [Category C]
    [HasWeakSheafify (Opens.grothendieckTopology X) C]
    (P : X.Presheaf C) (M : X.Sheaf C) (q : P ⟶ M.obj)
    {ι : Type*} (B : ι → TopologicalSpace.Opens X)
    (hB : TopologicalSpace.Opens.IsBasis (Set.range B))
    (hq : ∀ i, IsIso (q.app (op (B i)))) :
    ∀ i, IsIso ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) P).app
      (op (B i))) := by
  let J := Opens.grothendieckTopology X
  let S : X.Sheaf C := (presheafToSheaf J C).obj P
  let η : P ⟶ S.obj := CategoryTheory.toSheafify J P
  let G := inducedFunctor B
  let qB := Functor.whiskerLeft G.op q
  have : IsIso qB := by
    apply (NatTrans.isIso_iff_isIso_app qB).mpr
    intro i
    exact hq i.unop
  let r : M.obj ⟶ S.obj :=
    TopCat.Sheaf.restrictHomEquivHom M.obj S hB
      (inv qB ≫ Functor.whiskerLeft G.op η)
  have hr (i : ι) : r.app (op (B i)) =
      inv (q.app (op (B i))) ≫ η.app (op (B i)) := by
    change (TopCat.Sheaf.restrictHomEquivHom M.obj S hB
      (inv qB ≫ Functor.whiskerLeft G.op η)).app (op (B i)) = _
    rw [TopCat.Sheaf.extend_hom_app]
    simp only [NatTrans.comp_app, NatIso.isIso_inv_app]
    rfl
  let t : S.obj ⟶ M.obj := sheafifyLift J q M.property
  have ht : η ≫ t = q := toSheafify_sheafifyLift J q M.property
  have hrt : r ≫ t = 𝟙 M.obj := by
    apply TopCat.Sheaf.hom_ext M.obj M hB
    intro i
    have := hq i
    rw [NatTrans.comp_app, hr, Category.assoc]
    have hti := congrArg (fun a ↦ a.app (op (B i))) ht
    change η.app (op (B i)) ≫ t.app (op (B i)) = q.app (op (B i)) at hti
    rw [hti, IsIso.inv_hom_id]
    rfl
  have htr : t ≫ r = 𝟙 S.obj := by
    apply sheafify_hom_ext J _ _ S.property
    change η ≫ (t ≫ r) = η ≫ 𝟙 S.obj
    rw [← Category.assoc, ht, Category.comp_id]
    apply TopCat.Sheaf.hom_ext P S hB
    intro i
    have := hq i
    rw [NatTrans.comp_app, hr, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have : IsIso t := ⟨⟨r, htr, hrt⟩⟩
  intro i
  have := hq i
  have hti := congrArg (fun a ↦ a.app (op (B i))) ht
  change η.app (op (B i)) ≫ t.app (op (B i)) = q.app (op (B i)) at hti
  change IsIso (η.app (op (B i)))
  apply (isIso_comp_right_iff (η.app (op (B i))) (t.app (op (B i)))).mp
  rw [hti]
  infer_instance

/-- The actual sheafification-based Kähler differential module sheaf has canonical
comparisons with ordinary affine Kähler differentials: they carry the sheaf's universal
derivation to the ordinary universal derivation and commute with every affine restriction. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation.kahler_affine_comparison_natural"]
theorem kahler_affine_comparison_natural
    (Y : Scheme) (f : Y ⟶ Spec (CommRingCat.of ℂ)) :
    let α := fun V : Y.Opens ↦
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ V (by simp)
    ∃ (e : ∀ V : Y.affineOpens,
        (letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ).val.obj (op (V : Y.Opens)) ≅
          CommRingCat.KaehlerDifferential (α (V : Y.Opens))),
      (∀ (V : Y.affineOpens) (a : Γ(Y, (V : Y.Opens))),
        (e V).hom.hom
          ((letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).universalDerivation ℂ).d (X := op (V : Y.Opens)) a) =
            CommRingCat.KaehlerDifferential.d a) ∧
      (∀ (V W : Y.affineOpens) (h : (W : Y.Opens) ≤ (V : Y.Opens))
        (m : (letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ).val.obj (op (V : Y.Opens))),
        (e W).hom.hom (((letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ).val.map (homOfLE h).op).hom m) =
          (CommRingCat.KaehlerDifferential.map
            (f := α (V : Y.Opens)) (f' := α (W : Y.Opens))
            (g := 𝟙 (CommRingCat.of ℂ))
            (g' := Y.presheaf.map (homOfLE h).op)
            (by simp only [α, Category.id_comp, Category.assoc, Scheme.Hom.appLE_map])).hom
            ((e V).hom.hom m)) := by
  classical
  let α : (Functor.const Y.Opensᵒᵖ).obj (CommRingCat.of ℂ) ⟶ Y.presheaf :=
    { app := fun V ↦ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        f.appLE ⊤ V.unop (by simp)
      naturality := fun {V W} i ↦ by
        dsimp
        rw [Category.id_comp, Category.assoc]
        rw [f.appLE_map (U := ⊤) (V := V.unop) (by simp) i] }
  let P := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α
  let η : P ⟶
      ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj P).val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app P
  obtain ⟨M, d, eM, hdM, hnM⟩ :=
    affine_gluing Y f (fun V : Y.affineOpens ↦ V) (iSup_affineOpens_eq_top Y)
  let A (V : Y.affineOpens) : {V : Y.affineOpens // ∃ i : Y.affineOpens,
      (V : Y.Opens) ≤ (i : Y.Opens)} := ⟨V, V, le_rfl⟩
  let dC : PresheafOfModulesOfCommRing.Derivation' M.val α :=
    { d := d.d
      d_mul := d.d_mul
      d_map := d.d_map
      d_app := fun {U} z ↦ by
        change d.d ((f.appLE ⊤ U.unop (by simp)).hom
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom z)) = 0
        change d.d ((Y.presheaf.map (homOfLE
          (show U.unop ≤ f ⁻¹ᵁ ⊤ by simp)).op).hom
            ((f.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom z))) = 0
        let i := (homOfLE (show U.unop ≤ f ⁻¹ᵁ ⊤ by simp)).op
        let z' := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom z
        have hz : d.d ((f.app ⊤).hom z') = 0 := d.d_app (X := op ⊤) z'
        exact (d.d_map i ((f.app ⊤).hom z')).trans
          ((congrArg (fun x ↦ (M.val.map i).hom x) hz).trans (map_zero _)) }
  let q : P ⟶ M.val :=
    (PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' α).desc dC
  have hq (V : Y.affineOpens) : q.app (op (V : Y.Opens)) = (eM (A V)).inv := by
    apply CommRingCat.KaehlerDifferential.ext
    intro a
    apply (eM (A V)).toLinearEquiv.injective
    change (eM (A V)).hom.hom
      ((q.app (op (V : Y.Opens))).hom (CommRingCat.KaehlerDifferential.d a)) =
        (eM (A V)).hom.hom ((eM (A V)).inv.hom (CommRingCat.KaehlerDifferential.d a))
    have hfac := PresheafOfModulesOfCommRing.Derivation.congr_d
      ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' α).fac dC) a
    change (q.app (op (V : Y.Opens))).hom (CommRingCat.KaehlerDifferential.d a) = d.d a
      at hfac
    rw [hfac, hdM (A V) a]
    exact (Iso.inv_hom_id_apply (eM (A V)) (CommRingCat.KaehlerDifferential.d a)).symm
  have hbasis : TopologicalSpace.Opens.IsBasis
      (Set.range (fun V : Y.affineOpens ↦ (V : Y.Opens))) := by
    simpa [Subtype.range_coe_subtype] using Y.isBasis_affineOpens
  have hq' (V : Y.affineOpens) :
      IsIso (((PresheafOfModules.toPresheaf _).map q).app (op (V : Y.Opens))) := by
    have : IsIso (q.app (op (V : Y.Opens))) := by
      rw [hq]
      exact (eM (A V)).isIso_inv
    change IsIso ((forget₂ (ModuleCat Γ(Y, (V : Y.Opens))) AddCommGrpCat).map
      (q.app (op (V : Y.Opens))))
    infer_instance
  have hη (V : Y.affineOpens) : IsIso (η.app (op (V : Y.Opens))) := by
    have h := sheafification_unit_on_basis P.presheaf
      ((SheafOfModules.toSheaf Y.ringCatSheaf).obj M)
      ((PresheafOfModules.toPresheaf _).map q)
      (fun V : Y.affineOpens ↦ (V : Y.Opens)) hbasis hq' V
    apply (isIso_iff_of_reflects_iso (η.app (op (V : Y.Opens)))
      (forget₂ (ModuleCat Γ(Y, (V : Y.Opens))) AddCommGrpCat)).mp
    exact h
  let (V : Y.affineOpens) : IsIso (η.app (op (V : Y.Opens))) := hη V
  refine ⟨fun V ↦ (asIso (η.app (op (V : Y.Opens)))).symm, ?_, ?_⟩
  · intro V a
    change (inv (η.app (op (V : Y.Opens)))).hom
      ((η.app (op (V : Y.Opens))).hom (CommRingCat.KaehlerDifferential.d a)) = _
    exact Iso.hom_inv_id_apply (asIso (η.app (op (V : Y.Opens)))) _
  · intro V W h m
    let n := (inv (η.app (op (V : Y.Opens)))).hom m
    have hm : (η.app (op (V : Y.Opens))).hom n = m :=
      Iso.inv_hom_id_apply (asIso (η.app (op (V : Y.Opens)))) m
    have hnat := PresheafOfModules.naturality_apply η (homOfLE h).op n
    change (inv (η.app (op (W : Y.Opens)))).hom
      ((((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj P).val.map
        (homOfLE h).op).hom m) = (P.map (homOfLE h).op).hom n
    rw [← hm]
    exact (congrArg (fun z ↦ (inv (η.app (op (W : Y.Opens)))).hom z)
      hnat.symm).trans
        (Iso.hom_inv_id_apply (asIso (η.app (op (W : Y.Opens)))) _)


@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation.kahler_differentials_quasicoherent"]
theorem kahler_differentials_quasicoherent
    (Y : Scheme) (f : Y ⟶ Spec (CommRingCat.of ℂ)) :
    (letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ).IsQuasicoherent := by
  exact (SheafOfModules.QuasicoherentData.bind
    (M := (letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ))
    (X := fun U : Y.affineOpens ↦ (U : Y.Opens))
    ((Opens.coversTop_iff Y (fun U : Y.affineOpens ↦ (U : Y.Opens))).2
      (iSup_affineOpens_eq_top Y))
    (fun U ↦ (kahler_differentials_quasicoherent_affine_restriction Y f U).nonempty_quasicoherentData.some)).isQuasicoherent

/-- For arbitrary schemes over `Spec ℂ`, ordinary affine Kähler differentials that are
finitely presented and have exact prime-local rank `d` give actual local frames of the
existing Kähler differential sheaf, including rank zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation"]
theorem frame_gluing_with_finite_presentation
    (Y : Scheme)
    (f : Y ⟶ Spec (CommRingCat.of ℂ)) {ι : Type*}
    (U : ι → Y.affineOpens)
    (hcover : (⨆ i, (U i : Y.Opens)) = ⊤) (d : ℕ)
    (hfp : ∀ i, Module.FinitePresentation
      Γ(Y, (U i : Y.Opens))
        (↑(CommRingCat.KaehlerDifferential
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
            f.appLE ⊤ (U i : Y.Opens) (by simp)))))
    (hrank : ∀ i (p : PrimeSpectrum Γ(Y, (U i : Y.Opens))),
      Module.Free (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl
          (↑(CommRingCat.KaehlerDifferential
            ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
              f.appLE ⊤ (U i : Y.Opens) (by simp))))) ∧
      Module.finrank (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl
          (↑(CommRingCat.KaehlerDifferential
            ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
              f.appLE ⊤ (U i : Y.Opens) (by simp))))) = d) :
    letI : ∀ V : Y.Opens,
        HasWeakSheafify ((Opens.grothendieckTopology Y).over V) AddCommGrpCat :=
      fun V => CategoryTheory.sheafToPresheaf_isRightAdjoint
        ((Opens.grothendieckTopology Y).over V) AddCommGrpCat
    letI : ∀ V : Y.Opens,
        ((Opens.grothendieckTopology Y).over V).WEqualsLocallyBijective AddCommGrpCat :=
      fun V => CategoryTheory.GrothendieckTopology.instWEqualsLocallyBijectiveOfHasWeakSheafifyOfHasSheafComposeOfPreservesSheafificationOfReflectsIsomorphismsForget
        ((Opens.grothendieckTopology Y).over V)
    ∃ q : (letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ).LocalGeneratorsData,
      q.IsLocallyFreeData ∧
      ∀ j : q.I, Nonempty ((q.generators j).I ≃ Fin d) := by
  have hcmp := kahler_affine_comparison_natural Y f
  have hqc := kahler_differentials_quasicoherent Y f
  have hfp' : ∀ i, Module.FinitePresentation Γ(Y, (U i : Y.Opens))
      Γ((letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ), (U i : Y.Opens)) := by
    intro i
    let N : ModuleCat Γ(Y, (U i : Y.Opens)) :=
      CommRingCat.KaehlerDifferential ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        f.appLE ⊤ (U i : Y.Opens) (by simp))
    let M : ModuleCat Γ(Y, (U i : Y.Opens)) :=
      (letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ).val.obj (op (U i : Y.Opens))
    let e : M ≃ₗ[Γ(Y, (U i : Y.Opens))] N :=
      (Classical.choose hcmp (U i)).toLinearEquiv
    have : Module.FinitePresentation Γ(Y, (U i : Y.Opens)) N := hfp i
    exact Module.FinitePresentation.of_equiv e.symm
  have hrank' : ∀ i (p : PrimeSpectrum Γ(Y, (U i : Y.Opens))),
      Module.Free (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl
          (Γ((letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ), (U i : Y.Opens)))) ∧
      Module.finrank (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl
          (Γ((letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ), (U i : Y.Opens)))) = d := by
    intro i p
    let N : ModuleCat Γ(Y, (U i : Y.Opens)) :=
      CommRingCat.KaehlerDifferential ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        f.appLE ⊤ (U i : Y.Opens) (by simp))
    let M : ModuleCat Γ(Y, (U i : Y.Opens)) :=
      (letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ).val.obj (op (U i : Y.Opens))
    let e : M ≃ₗ[Γ(Y, (U i : Y.Opens))] N :=
      (Classical.choose hcmp (U i)).toLinearEquiv
    let fM := LocalizedModule.mkLinearMap p.asIdeal.primeCompl M
    let fN := LocalizedModule.mkLinearMap p.asIdeal.primeCompl N
    let m := IsLocalizedModule.map p.asIdeal.primeCompl fM fN e.toLinearMap
    let e' : LocalizedModule p.asIdeal.primeCompl M ≃ₗ[Localization.AtPrime p.asIdeal]
        LocalizedModule p.asIdeal.primeCompl N :=
      LinearEquiv.ofBijective (m.extendScalarsOfIsLocalization
        p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)) ⟨
        IsLocalizedModule.map_injective p.asIdeal.primeCompl fM fN e.toLinearMap e.injective,
        IsLocalizedModule.map_surjective p.asIdeal.primeCompl fM fN e.toLinearMap e.surjective⟩
    have : Module.Free (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl N) := (hrank i p).1
    exact ⟨Module.Free.of_equiv e'.symm,
      e'.finrank_eq.trans (hrank i p).2⟩
  obtain ⟨q, hq, hqRank⟩ :=
    affine_local_qc_module_frames Y
      (letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ) U hcover d
      hfp' hrank'
  have hcov : TopologicalSpace.IsOpenCover q.X :=
    (Opens.coversTop_iff _ _).mp q.coversTop
  have hcov' : TopologicalSpace.IsOpenCover (fun j : ULift q.I => q.X j.down) := by
    apply TopologicalSpace.IsOpenCover.mk
    apply TopologicalSpace.Opens.ext
    rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top,
      Set.iUnion_eq_univ_iff]
    intro x
    obtain ⟨j, hj⟩ := hcov.exists_mem x
    exact ⟨ULift.up j, hj⟩
  exact ⟨{ I := ULift q.I
           X := fun j => q.X j.down
           coversTop := (Opens.coversTop_iff _ _).mpr hcov'
           generators := fun j => q.generators j.down },
    ⟨fun j => hq.isIso j.down⟩, fun j => hqRank j.down⟩
