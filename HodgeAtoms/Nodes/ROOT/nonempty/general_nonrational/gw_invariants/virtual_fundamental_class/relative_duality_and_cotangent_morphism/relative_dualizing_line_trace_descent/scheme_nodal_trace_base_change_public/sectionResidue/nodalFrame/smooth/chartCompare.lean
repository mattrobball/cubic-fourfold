module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.nodalFrame.smooth.restrictedChartData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_locus_identity_chart
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.nodalFrame.smooth.restrictedChartTransition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.chart_square_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_sections_etale

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackId
  pullbackExteriorPowerComparison)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- Given smooth-chart differential identifications `σV` and `σY` compatible with `smoothLocusIso`
and the chart transition along `j`, `σY ∘ ψ` maps the pulled-back smooth-locus differential of
`t₀ mod I` to `d(t₀ mod I)`. -/
theorem smoothChart_sigma_eval
    {C S P : Scheme.{u}} (c : ℕ) (f : C ⟶ S) [PrestableFamily f] (p : P ⟶ S)
    (i : C ⟶ P) [IsClosedImmersion i] (hi : i ≫ p = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) p)
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ P) [IsOpenImmersion a]
    (j : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶
      f.smoothLocus.toScheme) [IsOpenImmersion j]
    (sq : IsPullback (j ≫ f.smoothLocus.ι) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (t₀ : A)
    [hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj
      ((pullback i).obj (relativeDifferentialSheaf p))).IsQuasicoherent]
    (hsmY : SmoothOfRelativeDimension (c + 1) (a ≫ p))
    (hregY : IsRegularClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))))
    (hrankY : ∀ y : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))),
      ∃ U, y ∈ U ∧
      Nonempty (SheafOfModules.free
        (R := (Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).ringCatSheaf.over U)
        (ULift.{u} (Fin ((c + 1) - 1))) ≅
        (@Scheme.Hom.conormal _ _ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
          (@IsImmersion.instOfIsClosedImmersion _ _ _ hregY.1)).obj.over U)) :
    let n := c + 1
    let L := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
    let k := j ≫ f.smoothLocus.ι
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let Y := Spec (CommRingCat.of B)
    let q : Y ⟶ Spec A := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    letI : IsClosedImmersion q := hregY.1
    let chart : LCICurveChart f :=
      { W := C, e := 𝟙 C, etale := inferInstance, P := P, p := p, d := n,
        positive := Nat.succ_pos c, smooth := hs, i := i, regular := hr,
        comm := hi.trans (Category.id_comp f).symm, conormalRank := rank }
    let αC := ((pullbackId C).app L).symm ≪≫
      schemeNodalDualizingLine_chartIso (𝟙 S) f f (Category.comp_id f) chart
    let hcommY : q ≫ (a ≫ p) = k ≫ f := by
      rw [← Category.assoc, ← sq.w, Category.assoc, hi]
    let chartY : LCICurveChart f :=
      { W := Y, e := k, etale := inferInstance, P := Spec A, p := a ≫ p, d := n,
        positive := Nat.succ_pos c, smooth := hsmY, i := q, regular := hregY,
        comm := hcommY, conormalRank := hrankY }
    let hVdata := smoothLocus_identityChartData f
    let chartV : LCICurveChart f :=
      { W := f.smoothLocus.toScheme, e := f.smoothLocus.ι, etale := inferInstance,
        P := f.smoothLocus.toScheme, p := f.smoothLocus.ι ≫ f, d := 1, positive := le_rfl,
        smooth := hVdata.1, i := 𝟙 f.smoothLocus.toScheme, regular := hVdata.2.choose,
        comm := Category.id_comp _, conormalRank := hVdata.2.choose_spec }
    let E_Y : Y.Modules := (pullback q).obj (relativeDifferentialSheaf (a ≫ p))
    let detE_Y : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf n).obj E_Y
    let detN_Y : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf c).obj q.conormal.obj
    let Φ_D : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf n).obj
          ((pullback i).obj (relativeDifferentialSheaf p))) ≅ detE_Y :=
      asIso ((pullbackExteriorPowerComparison k n).app
          ((pullback i).obj (relativeDifferentialSheaf p))) ≪≫
        (SheafOfModules.exteriorPower Y.sheaf n).mapIso (restrictedAmbientDiffIso p sq)
    let Φ_N : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅
        detN_Y :=
      asIso ((pullbackExteriorPowerComparison k c).app i.conormal.obj) ≪≫
        (SheafOfModules.exteriorPower Y.sheaf c).mapIso (restrictedConormalIso sq)
    let lineEqY := localDeterminantLine_eq (a ≫ p) q n hsmY (Nat.succ_pos c) hregY hrankY
    let LineY := localDeterminantLine (a ≫ p) q n hsmY (Nat.succ_pos c) hregY hrankY
    let LineV := localDeterminantLine chartV.p chartV.i chartV.d chartV.smooth chartV.positive
      chartV.regular chartV.conormalRank
    let θ_k : (pullback k).obj (localDeterminantLine p i n hs (Nat.succ_pos c) hr rank) ≅ LineY :=
      affineLocalDeterminantIdentification p i n hs (Nat.succ_pos c) hr rank k detE_Y detN_Y
        Φ_D Φ_N ≪≫ (eqToIso lineEqY).symm
    let ψ : (pullback j).obj ((pullback f.smoothLocus.ι).obj L) ≅ LineY :=
      (pullbackComp j f.smoothLocus.ι).app L ≪≫ (pullback k).mapIso αC ≪≫ θ_k
    let Ω_Y : Y.Modules := (schemeDifferentialPair (k ≫ f)).1
    let Ω_V : f.smoothLocus.toScheme.Modules := (schemeDifferentialPair (f.smoothLocus.ι ≫ f)).1
    let δ_j := (schemeDifferentialPair_etaleComparison (f.smoothLocus.ι ≫ f) (k ≫ f) j (𝟙 S)
      (by rw [← Category.assoc, Category.comp_id])).exists.choose
    let ω₀ : Γ(Ω_Y, ⊤) :=
      (schemeDifferentialPair (k ≫ f)).2.d
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (Ideal.Quotient.mk I t₀))
    let v := (schemeNodalDualizingLine_smoothLocusIso (𝟙 S) f f (Category.comp_id f)).inv.val.app
      (op (j ''ᵁ ⊤)) (affineChartDifferential (f.smoothLocus.ι ≫ f) j (Ideal.Quotient.mk I t₀))
    ∀ (σV : LineV ≅ Ω_V) (σY : LineY ≅ Ω_Y),
      schemeNodalDualizingLine_smoothLocusIso (𝟙 S) f f (Category.comp_id f) =
        schemeNodalDualizingLine_chartIso (𝟙 S) f f (Category.comp_id f) chartV ≪≫ σV →
      (local_orientation_comparison_exists f chartV chartY j rfl).exists.choose.hom ≫ σY.hom =
        (pullback j).map σV.hom ≫ δ_j.hom →
      σY.hom.app ⊤
        (ψ.hom.app ⊤ (j.pullbackSectionsLE ((pullback f.smoothLocus.ι).obj L) (j ''ᵁ ⊤) ⊤
          (j.preimage_image_eq ⊤).ge v)) = ω₀ := by
  intro n L k I B Y q chart αC hcommY chartY hVdata chartV E_Y detE_Y detN_Y Φ_D Φ_N lineEqY
    LineY LineV θ_k ψ Ω_Y Ω_V δ_j ω₀ v σV σY hsm_iso hσ_sq
  have : IsOpenImmersion k := inferInstance
  have htr_k : (local_orientation_comparison_exists f chart chartY k (Category.comp_id k)).exists.choose =
      θ_k :=
    openRestriction_transition_eq f chart Y k inferInstance (Spec A) a (Nat.succ_pos c) hsmY q
      hregY hcommY hrankY k (Category.comp_id k) sq
  have hchartY : (pullback k).mapIso αC ≪≫ θ_k =
      schemeNodalDualizingLine_chartIso (𝟙 S) f f (Category.comp_id f) chartY := by
    have hnatC := schemeNodalDualizingLine_chartIso_natural (𝟙 S) f f (Category.comp_id f)
      chart chartY k (Category.comp_id k)
    rw [htr_k] at hnatC
    have hid_k : (pullback k).mapIso ((pullbackId C).app L) =
        (pullbackComp k (𝟙 C)).app L ≪≫ (pullbackCongr (Category.comp_id k)).app L := by
      apply Iso.ext
      have htr := pullbackComp_id_transport k k L (Category.comp_id k).symm rfl
      have hcongr_inv : ∀ {X₁ X₂ : Scheme.{u}} {g₁ g₂ : X₁ ⟶ X₂} (h : g₁ = g₂) (M : X₂.Modules),
          ((pullbackCongr h.symm).app M).inv = ((pullbackCongr h).app M).hom := by
        rintro X₁ X₂ g₁ _ rfl M; rfl
      have hcongr_rfl : ∀ {X₁ X₂ : Scheme.{u}} (g : X₁ ⟶ X₂) (M : X₂.Modules),
          ((pullbackCongr (rfl : g = g)).app M).inv = 𝟙 ((pullback g).obj M) := fun _ _ => rfl
      rw [hcongr_inv (Category.comp_id k) L, hcongr_rfl k L,
        Category.comp_id ((pullbackCongr (Category.comp_id k)).app L).hom] at htr
      exact htr.symm
    have hcancel : ∀ {X₁ X₂ X₃ X₄ : Y.Modules}
        (a1 : X₂ ≅ X₁) (a2 : X₂ ≅ X₃) (a3 : X₃ ≅ X₄) (a4 : X₁ ≅ X₄),
        a2 ≪≫ a3 = a1 ≪≫ a4 → (a1.symm ≪≫ a2) ≪≫ a3 = a4 := by
      intro _ _ _ _ a1 a2 a3 a4 h
      rw [Iso.trans_assoc, h, Iso.symm_self_id_assoc]
    dsimp only [αC]
    rw [Functor.mapIso_trans, Functor.mapIso_symm]
    exact hcancel ((pullback k).mapIso ((pullbackId C).app L)) _ θ_k _ (by
      rw [hid_k, Iso.trans_assoc]; exact hnatC)
  have hδ_j := (schemeDifferentialPair_etaleComparison (f.smoothLocus.ι ≫ f) (k ≫ f) j (𝟙 S)
    (by rw [← Category.assoc, Category.comp_id])).exists.choose_spec
  have hψ_σ : ψ ≪≫ σY =
      (pullback j).mapIso (schemeNodalDualizingLine_smoothLocusIso (𝟙 S) f f (Category.comp_id f)) ≪≫
        δ_j := by
    have hnatV := schemeNodalDualizingLine_chartIso_natural (𝟙 S) f f (Category.comp_id f)
      chartV chartY j rfl
    have hψ_eq : (pullback j).mapIso
        (schemeNodalDualizingLine_chartIso (𝟙 S) f f (Category.comp_id f) chartV) ≪≫
        (local_orientation_comparison_exists f chartV chartY j rfl).exists.choose = ψ := by
      dsimp only [ψ]
      rw [hnatV, ← hchartY]
      have hrfl : ∀ {X₁ X₂ : Scheme.{u}} (g : X₁ ⟶ X₂) (M : X₂.Modules),
          (pullbackCongr (rfl : g = g)).app M = Iso.refl _ := fun _ _ => rfl
      rw [hrfl k L, Iso.refl_trans]
    rw [← hψ_eq, hsm_iso]
    have hsq_glue : ∀ {M₁ M₂ M₃ : f.smoothLocus.toScheme.Modules} {X₃ X₄ : Y.Modules}
        (g1 : M₁ ≅ M₂) (g2 : M₂ ≅ M₃) (f2 : (pullback j).obj M₂ ≅ X₃) (f3 : X₃ ≅ X₄)
        (f3' : (pullback j).obj M₃ ≅ X₄),
        f2.hom ≫ f3.hom = (pullback j).map g2.hom ≫ f3'.hom →
        ((pullback j).mapIso g1 ≪≫ f2) ≪≫ f3 = (pullback j).mapIso (g1 ≪≫ g2) ≪≫ f3' := by
      intro _ _ _ _ _ g1 g2 f2 f3 f3' h
      apply Iso.ext
      simp only [Iso.trans_hom, Functor.mapIso_hom, (pullback j).map_comp, Category.assoc, h]
    exact hsq_glue _ _ _ _ _ hσ_sq
  have hcomp_app : ∀ {X₁ X₂ X₂' X₃ : Y.Modules}
      (e₁ : X₁ ≅ X₂) (e₂ : X₂ ≅ X₃) (e₁' : X₁ ≅ X₂') (e₂' : X₂' ≅ X₃) (s : Γ(X₁, ⊤)),
      e₁ ≪≫ e₂ = e₁' ≪≫ e₂' →
      e₂.hom.app ⊤ (e₁.hom.app ⊤ s) = e₂'.hom.app ⊤ (e₁'.hom.app ⊤ s) := by
    intro X₁ _ _ X₃ e₁ e₂ e₁' e₂' s h
    have h' := congrArg (fun φ : X₁ ≅ X₃ => φ.hom.app ⊤ s) h
    simpa only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using h'
  have h1 := hcomp_app ψ σY
    ((pullback j).mapIso (schemeNodalDualizingLine_smoothLocusIso (𝟙 S) f f (Category.comp_id f)))
    δ_j
    (j.pullbackSectionsLE ((pullback f.smoothLocus.ι).obj L) (j ''ᵁ ⊤) ⊤
      (j.preimage_image_eq ⊤).ge v) hψ_σ
  rw [h1]
  have hmap_hom : ((pullback j).mapIso
      (schemeNodalDualizingLine_smoothLocusIso (𝟙 S) f f (Category.comp_id f))).hom =
      (pullback j).map
        (schemeNodalDualizingLine_smoothLocusIso (𝟙 S) f f (Category.comp_id f)).hom :=
    Functor.mapIso_hom _ _
  rw [hmap_hom]
  have hnat_j : ∀ {M N : f.smoothLocus.toScheme.Modules} (φ : M ⟶ N)
      (U : f.smoothLocus.toScheme.Opens) (hU : (⊤ : Y.Opens) ≤ j ⁻¹ᵁ U) (s : Γ(M, U)),
      ((pullback j).map φ).app ⊤ (j.pullbackSectionsLE M U ⊤ hU s) =
        j.pullbackSectionsLE N U ⊤ hU (φ.app U s) :=
    fun {M _} φ U hU s => j.pullbackSectionsLE_naturality M U ⊤ hU φ s
  rw [hnat_j (schemeNodalDualizingLine_smoothLocusIso (𝟙 S) f f (Category.comp_id f)).hom
    (j ''ᵁ ⊤) (j.preimage_image_eq ⊤).ge v]
  have hcancel_v :
      (schemeNodalDualizingLine_smoothLocusIso (𝟙 S) f f (Category.comp_id f)).hom.app (j ''ᵁ ⊤) v =
      affineChartDifferential (f.smoothLocus.ι ≫ f) j (Ideal.Quotient.mk I t₀) := by
    have hcancel_iso : ∀ {M N : f.smoothLocus.toScheme.Modules} (e : M ≅ N)
        (U : f.smoothLocus.toScheme.Opens) (s : Γ(N, U)),
        e.hom.app U (e.inv.app U s) = s := by
      intro M N e U s
      have hid := congrArg (fun φ : N ⟶ N => φ.app U s) e.inv_hom_id
      simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using hid
    exact hcancel_iso (schemeNodalDualizingLine_smoothLocusIso (𝟙 S) f f (Category.comp_id f))
      (j ''ᵁ ⊤) (affineChartDifferential (f.smoothLocus.ι ≫ f) j (Ideal.Quotient.mk I t₀))
  rw [hcancel_v, affineChartDifferential_eq]
  have hed := etaleComparison_pullbackSectionsLE_d j (f.smoothLocus.ι ≫ f) (k ≫ f)
    (by rw [← Category.assoc, Category.comp_id]) δ_j hδ_j (j ''ᵁ ⊤) ⊤
    (j.preimage_image_eq ⊤).ge (affineChartSection j (Ideal.Quotient.mk I t₀))
  refine hed.trans ?_
  congr 1
  rw [affineChartSection_eq]
  have happ : j.appLE (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge = (j.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom]; rfl
  rw [happ, Iso.trans_inv, ConcreteCategory.comp_apply]
  exact congrArg (fun φ => φ ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (Ideal.Quotient.mk I t₀)))
    (j.appIso ⊤).inv_hom_id

end HodgeAtoms
