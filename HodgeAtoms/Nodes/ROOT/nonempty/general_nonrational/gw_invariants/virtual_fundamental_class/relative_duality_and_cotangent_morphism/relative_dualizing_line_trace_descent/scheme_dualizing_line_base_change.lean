module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.normalized_lci_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.comparison_normalized.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.normalized_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_comparison_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.identity_normalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.paste_normalized

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (PrestableFamily)

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

local notation "Transition[" f ", " A ", " D ", " r ", " hr "]" =>
  Exists.choose (ExistsUnique.exists (local_orientation_comparison_exists f A D r hr))

/-- The relative dualizing lines of prestable families admit a coherent system of arbitrary
base-change isomorphisms, normalized on the local determinant presentations. The identity
square uses the family itself as the identity fiber product. Pasting Cartesian squares uses
the iterated fiber product as a representative of the composite fiber product. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change"]
theorem schemeNodalDualizingLine_baseChange :
    let ω {S C : Scheme.{u}} (f : C ⟶ S) (hf : PrestableFamily f) :=
      @schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf
    let prestable {S C S' C' : Scheme.{u}} {f : C ⟶ S}
        {g : S' ⟶ S} {gC : C' ⟶ C} {f' : C' ⟶ S'}
        (hf : PrestableFamily f) (sq : IsPullback gC f' f g) : PrestableFamily f' := by
      let _ := hf
      exact PrestableFamily.of_isPullback sq
    let Comparison := ∀ {S C S' C' : Scheme.{u}} {f : C ⟶ S}
      {g : S' ⟶ S} {gC : C' ⟶ C} {f' : C' ⟶ S'}
      (hf : PrestableFamily f) (sq : IsPullback gC f' f g),
        (Scheme.Modules.pullback gC).obj (ω f hf) ≅ ω f' (prestable hf sq)
    let ChartPullback {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'}
        (g : S' ⟶ S) (gC : C' ⟶ C) (A : LCICurveChart f) (A' : LCICurveChart f')
        (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P) : Prop :=
      IsPullback k A'.e A.e gC ∧ IsPullback l A'.p A.p g ∧ IsPullback k A'.i A.i l
    let paste {S C S' C' S'' C'' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'}
        {f'' : C'' ⟶ S''} {g : S' ⟶ S} {gC : C' ⟶ C} {h : S'' ⟶ S'}
        {hC : C'' ⟶ C'} (b : Comparison) (hf : PrestableFamily f)
        (sq : IsPullback gC f' f g) (sq' : IsPullback hC f'' f' h) :
        (Scheme.Modules.pullback (hC ≫ gC)).obj (ω f hf) ≅
          ω f'' (prestable (prestable hf sq) sq') :=
      ((Scheme.Modules.pullbackComp hC gC).app (ω f hf)).symm ≪≫
        (Scheme.Modules.pullback hC).mapIso (b hf sq) ≪≫
        b (prestable hf sq) sq'
    ∃! b : Comparison,
      (∀ {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'}
        {g : S' ⟶ S} {gC : C' ⟶ C} (_ : PrestableFamily f) (_ : IsPullback gC f' f g)
        (A : LCICurveChart f),
        ∃ (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P),
          A.d = A'.d ∧ ChartPullback g gC A A' k l) ∧
      (∀ {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'}
        {g : S' ⟶ S} {gC : C' ⟶ C} (hf : PrestableFamily f) (sq : IsPullback gC f' f g)
        (A : LCICurveChart f) (A' : LCICurveChart f')
        (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P) (hd : A.d = A'.d)
        (hs : ChartPullback g gC A A' k l),
        IsNormalizedLCIBaseChange g k l hd
          (schemeNodalDualizingLine_chartComparison hf (prestable hf sq) (b hf sq) A A' k hs.1.w)) ∧
      (∀ {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'}
        {g : S' ⟶ S} {gC : C' ⟶ C} (hf : PrestableFamily f) (sq : IsPullback gC f' f g)
        (A D : LCICurveChart f) (A' D' : LCICurveChart f')
        (kA : A'.W ⟶ A.W) (kD : D'.W ⟶ D.W)
        (lA : A'.P ⟶ A.P) (lD : D'.P ⟶ D.P)
        (hA : ChartPullback g gC A A' kA lA) (hD : ChartPullback g gC D D' kD lD)
        (r : D.W ⟶ A.W) (r' : D'.W ⟶ A'.W) [Etale r] [Etale r']
        (hr : r ≫ A.e = D.e) (hr' : r' ≫ A'.e = D'.e) (hk : r' ≫ kA = kD ≫ r),
        letI := hf
        letI := prestable hf sq
        let θA := schemeNodalDualizingLine_chartComparison hf (prestable hf sq) (b hf sq) A A' kA hA.1.w
        let θD := schemeNodalDualizingLine_chartComparison hf (prestable hf sq) (b hf sq) D D' kD hD.1.w
        (Scheme.Modules.pullback r').mapIso θA ≪≫ Transition[f', A', D', r', hr'] =
          (Scheme.Modules.pullbackComp r' kA).app Line[A] ≪≫
            (Scheme.Modules.pullbackCongr hk).app Line[A] ≪≫
            ((Scheme.Modules.pullbackComp kD r).app Line[A]).symm ≪≫
            (Scheme.Modules.pullback kD).mapIso Transition[f, A, D, r, hr] ≪≫ θD) ∧
      (∀ {S C : Scheme.{u}} (f : C ⟶ S) (hf : PrestableFamily f),
        b hf (IsPullback.id_horiz f) = (Scheme.Modules.pullbackId C).app (ω f hf)) ∧
      (∀ {S C S' C' S'' C'' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'}
        {f'' : C'' ⟶ S''} {g : S' ⟶ S} {gC : C' ⟶ C} {h : S'' ⟶ S'}
        {hC : C'' ⟶ C'} (hf : PrestableFamily f) (sq : IsPullback gC f' f g)
        (sq' : IsPullback hC f'' f' h),
        let composite := sq'.paste_horiz sq
        let i := composite.isoPullback
        let identification : IsPullback i.hom f'' (pullback.snd f (h ≫ g)) (𝟙 S'') :=
          IsPullback.of_horiz_isIso
            ⟨by simpa only [Category.comp_id] using composite.isoPullback_hom_snd⟩
        b hf composite = paste b hf sq sq' ∧
          ((Scheme.Modules.pullbackCongr composite.isoPullback_hom_fst).app (ω f hf)).symm ≪≫
            paste b hf (IsPullback.of_hasPullback f (h ≫ g)) identification =
            paste b hf sq sq') ∧
      (∀ {S₁ C₁ S₂ C₂ T₁ D₁ T₂ D₂ : Scheme.{u}}
        {f₁ : C₁ ⟶ S₁} {f₂ : C₂ ⟶ S₂} {q₁ : D₁ ⟶ T₁} {q₂ : D₂ ⟶ T₂}
        {g : S₂ ⟶ S₁} {gC : C₂ ⟶ C₁} {h : T₂ ⟶ T₁} {hD : D₂ ⟶ D₁}
        (σ₁ : T₁ ≅ S₁) (σ₂ : T₂ ≅ S₂) (τ₁ : D₁ ≅ C₁) (τ₂ : D₂ ≅ C₂)
        (hf : PrestableFamily f₁)
        (sq : IsPullback gC f₂ f₁ g) (sq' : IsPullback hD q₂ q₁ h)
        (a₁ : IsPullback τ₁.hom q₁ f₁ σ₁.hom) (a₂ : IsPullback τ₂.hom q₂ f₂ σ₂.hom)
        (_ : σ₂.hom ≫ g = h ≫ σ₁.hom) (hc : τ₂.hom ≫ gC = hD ≫ τ₁.hom),
        paste b hf sq a₂ =
          (Scheme.Modules.pullbackCongr hc).app (ω f₁ hf) ≪≫ paste b hf a₁ sq') := by
  intro ω prestable Comparison ChartPullback paste
  let Normalized {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S}
      {gC : C' ⟶ C} (hf : PrestableFamily f) (sq : IsPullback gC f' f g)
      (b : (Scheme.Modules.pullback gC).obj (ω f hf) ≅ ω f' (prestable hf sq)) : Prop :=
    IsNormalizedDualizingLineComparison g gC sq hf (prestable hf sq) b
  have baseChangeChart {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S}
      {gC : C' ⟶ C} (hf : PrestableFamily f) (sq : IsPullback gC f' f g) (A : LCICurveChart f) :
      ∃ (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P),
        A.d = A'.d ∧ ChartPullback g gC A A' k l :=
    lciCurveChart_exists_baseChange sq A
  have normalizedComparison {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'}
      {g : S' ⟶ S} {gC : C' ⟶ C} (hf : PrestableFamily f) (sq : IsPullback gC f' f g) :
      ∃! b : (Scheme.Modules.pullback gC).obj (ω f hf) ≅ ω f' (prestable hf sq),
        Normalized hf sq b :=
    schemeNodalDualizingLine_normalizedComparison_existsUnique hf (prestable hf sq) sq
  have chartComparisonTransition {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'}
      {g : S' ⟶ S} {gC : C' ⟶ C} (hf : PrestableFamily f) (sq : IsPullback gC f' f g)
      (b : (Scheme.Modules.pullback gC).obj (ω f hf) ≅ ω f' (prestable hf sq))
      (A D : LCICurveChart f) (A' D' : LCICurveChart f')
      (kA : A'.W ⟶ A.W) (kD : D'.W ⟶ D.W) (hkA : kA ≫ A.e = A'.e ≫ gC)
      (hkD : kD ≫ D.e = D'.e ≫ gC)
      (r : D.W ⟶ A.W) (r' : D'.W ⟶ A'.W) [Etale r] [Etale r']
      (hr : r ≫ A.e = D.e) (hr' : r' ≫ A'.e = D'.e) (hk : r' ≫ kA = kD ≫ r) :
      letI := hf
      letI := prestable hf sq
      (Scheme.Modules.pullback r').mapIso
          (schemeNodalDualizingLine_chartComparison hf (prestable hf sq) b A A' kA hkA) ≪≫
          Transition[f', A', D', r', hr'] =
        (Scheme.Modules.pullbackComp r' kA).app Line[A] ≪≫
          (Scheme.Modules.pullbackCongr hk).app Line[A] ≪≫
          ((Scheme.Modules.pullbackComp kD r).app Line[A]).symm ≪≫
          (Scheme.Modules.pullback kD).mapIso Transition[f, A, D, r, hr] ≪≫
          schemeNodalDualizingLine_chartComparison hf (prestable hf sq) b D D' kD hkD :=
    schemeNodalDualizingLine_chartComparison_transition hf (prestable hf sq)
      b A D A' D' kA kD hkA hkD r r' hr hr' hk
  have identityNormalized {S C : Scheme.{u}} (f : C ⟶ S) (hf : PrestableFamily f) :
      Normalized hf (IsPullback.id_horiz f) ((Scheme.Modules.pullbackId C).app (ω f hf)) :=
    schemeNodalDualizingLine_pullbackId_normalized f hf
  have pasteNormalized {S C S' C' S'' C'' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'}
      {f'' : C'' ⟶ S''} {g : S' ⟶ S} {gC : C' ⟶ C} {h : S'' ⟶ S'} {hC : C'' ⟶ C'}
      (hf : PrestableFamily f) (sq : IsPullback gC f' f g) (sq' : IsPullback hC f'' f' h)
      (b₁ : (Scheme.Modules.pullback gC).obj (ω f hf) ≅ ω f' (prestable hf sq))
      (b₂ : (Scheme.Modules.pullback hC).obj (ω f' (prestable hf sq)) ≅
        ω f'' (prestable (prestable hf sq) sq')) (hb₁ : Normalized hf sq b₁)
      (hb₂ : Normalized (prestable hf sq) sq' b₂) :
      Normalized hf (sq'.paste_horiz sq)
        (((Scheme.Modules.pullbackComp hC gC).app (ω f hf)).symm ≪≫
          (Scheme.Modules.pullback hC).mapIso b₁ ≪≫ b₂) :=
    schemeNodalDualizingLine_paste_normalized hf (prestable hf sq) (prestable (prestable hf sq) sq')
      sq sq' b₁ b₂ hb₁ hb₂
  have E {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S} {gC : C' ⟶ C} {f' : C' ⟶ S'}
      (hf : PrestableFamily f) (sq : IsPullback gC f' f g) :=
    normalizedComparison hf sq
  let b : Comparison := fun hf sq => (E hf sq).exists.choose
  have hb {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S} {gC : C' ⟶ C} {f' : C' ⟶ S'}
      (hf : PrestableFamily f) (sq : IsPullback gC f' f g) := (E hf sq).exists.choose_spec
  have hpaste {S C S' C' S'' C'' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'}
      {f'' : C'' ⟶ S''} {g : S' ⟶ S} {gC : C' ⟶ C} {h : S'' ⟶ S'}
      {hC : C'' ⟶ C'} (hf : PrestableFamily f) (sq : IsPullback gC f' f g)
      (sq' : IsPullback hC f'' f' h) : b hf (sq'.paste_horiz sq) = paste b hf sq sq' :=
    (normalizedComparison hf (sq'.paste_horiz sq)).unique
      (hb hf (sq'.paste_horiz sq))
      (pasteNormalized hf sq sq' (b hf sq) (b (prestable hf sq) sq')
        (hb hf sq) (hb (prestable hf sq) sq'))
  have hcongr {S C S'' C'' : Scheme.{u}} {f : C ⟶ S} {f'' : C'' ⟶ S''}
      (hf : PrestableFamily f) {x x' : C'' ⟶ C} {y y' : S'' ⟶ S} (hx : x = x') (hy : y = y')
      (s₁ : IsPullback x f'' f y) (s₂ : IsPullback x' f'' f y') :
      b hf s₁ = (Scheme.Modules.pullbackCongr hx).app (ω f hf) ≪≫ b hf s₂ := by
    subst hx hy
    ext
    simp [Scheme.Modules.pullbackCongr]
  refine ⟨b, ⟨baseChangeChart, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro S C S' C' f f' g gC hf sq A A' k l hd hs
    exact (isNormalizedDualizingLineComparison_iff g gC sq hf (prestable hf sq) (b hf sq)).mp
      (hb hf sq) A A' k l hd hs.1 hs.2.1 hs.2.2
  · intro S C S' C' f f' g gC hf sq A D A' D' kA kD lA lD hA hD r r' _ _ hr hr' hk
    exact chartComparisonTransition hf sq (b hf sq)
      A D A' D' kA kD hA.1.w hD.1.w r r' hr hr' hk
  · intro S C f hf
    exact (normalizedComparison hf (IsPullback.id_horiz f)).unique
      (hb hf (IsPullback.id_horiz f)) (identityNormalized f hf)
  · intro S C S' C' S'' C'' f f' f'' g gC h hC hf sq sq' composite i identification
    refine ⟨hpaste hf sq sq', ?_⟩
    rw [← hpaste hf (IsPullback.of_hasPullback f (h ≫ g)) identification,
      hcongr hf composite.isoPullback_hom_fst (Category.id_comp _)
        (identification.paste_horiz (IsPullback.of_hasPullback f (h ≫ g))) composite,
      Iso.symm_self_id_assoc, hpaste hf sq sq']
  · intro S₁ C₁ S₂ C₂ T₁ D₁ T₂ D₂ f₁ f₂ q₁ q₂ g gC h hD σ₁ σ₂ τ₁ τ₂ hf sq sq' a₁ a₂ hσ hc
    rw [← hpaste hf sq a₂, ← hpaste hf a₁ sq']
    exact hcongr hf hc hσ (a₂.paste_horiz sq) (sq'.paste_horiz a₁)
  · intro b' hb'
    have key {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S} {gC : C' ⟶ C}
        {f' : C' ⟶ S'} (hf : PrestableFamily f) (sq : IsPullback gC f' f g) :
        b' hf sq = b hf sq :=
      (normalizedComparison hf sq).unique
        ((isNormalizedDualizingLineComparison_iff g gC sq hf (prestable hf sq) (b' hf sq)).mpr
          (fun A A' k l hd he hp hi => hb'.2.1 hf sq A A' k l hd ⟨he, hp, hi⟩))
        (hb hf sq)
    funext S C S' C' f g gC f' hf sq
    exact key hf sq

end HodgeAtoms
