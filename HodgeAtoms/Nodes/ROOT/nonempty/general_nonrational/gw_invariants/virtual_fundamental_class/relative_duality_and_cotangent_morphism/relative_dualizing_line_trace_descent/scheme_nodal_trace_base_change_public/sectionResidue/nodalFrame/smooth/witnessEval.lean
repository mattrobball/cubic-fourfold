module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.nodalFrame.smooth.wedgeEval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_tilde_tensor_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.sheaf_contraction_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_wedge_sections

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackExteriorPowerComparison)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On the restricted affine LCI chart `Y = Spec (A ⧸ I) ⟶ Spec A`, the witness section `x_line`
of the local determinant line maps to `eD(δ)` under the trivialization `τ` and to `d(t₀ mod I)`
under the canonical smooth-chart differential contraction `σ` from
`smooth_chart_differential_identification`. -/
theorem smoothChart_witness_eval
    {C S P : Scheme.{u}} {c : ℕ} (f : C ⟶ S) [PrestableFamily f] (p : P ⟶ S)
    (i : C ⟶ P) [IsClosedImmersion i] (hi : i ≫ p = f)
    (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ P) [IsOpenImmersion a]
    (j : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶
      f.smoothLocus.toScheme) [IsOpenImmersion j]
    (sq : IsPullback (j ≫ f.smoothLocus.ι) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (eI : (pullback a).obj i.ker.sheaf ≅ tilde (ModuleCat.of A
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    (eE : (pullback (j ≫ f.smoothLocus.ι)).obj
      ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (hord : IsOrderedConormalDeterminant i r a (j ≫ f.smoothLocus.ι) sq eI eE) (t₀ : A)
    (eD : (pullback (j ≫ f.smoothLocus.ι)).obj ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj
      ((pullback i).obj (relativeDifferentialSheaf p))) ≅ 𝟙_ _)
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
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let Y := Spec (CommRingCat.of B)
    let k := j ≫ f.smoothLocus.ι
    let q : Y ⟶ Spec A := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    letI : IsClosedImmersion q := hregY.1
    let hcommY : q ≫ (a ≫ p) = k ≫ f := by
      rw [← Category.assoc, ← sq.w, Category.assoc, hi]
    let chartY : LCICurveChart f :=
      { W := Y, e := k, etale := inferInstance, P := Spec A, p := a ≫ p, d := c + 1,
        positive := Nat.succ_pos c, smooth := hsmY, i := q, regular := hregY,
        comm := hcommY, conormalRank := hrankY }
    let E_Y : Y.Modules := (pullback q).obj (relativeDifferentialSheaf (a ≫ p))
    let detE_Y : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf (c + 1)).obj E_Y
    let detN_Y : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf c).obj q.conormal.obj
    let dualN_Y : Y.Modules := (ihom detN_Y).obj (𝟙_ Y.Modules)
    let LineY : Y.Modules := localDeterminantLine (a ≫ p) q (c + 1) hsmY (Nat.succ_pos c) hregY hrankY
    let t₀_iso : (pullback k).obj ((pullback i).obj (relativeDifferentialSheaf p)) ≅ E_Y :=
      restrictedAmbientDiffIso p sq
    let t₁_iso : (pullback k).obj i.conormal.obj ≅ q.conormal.obj := restrictedConormalIso sq
    let Φ_D : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj
          ((pullback i).obj (relativeDifferentialSheaf p))) ≅ detE_Y :=
      asIso ((pullbackExteriorPowerComparison k (c + 1)).app
          ((pullback i).obj (relativeDifferentialSheaf p))) ≪≫
        (SheafOfModules.exteriorPower Y.sheaf (c + 1)).mapIso t₀_iso
    let Φ_N : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅
        detN_Y :=
      asIso ((pullbackExteriorPowerComparison k c).app i.conormal.obj) ≪≫
        (SheafOfModules.exteriorPower Y.sheaf c).mapIso t₁_iso
    let eD' : detE_Y ≅ 𝟙_ Y.Modules := Φ_D.symm ≪≫ eD
    let eE' : detN_Y ≅ 𝟙_ Y.Modules := Φ_N.symm ≪≫ eE
    let eE'_dual : dualN_Y ≅ 𝟙_ Y.Modules :=
      (MonoidalClosed.internalHom.mapIso eE'.symm.op).app (𝟙_ Y.Modules) ≪≫
        (MonoidalClosed.unitNatIso.app (𝟙_ Y.Modules)).symm
    let lineEqY := localDeterminantLine_eq (a ≫ p) q (c + 1) hsmY (Nat.succ_pos c) hregY hrankY
    let τ : LineY ≅ 𝟙_ Y.Modules :=
      eqToIso lineEqY ≪≫ MonoidalCategory.tensorIso eD' eE'_dual ≪≫ MonoidalCategory.rightUnitor _
    let H := (SheafOfModules.exteriorPower P.sheaf (c + 1)).obj (relativeDifferentialSheaf p)
    let w := affineChartWedge p a (Fin.snoc r t₀ : Fin (c + 1) → A)
    let z := a.pullbackSectionsLE H (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge w
    let δ := ((pullbackComp q a).hom.app H ≫ (pullbackCongr sq.w).inv.app H ≫
      (pullbackComp k i).inv.app H ≫ (pullback k).map
        ((pullbackExteriorPowerComparison i (c + 1)).app (relativeDifferentialSheaf p))).app ⊤
        (q.pullbackSections ((pullback a).obj H) ⊤ z)
    let x_line : Γ(LineY, ⊤) :=
      (eqToIso lineEqY).inv.app ⊤
        (Scheme.Modules.tmulRight detE_Y (eE'_dual.inv.app ⊤ (1 : Γ(Y, ⊤))) (Φ_D.hom.app ⊤ δ))
    let Ω_Y : Y.Modules := (schemeDifferentialPair (k ≫ f)).1
    let ω₀ : Γ(Ω_Y, ⊤) :=
      (schemeDifferentialPair (k ≫ f)).2.d
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (Ideal.Quotient.mk I t₀))
    τ.hom.app ⊤ x_line = eD.hom.app ⊤ δ ∧
      ((smooth_chart_differential_identification f).choose chartY (fun y => (j y).2)).hom.app ⊤ x_line = ω₀ := by
  intro I B Y k q hcommY chartY E_Y detE_Y detN_Y dualN_Y LineY t₀_iso t₁_iso Φ_D Φ_N eD' eE' eE'_dual
    lineEqY τ H w z δ x_line Ω_Y ω₀
  let adj := Scheme.Modules.pullbackPushforwardAdjunction q
  let η := adj.unit.app (SheafOfModules.unit (Spec A).ringCatSheaf)
  let F_pair : (Spec A).Modules := (schemeDifferentialPair (a ≫ p)).1
  let E_pair : Y.Modules := (pullback q).obj F_pair
  let detE_pair : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf (c + 1)).obj E_pair
  set σY := (smooth_chart_differential_identification f).choose chartY (fun y => (j y).2)
  obtain ⟨a_Y, b_Y, _, w_Y, _, ha_Y, _, hb_Y, hw_Y, hσY_eq⟩ :=
    (smooth_chart_differential_identification f).choose_spec.1 chartY (fun y => (j y).2)
  dsimp only at σY a_Y b_Y w_Y ha_Y hb_Y hw_Y hσY_eq
  constructor
  · -- Evaluate `τ` on `x_line`.
    dsimp only [τ, x_line]
    simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hcancel_eq : (eqToIso lineEqY).hom.app ⊤
        ((eqToIso lineEqY).inv.app ⊤
          (Scheme.Modules.tmulRight detE_Y (eE'_dual.inv.app ⊤ (1 : Γ(Y, ⊤))) (Φ_D.hom.app ⊤ δ))) =
        Scheme.Modules.tmulRight detE_Y (eE'_dual.inv.app ⊤ (1 : Γ(Y, ⊤))) (Φ_D.hom.app ⊤ δ) :=
      congrArg (fun φ => φ.app ⊤
        (Scheme.Modules.tmulRight detE_Y (eE'_dual.inv.app ⊤ (1 : Γ(Y, ⊤))) (Φ_D.hom.app ⊤ δ)))
        (eqToIso lineEqY).inv_hom_id
    rw [hcancel_eq]
    erw [sheafTensorHom_app_tmulRight (Y := Y) ⊤ eD'.hom eE'_dual.hom
      (eE'_dual.inv.app ⊤ (1 : Γ(Y, ⊤))) (Φ_D.hom.app ⊤ δ)]
    have h1_dual : eE'_dual.hom.app ⊤ (eE'_dual.inv.app ⊤ (1 : Γ(Y, ⊤))) = (1 : Γ(Y, ⊤)) :=
      congrArg (fun φ => φ.app ⊤ (1 : Γ(Y, ⊤))) eE'_dual.inv_hom_id
    have h1_det : eD'.hom.app ⊤ (Φ_D.hom.app ⊤ δ) = eD.hom.app ⊤ δ := by
      dsimp only [eD']
      simp only [Iso.trans_hom, Iso.symm_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      exact congrArg (eD.hom.app ⊤) (congrArg (fun φ => φ.app ⊤ δ) Φ_D.hom_inv_id)
    rw [h1_dual, h1_det]
    erw [Scheme.Modules.rightUnitor_hom_app_tmulRight]
    exact one_smul (Γ(Y, ⊤)) (eD.hom.app ⊤ δ)
  · -- Evaluate `σY` on `x_line`.
    obtain ⟨sY, hsY_wedge, hsY_diff⟩ :=
      orderedConormal_image_eq_differential p i A r a k sq eI eE hord a_Y ha_Y
    have heE'_inv : eE'.inv.app ⊤ (1 : Γ(Y, ⊤)) =
        Scheme.Modules.exteriorPowerSections (M := (q.conormal.obj : Y.Modules)) ⊤ c
          (ModuleCat.exteriorPower.mk sY) := by
      dsimp only [eE']
      simp only [Iso.trans_inv, Iso.symm_inv, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      exact hsY_wedge
    let ξ₀ : Γ(E_pair, ⊤) :=
      q.pullbackSections F_pair ⊤
        ((schemeDifferentialPair (a ≫ p)).2.d ((Scheme.ΓSpecIso A).inv t₀))
    have hb_ξ₀ : b_Y.app ⊤ ξ₀ = ω₀ := by
      have hbq := hb_Y ⊤ ((Scheme.ΓSpecIso A).inv t₀)
      have hadj : b_Y.app ⊤ ξ₀ =
          ((adj.homEquiv F_pair Ω_Y b_Y).app ⊤)
            ((schemeDifferentialPair (a ≫ p)).2.d ((Scheme.ΓSpecIso A).inv t₀)) := by
        dsimp only [ξ₀]
        rw [Scheme.Hom.pullbackSections_apply]
        rfl
      rw [hadj, hbq]
      congr 1
      have hnat_spec := Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (Ideal.Quotient.mk I))
      exact (congrArg (fun φ => φ t₀) hnat_spec).symm
    have hw_clean : (𝟙 detN_Y ⊗ₘ b_Y) ≫ w_Y.hom =
        (((SheafOfModules.exteriorPower Y.sheaf c).map a_Y) ⊗ₘ
          ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app E_pair)) ≫
        SheafOfModules.exteriorPowerMul E_pair c 1 := by
      rw [eqToHom_refl, Category.comp_id] at hw_Y
      exact hw_Y
    have hw_sec := sheaf_wedge_equation_sections (Y := Y) (q.conormal.obj : Y.Modules) E_pair
      Ω_Y c a_Y b_Y w_Y.hom hw_clean ⊤ sY (fun _ => ξ₀)
    rw [exteriorPowerOneIso_hom_app_sections_mk, hb_ξ₀, ← heE'_inv] at hw_sec
    have happend : Fin.append (fun m : Fin c => (Scheme.Modules.Hom.app a_Y ⊤) (sY m)) (fun _ : Fin 1 => ξ₀) =
        (fun m : Fin (c + 1) =>
          q.pullbackSections F_pair ⊤
            ((schemeDifferentialPair (a ≫ p)).2.d
              ((Scheme.ΓSpecIso A).inv ((Fin.snoc r t₀ : Fin (c + 1) → A) m)))) := by
      funext m
      refine Fin.lastCases ?_ ?_ m
      · simp only [Fin.snoc_last]
        exact Fin.append_right _ _ (0 : Fin 1)
      · intro j0
        simp only [Fin.snoc_castSucc]
        have hleft := Fin.append_left (fun m : Fin c => (Scheme.Modules.Hom.app a_Y ⊤) (sY m))
          (fun _ : Fin 1 => ξ₀) j0
        exact hleft.trans (hsY_diff j0)
    have hΦ_δ : Φ_D.hom.app ⊤ δ =
        w_Y.hom.app ⊤ (Scheme.Modules.tmulRight detN_Y ω₀ (eE'.inv.app ⊤ (1 : Γ(Y, ⊤)))) :=
      (ambientWedge_transport_eq p i A r a k sq t₀).trans
        ((congrArg (fun fn => (Scheme.Modules.exteriorPowerSections (M := E_pair) ⊤ (c + 1))
          (ModuleCat.exteriorPower.mk fn)) happend.symm).trans hw_sec.symm)
    have hσ_app := congrArg (fun φ => φ.app ⊤ x_line) hσY_eq
    refine hσ_app.trans ?_
    dsimp only [x_line]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hcancel_eq : (eqToHom lineEqY).app ⊤
        ((eqToIso lineEqY).inv.app ⊤
          (Scheme.Modules.tmulRight detE_Y (eE'_dual.inv.app ⊤ (1 : Γ(Y, ⊤))) (Φ_D.hom.app ⊤ δ))) =
        Scheme.Modules.tmulRight detE_Y (eE'_dual.inv.app ⊤ (1 : Γ(Y, ⊤))) (Φ_D.hom.app ⊤ δ) :=
      congrArg (fun φ => φ.app ⊤
        (Scheme.Modules.tmulRight detE_Y (eE'_dual.inv.app ⊤ (1 : Γ(Y, ⊤))) (Φ_D.hom.app ⊤ δ)))
        (eqToIso lineEqY).inv_hom_id
    rw [hcancel_eq, hΦ_δ]
    have hcontr := sheaf_contraction_on_wedge (X := Y) detN_Y Ω_Y detE_pair w_Y ⊤
      (eE'.inv.app ⊤ (1 : Γ(Y, ⊤))) ω₀ (eE'_dual.inv.app ⊤ (1 : Γ(Y, ⊤)))
    erw [hcontr, dualEval_unitIso_one eE', Scheme.Modules.rightUnitor_hom_app_tmulRight, one_smul]

end HodgeAtoms
