module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.nodalFrame.smooth.restrictedChartData
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackId
  pullbackExteriorPowerComparison)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- Factoring the trivialized dualizing-line identification `(pullbackComp j ι) ≪≫ ℓ` through the
restricted-chart determinant comparison `ψ` and the trivialization `τ`. -/
theorem smoothChart_line_factor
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
    (eE : (pullback (j ≫ f.smoothLocus.ι)).obj
      ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    [hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj
      ((pullback i).obj (relativeDifferentialSheaf p))).IsQuasicoherent]
    (eD : (pullback (j ≫ f.smoothLocus.ι)).obj
      ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj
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
    let eLine := affineLocalDeterminantIdentification p i n hs (Nat.succ_pos c) hr rank
      k (𝟙_ Y.Modules) (𝟙_ Y.Modules) eD eE
    let ℓ : (pullback k).obj L ≅ tilde (ModuleCat.of B B) := (pullback k).mapIso αC ≪≫ eLine ≪≫
      MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm ≪≫
      MonoidalCategory.rightUnitor _ ≪≫ tildeSelf.symm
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
    let θ_k : (pullback k).obj (localDeterminantLine p i n hs (Nat.succ_pos c) hr rank) ≅ LineY :=
      affineLocalDeterminantIdentification p i n hs (Nat.succ_pos c) hr rank k detE_Y detN_Y
        Φ_D Φ_N ≪≫ (eqToIso lineEqY).symm
    let ψ : (pullback j).obj ((pullback f.smoothLocus.ι).obj L) ≅ LineY :=
      (pullbackComp j f.smoothLocus.ι).app L ≪≫ (pullback k).mapIso αC ≪≫ θ_k
    let eD' : detE_Y ≅ 𝟙_ Y.Modules := Φ_D.symm ≪≫ eD
    let eE' : detN_Y ≅ 𝟙_ Y.Modules := Φ_N.symm ≪≫ eE
    let eE'_dual : (ihom detN_Y).obj (𝟙_ Y.Modules) ≅ 𝟙_ Y.Modules :=
      (MonoidalClosed.internalHom.mapIso eE'.symm.op).app (𝟙_ Y.Modules) ≪≫
        (MonoidalClosed.unitNatIso.app (𝟙_ Y.Modules)).symm
    let τ : LineY ≅ 𝟙_ Y.Modules :=
      eqToIso lineEqY ≪≫ MonoidalCategory.tensorIso eD' eE'_dual ≪≫ MonoidalCategory.rightUnitor _
    (pullbackComp j f.smoothLocus.ι).app L ≪≫ ℓ = ψ ≪≫ τ ≪≫ tildeSelf.symm := by
  intro n L k I B Y q chart αC eLine ℓ E_Y detE_Y detN_Y Φ_D Φ_N lineEqY LineY θ_k ψ eD' eE'
    eE'_dual τ
  have heD_eq : eD = Φ_D ≪≫ eD' := by dsimp only [eD']; rw [Iso.self_symm_id_assoc]
  have heE_eq : eE = Φ_N ≪≫ eE' := by dsimp only [eE']; rw [Iso.self_symm_id_assoc]
  have heLine_eq : eLine =
      affineLocalDeterminantIdentification p i n hs (Nat.succ_pos c) hr rank k detE_Y detN_Y
        Φ_D Φ_N ≪≫
      MonoidalCategory.tensorIso eD'
        ((MonoidalClosed.internalHom.mapIso eE'.symm.op).app (𝟙_ Y.Modules)) := by
    dsimp only [eLine]
    rw [heD_eq, heE_eq]
    exact affineLocalDeterminantIdentification_congr p i n hs (Nat.succ_pos c) hr rank k
      detE_Y detN_Y (𝟙_ Y.Modules) (𝟙_ Y.Modules) Φ_D Φ_N eD' eE'
  have hstep_aux : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ : Y.Modules}
      (a0 : X₀ ≅ X₁ ⊗ X₂) (eq1 : X₅ ≅ X₁ ⊗ X₂)
      (b1 : X₁ ≅ X₃) (b2 : X₂ ≅ X₄) (b3 : X₄ ≅ 𝟙_ Y.Modules) (ru : X₃ ⊗ 𝟙_ Y.Modules ≅ X₃),
      (a0 ≪≫ MonoidalCategory.tensorIso b1 b2) ≪≫
        MonoidalCategory.tensorIso (Iso.refl X₃) b3 ≪≫ ru =
      (a0 ≪≫ eq1.symm) ≪≫ (eq1 ≪≫ MonoidalCategory.tensorIso b1 (b2 ≪≫ b3) ≪≫ ru) := by
    intro _ _ _ _ _ _ a0 eq1 b1 b2 b3 ru
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom,
      Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Category.comp_id]
  have hstep : eLine ≪≫
      MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm ≪≫
      MonoidalCategory.rightUnitor _ = θ_k ≪≫ τ := by
    rw [heLine_eq]
    exact hstep_aux _ (eqToIso lineEqY) eD' _ _ (MonoidalCategory.rightUnitor _)
  have hreassoc : ∀ {X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : Y.Modules}
      (a1 : X₁ ≅ X₂) (a2 : X₂ ≅ X₃) (a3 : X₃ ≅ X₄) (a4 : X₄ ≅ X₅) (a5 : X₅ ≅ X₆) (a6 : X₆ ≅ X₇)
      (b3 : X₃ ≅ X₈) (b4 : X₈ ≅ X₆),
      a3 ≪≫ a4 ≪≫ a5 = b3 ≪≫ b4 →
      a1 ≪≫ (a2 ≪≫ a3 ≪≫ a4 ≪≫ a5 ≪≫ a6) = (a1 ≪≫ a2 ≪≫ b3) ≪≫ b4 ≪≫ a6 := by
    intro _ _ _ _ _ _ _ _ a1 a2 a3 a4 a5 a6 b3 b4 h
    have h' : a3 ≪≫ (a4 ≪≫ a5) = b3 ≪≫ b4 := by simpa only [Iso.trans_assoc] using h
    rw [← Iso.trans_assoc a4 a5 a6, ← Iso.trans_assoc a3 (a4 ≪≫ a5) a6, h']
    simp only [Iso.trans_assoc]
  exact hreassoc ((pullbackComp j f.smoothLocus.ι).app L) ((pullback k).mapIso αC) eLine
    (MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm)
    (MonoidalCategory.rightUnitor _) tildeSelf.symm θ_k τ hstep

end HodgeAtoms
