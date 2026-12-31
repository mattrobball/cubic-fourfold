module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Hironaka.Scheme.Smooth.BlowUpSmooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import Hironaka.Scheme.BlowUp.Glue.Global
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_canonical_det_iso.fitting_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_canonical_det_iso.frame_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_canonical_det_iso.det_dual_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_canonical_det_iso.determinant_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_canonical_det_iso.dual_tensorPow_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_canonical_det_iso.ramification_blowup_pow
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_square

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

open HodgeAtoms

universe u

/-- For a scheme `X` smooth of relative dimension `d` over a perfect field `k` and a closed
subscheme `Z` smooth of relative dimension `d - r` over `k`, with `2 ≤ r ≤ d`, the tangent
determinant of the blowup along `Z` is the pullback of the tangent determinant of `X`
tensored with the dual of the `(r - 1)`st tensor power of the exceptional divisor line
bundle. -/
@[blueprint "blowup_canonical_det_iso"]
theorem blowupCanonicalDetIso
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (d r : ℕ)
    [SmoothOfRelativeDimension d f]
    (Z : X.IdealSheafData)
    [SmoothOfRelativeDimension (d - r) (Z.subschemeι ≫ f)]
    (_hr : 2 ≤ r) (hrd : r ≤ d) :
    let fBl := Z.blowUpπ ≫ f
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    letI : Z.blowUp.Over (Spec (.of k)) := ⟨fBl⟩
    letI : SmoothOfRelativeDimension d (X ↘ Spec (.of k)) :=
      inferInstanceAs (SmoothOfRelativeDimension d f)
    letI : SmoothOfRelativeDimension d (Z.blowUp ↘ Spec (.of k)) :=
      smoothOfRelativeDimension_blowUpπ_comp f d r Z hrd
    let D := Z.exceptionalDivisor
    let hD : D.IsEffectiveCartierIdeal :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible D).mpr
        (Scheme.IdealSheafData.blowUp.isInvertible_comap_π Z)
    let O_D :=
      «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        D hD
    let detBlow := tangentDeterminant (R := k) (X := Z.blowUp) d
    let detBase := tangentDeterminant (R := k) (X := X) d
    Nonempty (detBlow ≅
      TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback Z.blowUpπ).obj detBase)
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
          (TauCeti.tensorPow O_D (r - 1)))) := by
  classical
  intro fBl D hD O_D detBlow detBase
  letI : X.Over (Spec (.of k)) := ⟨f⟩
  letI : Z.blowUp.Over (Spec (.of k)) := ⟨Z.blowUpπ ≫ f⟩
  haveI : Z.blowUpπ.IsOver (Spec (.of k)) := ⟨rfl⟩
  letI : SmoothOfRelativeDimension d (X ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension d f)
  letI : SmoothOfRelativeDimension d (Z.blowUp ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_blowUpπ_comp f d r Z hrd
  letI : Smooth (X ↘ Spec (.of k)) :=
    SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  letI : Smooth (Z.blowUp ↘ Spec (.of k)) :=
    SmoothOfRelativeDimension.smooth d (Z.blowUp ↘ Spec (.of k))
  -- Finiteness instances for the cotangent map of the blowup.
  letI : Smooth f := SmoothOfRelativeDimension.smooth d f
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsProper Z.blowUpπ := Scheme.IdealSheafData.blowUp.isProper_π Z
  haveI : LocallyOfFiniteType Z.blowUpπ :=
    (inferInstance : IsProper Z.blowUpπ).toLocallyOfFiniteType
  haveI : (cokernel (TauCeti.AlgebraicGeometry.cotangentMap k Z.blowUpπ)).IsFiniteType :=
    TauCeti.AlgebraicGeometry.isFiniteType_cokernel_cotangentMap k Z.blowUpπ
  -- Data for the sheaf determinant lemma (C).
  let ΩX : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X d :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials k X d
  let ΩXb : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Z.blowUp d :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials k Z.blowUp d
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Z.blowUp d :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback Z.blowUpπ).obj ΩX
  let F : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Z.blowUp d := ΩXb
  have hE : E.obj.obj =
      (Scheme.Modules.pullback Z.blowUpπ).obj (Scheme.relativeDifferentials k X) := by
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj]
  have hF : F.obj.obj = Scheme.relativeDifferentials k Z.blowUp := by
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj]
  let u : E.obj.obj ⟶ F.obj.obj :=
    eqToHom hE ≫ TauCeti.AlgebraicGeometry.cotangentMap k Z.blowUpπ ≫ eqToHom hF.symm
  let J : Z.blowUp.IdealSheafData := Z.exceptionalDivisor ^ (r - 1)
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.blowUp :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
      (TauCeti.tensorPow O_D (r - 1))
  haveI hQ : (cokernel u).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_cokernel u
  haveI hFT : (cokernel u).IsFiniteType :=
    Scheme.Modules.isFiniteType_cokernel u
  let hfin : ∀ U : Z.blowUp.affineOpens,
      Module.Finite Γ(Z.blowUp, U) Γ(cokernel u, (U : Z.blowUp.Opens)) :=
    fun U => Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property
  have hram := ramificationIdealSheaf_blowUpπ_eq_exceptionalDivisor_pow f d r Z hrd
  let eCok : Limits.cokernel u ≅
      Limits.cokernel (TauCeti.AlgebraicGeometry.cotangentMap k Z.blowUpπ) :=
    Limits.cokernel.mapIso u (TauCeti.AlgebraicGeometry.cotangentMap k Z.blowUpπ)
      (eqToIso hE) (eqToIso hF) (by simp [u])
  have hfit_eq : Scheme.Modules.fittingIdeal (cokernel u) hfin 0 =
      Scheme.Modules.fittingIdeal
        (Limits.cokernel (TauCeti.AlgebraicGeometry.cotangentMap k Z.blowUpπ))
        (fun U => Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0 :=
    Scheme.Modules.fittingIdeal_congr hfin eCok 0
  have hfit : Scheme.Modules.fittingIdeal (cokernel u) hfin 0 = J := by
    rw [hfit_eq]
    rw [← TauCeti.AlgebraicGeometry.ramificationIdealSheaf_eq_fittingIdeal_cokernel k Z.blowUpπ]
    exact hram
  obtain ⟨hL⟩ := dual_tensorPow_effective_cartier_ideal Z.exceptionalDivisor hD (r - 1)
  obtain ⟨eC⟩ := determinant_obj_iso_tensorProduct_of_fittingIdeal_cokernel_eq
    (X := Z.blowUp) (d := d) E F u J L hL (M := cokernel u) (Iso.refl _) hfin hfit
  -- Determinant classes in the Picard group.
  let detE : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.blowUp :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant Z.blowUp d).obj E
  let detF : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.blowUp :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant Z.blowUp d).obj F
  let detΩX : TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant X d).obj ΩX
  let B : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.blowUp :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback Z.blowUpπ).obj detBase
  -- (C): [det E] = [L] * [det F].
  have hCcls : TauCeti.AlgebraicGeometry.LineBundleClass.mk detE =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk L *
        TauCeti.AlgebraicGeometry.LineBundleClass.mk detF := by
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct]
    exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z.blowUp).ι.mapIso eC⟩
  -- (iv): [det E] = [pullback (det Ω_X)].
  have hIV := determinant_pullback_iso Z.blowUpπ ΩX
  have hEcls : TauCeti.AlgebraicGeometry.LineBundleClass.mk detE =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback Z.blowUpπ).obj detΩX) := by
    obtain ⟨eIV⟩ := hIV
    exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z.blowUp).ι.mapIso eIV.symm⟩
  -- Tangents vs cotangents: [det Ω] = [det T]⁻¹.
  have hTanXdef : detBase =
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant X d).obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dual ΩX) := by
    obtain ⟨E, hT, hE⟩ := HodgeAtoms.exists_tangentDeterminant_eq k X d
    have hEeq : E = TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dual ΩX := by
      apply ObjectProperty.FullSubcategory.ext
      apply ObjectProperty.FullSubcategory.ext
      rw [hT, TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj,
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dual_obj,
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj,
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj,
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    dsimp only [detBase]
    rw [hE, hEeq]
  have hTanBdef : detBlow =
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant Z.blowUp d).obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dual F) := by
    obtain ⟨E, hT, hE⟩ := HodgeAtoms.exists_tangentDeterminant_eq k Z.blowUp d
    have hEeq : E = TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dual F := by
      apply ObjectProperty.FullSubcategory.ext
      apply ObjectProperty.FullSubcategory.ext
      rw [hT, TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj,
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dual_obj,
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj,
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj,
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    dsimp only [detBlow]
    rw [hE, hEeq]
  have hTanX : TauCeti.AlgebraicGeometry.LineBundleClass.mk detBase =
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk detΩX)⁻¹ := by
    obtain ⟨eD⟩ := determinant_dual_iso (X := X) ΩX
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk]
    have eTan := (eqToIso hTanXdef).trans eD.symm
    exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso eTan⟩
  have hTanB : TauCeti.AlgebraicGeometry.LineBundleClass.mk detBlow =
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk detF)⁻¹ := by
    obtain ⟨eD⟩ := determinant_dual_iso (X := Z.blowUp) F
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk]
    have eTan := (eqToIso hTanBdef).trans eD.symm
    exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z.blowUp).ι.mapIso eTan⟩
  -- Combine in the commutative group of line-bundle classes.
  have hBcls : TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback Z.blowUpπ).obj detΩX) =
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk B)⁻¹ := by
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
    have hTanX' : TauCeti.AlgebraicGeometry.LineBundleClass.mk detΩX =
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk detBase)⁻¹ := by
      rw [hTanX, inv_inv]
    rw [hTanX']
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_inv,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
  have hEq : (TauCeti.AlgebraicGeometry.LineBundleClass.mk B)⁻¹ =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk L *
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk detBlow)⁻¹ := by
    rw [hTanB, inv_inv, ← hBcls, ← hEcls, hCcls]
  have hAB : TauCeti.AlgebraicGeometry.LineBundleClass.mk detBlow =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk B *
        TauCeti.AlgebraicGeometry.LineBundleClass.mk L := by
    have hB_eq : TauCeti.AlgebraicGeometry.LineBundleClass.mk B =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk detBlow *
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)⁻¹ := by
      calc
        TauCeti.AlgebraicGeometry.LineBundleClass.mk B =
            ((TauCeti.AlgebraicGeometry.LineBundleClass.mk B)⁻¹)⁻¹ := (inv_inv _).symm
        _ = (TauCeti.AlgebraicGeometry.LineBundleClass.mk L *
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk detBlow)⁻¹)⁻¹ := by rw [hEq]
        _ = ((TauCeti.AlgebraicGeometry.LineBundleClass.mk detBlow)⁻¹)⁻¹ *
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)⁻¹ := mul_inv_rev _ _
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.mk detBlow *
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)⁻¹ := by rw [inv_inv]
    calc
      TauCeti.AlgebraicGeometry.LineBundleClass.mk detBlow =
          TauCeti.AlgebraicGeometry.LineBundleClass.mk detBlow * 1 := (mul_one _).symm
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.mk detBlow *
            ((TauCeti.AlgebraicGeometry.LineBundleClass.mk L)⁻¹ *
              TauCeti.AlgebraicGeometry.LineBundleClass.mk L) := by rw [inv_mul_cancel]
      _ = (TauCeti.AlgebraicGeometry.LineBundleClass.mk detBlow *
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)⁻¹) *
            TauCeti.AlgebraicGeometry.LineBundleClass.mk L := (mul_assoc _ _ _).symm
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.mk B *
            TauCeti.AlgebraicGeometry.LineBundleClass.mk L := by rw [← hB_eq]
  have hclass : TauCeti.AlgebraicGeometry.LineBundleClass.mk detBlow =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct B
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
            (TauCeti.tensorPow O_D (r - 1)))) := by
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct]
    exact hAB
  obtain ⟨eFinal⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp hclass
  exact ⟨ObjectProperty.isoMk _ eFinal⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
