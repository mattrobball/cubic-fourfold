module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.SmoothSingular.Integral
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Append
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Basic
import SymplecticGeometry.Topology.Algebra.Module.Alternating.TopDegree
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_path_perm_equiv
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_path_perm_sign
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_simplex_block_det
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_simplex_set_integral_sum

public section

open CategoryTheory MonoidalCategory

open scoped Manifold ContDiff Simplicial

namespace HodgeAtoms

/-- Matching-degree scalar shuffle integral: the weighted sum of the integrals of the
exterior product form over the product simplices lying over the lattice paths equals
the product of the integrals of the two factor forms. -/
@[blueprint "HodgeAtoms.integral_exteriorProduct_shuffle"]
theorem integral_exteriorProduct_shuffle
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (k l : ℕ)
    (phi : TauCeti.complexClosedForms I M k)
    (psi : TauCeti.complexClosedForms I M l)
    (om : TauCeti.complexClosedForms (I.prod I) (M × M) (k + l))
    (homw : (om : TauCeti.SmoothForm (I.prod I) (M × M) ℂ (k + l)) =
      TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
        (TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst
          (phi : TauCeti.SmoothForm I M ℂ k))
        (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd
          (psi : TauCeti.SmoothForm I M ℂ l)))
    (x : TauCeti.SmoothSimplex I M k)
    (y : TauCeti.SmoothSimplex I M l)
    (σ : {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val} →
      TauCeti.SmoothSimplex (I.prod I) (M × M) (k + l))
    (hσ : ∀ (r : {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val})
        (z : TauCeti.fullSimplex (k + l)),
      (x.extension (TauCeti.simplexMapAmbient r.val.1 z),
        y.extension (TauCeti.simplexMapAmbient r.val.2 z)) =
        (σ r).toContinuousMap z) :
    letI : Fintype {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val} := Fintype.ofFinite _;
    (∑ r : {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val},
        (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ) *
          (σ r).integral om.val.val)) =
      x.integral phi.val.val * y.integral psi.val.val := by
  classical
  letI : Fintype {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
      ∀ i, (y.1 i).val + (y.2 i).val = i.val} := Fintype.ofFinite _
  show (∑ r : {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val},
      (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ) *
        (σ r).integral om.val.val)) =
    x.integral phi.val.val * y.integral psi.val.val
  obtain ⟨eperm, heperm⟩ := shufflePath_perm_equiv (p := k) (q := l)
  -- The two factor integrands on standard bases, and their product.
  set Fx : EuclideanSpace ℝ (Fin k) → ℂ := fun u =>
    (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I x.extension
      (TauCeti.fullSimplex k) phi.val.val) u (fun i => EuclideanSpace.single i 1) with hFxdef
  set Fy : EuclideanSpace ℝ (Fin l) → ℂ := fun u =>
    (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
      (TauCeti.fullSimplex l) psi.val.val) u (fun i => EuclideanSpace.single i 1) with hFydef
  set F : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) → ℂ :=
    fun p => Fx p.1 * Fy p.2 with hFdef
  -- The wedge relation at the level of rough forms.
  have homR : om.val.val =
      TauCeti.RoughForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
        (TauCeti.mpullback (I.prod I) I Prod.fst phi.val.val)
        (TauCeti.mpullback (I.prod I) I Prod.snd psi.val.val) := by
    have h := congrArg Subtype.val homw
    simpa only [TauCeti.SmoothForm.coe_wedgeWith, TauCeti.SmoothForm.coe_mpullback] using h
  have hwedge : ∀ (f : Fin (k + l + 1) → Fin (k + 1)) (g : Fin (k + l + 1) → Fin (l + 1)),
      TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
        (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
          y.extension (TauCeti.simplexMapAmbient g t)))
        (TauCeti.fullSimplex (k + l)) om.val.val =
      TauCeti.RoughForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
        (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
          (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
            y.extension (TauCeti.simplexMapAmbient g t)))
          (TauCeti.fullSimplex (k + l))
          (TauCeti.mpullback (I.prod I) I Prod.fst phi.val.val))
        (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
          (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
            y.extension (TauCeti.simplexMapAmbient g t)))
          (TauCeti.fullSimplex (k + l))
          (TauCeti.mpullback (I.prod I) I Prod.snd psi.val.val)) := by
    intro f g
    rw [homR]
    exact TauCeti.mpullbackWithin_wedgeWith _ _ _ _ _
  -- Pullback factorization through the two ambient simplex maps.
  have hfactor : ∀ (f : Fin (k + l + 1) → Fin (k + 1)) (g : Fin (k + l + 1) → Fin (l + 1))
      (t : EuclideanSpace ℝ (Fin (k + l))) (ht : t ∈ TauCeti.fullSimplex (k + l)),
      (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
          (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
            y.extension (TauCeti.simplexMapAmbient g t)))
          (TauCeti.fullSimplex (k + l))
          (TauCeti.mpullback (I.prod I) I Prod.fst phi.val.val)) t =
        ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I x.extension
            (TauCeti.fullSimplex k) phi.val.val
            (TauCeti.simplexMapAmbient f t)).compContinuousLinearMap
            (TauCeti.simplexMapAmbient f).contLinear) ∧
      (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
          (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
            y.extension (TauCeti.simplexMapAmbient g t)))
          (TauCeti.fullSimplex (k + l))
          (TauCeti.mpullback (I.prod I) I Prod.snd psi.val.val)) t =
        ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
            (TauCeti.fullSimplex l) psi.val.val
            (TauCeti.simplexMapAmbient g t)).compContinuousLinearMap
            (TauCeti.simplexMapAmbient g).contLinear) := by
    intro f g t ht
    have hSAf : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (TauCeti.simplexMapAmbient f)
        (TauCeti.fullSimplex (k + l)) t := by
      rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
      exact ((TauCeti.simplexMapAmbient f).differentiable t).differentiableWithinAt
    have hSAg : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin l)) (TauCeti.simplexMapAmbient g)
        (TauCeti.fullSimplex (k + l)) t := by
      rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
      exact ((TauCeti.simplexMapAmbient g).differentiable t).differentiableWithinAt
    have hExtx : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I x.extension
        (TauCeti.fullSimplex k) (TauCeti.simplexMapAmbient f t) :=
      (x.contMDiffOn_extension _ (TauCeti.mapsTo_simplexMapAmbient f ht)).mdifferentiableWithinAt
        (by simp)
    have hExty : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
        (TauCeti.fullSimplex l) (TauCeti.simplexMapAmbient g t) :=
      (y.contMDiffOn_extension _ (TauCeti.mapsTo_simplexMapAmbient g ht)).mdifferentiableWithinAt
        (by simp)
    have hcomp1 : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) I
        (fun t => x.extension (TauCeti.simplexMapAmbient f t))
        (TauCeti.fullSimplex (k + l)) t :=
      MDifferentiableWithinAt.comp t hExtx hSAf
        (fun s hs => TauCeti.mapsTo_simplexMapAmbient f hs)
    have hcomp2 : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) I
        (fun t => y.extension (TauCeti.simplexMapAmbient g t))
        (TauCeti.fullSimplex (k + l)) t :=
      MDifferentiableWithinAt.comp t hExty hSAg
        (fun s hs => TauCeti.mapsTo_simplexMapAmbient g hs)
    have hPdiff : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
        (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
          y.extension (TauCeti.simplexMapAmbient g t)))
        (TauCeti.fullSimplex (k + l)) t :=
      hcomp1.prodMk hcomp2
    have hfst : MDifferentiableWithinAt (I.prod I) I Prod.fst Set.univ
        (x.extension (TauCeti.simplexMapAmbient f t),
          y.extension (TauCeti.simplexMapAmbient g t)) :=
      (contMDiffWithinAt_fst (n := ∞)).mdifferentiableWithinAt (by simp)
    have hsnd : MDifferentiableWithinAt (I.prod I) I Prod.snd Set.univ
        (x.extension (TauCeti.simplexMapAmbient f t),
          y.extension (TauCeti.simplexMapAmbient g t)) :=
      (contMDiffWithinAt_snd (n := ∞)).mdifferentiableWithinAt (by simp)
    have hcompA : (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) I
          (fun t => x.extension (TauCeti.simplexMapAmbient f t))
          (TauCeti.fullSimplex (k + l)) phi.val.val) t =
        (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
          (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
            y.extension (TauCeti.simplexMapAmbient g t)))
          (TauCeti.fullSimplex (k + l))
          (TauCeti.mpullback (I.prod I) I Prod.fst phi.val.val)) t := by
      have h := TauCeti.mpullbackWithin_comp_at hPdiff hfst
        (Set.mapsTo_univ _ _) ((TauCeti.uniqueDiffOn_fullSimplex (k + l) t ht).uniqueMDiffWithinAt)
        phi.val.val
      rw [TauCeti.mpullbackWithin_univ] at h
      exact h
    have hcompB : (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) I
          (fun t => y.extension (TauCeti.simplexMapAmbient g t))
          (TauCeti.fullSimplex (k + l)) psi.val.val) t =
        (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
          (fun t => (x.extension (TauCeti.simplexMapAmbient f t),
            y.extension (TauCeti.simplexMapAmbient g t)))
          (TauCeti.fullSimplex (k + l))
          (TauCeti.mpullback (I.prod I) I Prod.snd psi.val.val)) t := by
      have h := TauCeti.mpullbackWithin_comp_at hPdiff hsnd
        (Set.mapsTo_univ _ _) ((TauCeti.uniqueDiffOn_fullSimplex (k + l) t ht).uniqueMDiffWithinAt)
        psi.val.val
      rw [TauCeti.mpullbackWithin_univ] at h
      exact h
    have hSA1 : (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) I
          (fun t => x.extension (TauCeti.simplexMapAmbient f t))
          (TauCeti.fullSimplex (k + l)) phi.val.val) t =
        ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I x.extension
            (TauCeti.fullSimplex k) phi.val.val
            (TauCeti.simplexMapAmbient f t)).compContinuousLinearMap
            (TauCeti.simplexMapAmbient f).contLinear) :=
      TauCeti.mpullbackWithin_comp_simplexMapAmbient f ht hExtx phi.val.val
    have hSA2 : (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) I
          (fun t => y.extension (TauCeti.simplexMapAmbient g t))
          (TauCeti.fullSimplex (k + l)) psi.val.val) t =
        ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
            (TauCeti.fullSimplex l) psi.val.val
            (TauCeti.simplexMapAmbient g t)).compContinuousLinearMap
            (TauCeti.simplexMapAmbient g).contLinear) :=
      TauCeti.mpullbackWithin_comp_simplexMapAmbient g ht hExty psi.val.val
    exact ⟨hcompA.symm.trans hSA1, hcompB.symm.trans hSA2⟩
  -- One path: the weighted integral is the unsigned integral of `F` composed with the
  -- pair of ambient simplex maps.
  have hpath : ∀ r : {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val},
      (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ) *
        (σ r).integral om.val.val) =
      ∫ z in TauCeti.fullSimplex (k + l),
        F (TauCeti.simplexMapAmbient r.val.1 z, TauCeti.simplexMapAmbient r.val.2 z) := by
    intro r
    set τ := (eperm r).val with hτdef
    have hτA : StrictMono (τ.symm ∘ Fin.castAdd l) := (eperm r).property.1
    have hτB : StrictMono (τ.symm ∘ Fin.natAdd k) := (eperm r).property.2
    obtain ⟨L, hpairL, hdetL⟩ := shuffleSimplex_block_det r τ
      (fun i j => (heperm r i).1 j) (fun i j => (heperm r i).2 j)
    have hwsign : ((Equiv.Perm.sign τ : ℤˣ) : ℤ) =
        (-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) :=
      shufflePath_perm_sign r τ hτA hτB (fun i => heperm r i)
    have hdetC : ((LinearMap.det L.toLinearMap : ℝ) : ℂ) =
        (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ)) := by
      simp [hdetL, hwsign]
    -- The block split and its two components.
    set Bsplit : EuclideanSpace ℝ (Fin (k + l)) ≃ₗ[ℝ]
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).toLinearEquiv.trans
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin k) (κ := Fin l)).toLinearEquiv with hBsplitdef
    have hpair : ∀ z : EuclideanSpace ℝ (Fin (k + l)), Bsplit (L z) =
        (TauCeti.simplexMapAmbient r.val.1 z, TauCeti.simplexMapAmbient r.val.2 z) := by
      intro z
      have h := hpairL z
      simpa [hBsplitdef] using h
    set B1 : EuclideanSpace ℝ (Fin (k + l)) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
      (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin l))).comp
        Bsplit.toLinearMap with hB1def
    set B2 : EuclideanSpace ℝ (Fin (k + l)) →ₗ[ℝ] EuclideanSpace ℝ (Fin l) :=
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin l))).comp
        Bsplit.toLinearMap with hB2def
    set Lclm : EuclideanSpace ℝ (Fin (k + l)) →L[ℝ] EuclideanSpace ℝ (Fin (k + l)) :=
      LinearMap.toContinuousLinearMap L.toLinearMap with hLclmdef
    set B1clm : EuclideanSpace ℝ (Fin (k + l)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      LinearMap.toContinuousLinearMap B1 with hB1clmdef
    set B2clm : EuclideanSpace ℝ (Fin (k + l)) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
      LinearMap.toContinuousLinearMap B2 with hB2clmdef
    have hB1clm_apply : ∀ v, B1clm v = B1 v := fun v => by simp [hB1clmdef]
    have hB2clm_apply : ∀ v, B2clm v = B2 v := fun v => by simp [hB2clmdef]
    have hLclm_apply : ∀ v, Lclm v = L v := fun v => by simp [hLclmdef]
    have hSAf : (TauCeti.simplexMapAmbient r.val.1).contLinear = B1clm.comp Lclm := by
      ext v
      have hv := ContinuousAffineMap.contLinear_apply_vsub
        (TauCeti.simplexMapAmbient r.val.1) v 0
      have h1 : TauCeti.simplexMapAmbient r.val.1 v = B1 (L v) := by
        simpa [hB1def] using (congrArg Prod.fst (hpair v)).symm
      have h0 : TauCeti.simplexMapAmbient r.val.1
          (0 : EuclideanSpace ℝ (Fin (k + l))) = 0 := by
        simpa [hB1def] using (congrArg Prod.fst (hpair 0)).symm
      simp only [vsub_eq_sub, h1, h0, sub_zero] at hv
      rw [hv]
      simp [ContinuousLinearMap.comp_apply, hB1clm_apply, hLclm_apply]
    have hSAg : (TauCeti.simplexMapAmbient r.val.2).contLinear = B2clm.comp Lclm := by
      ext v
      have hv := ContinuousAffineMap.contLinear_apply_vsub
        (TauCeti.simplexMapAmbient r.val.2) v 0
      have h1 : TauCeti.simplexMapAmbient r.val.2 v = B2 (L v) := by
        simpa [hB2def] using (congrArg Prod.snd (hpair v)).symm
      have h0 : TauCeti.simplexMapAmbient r.val.2
          (0 : EuclideanSpace ℝ (Fin (k + l))) = 0 := by
        simpa [hB2def] using (congrArg Prod.snd (hpair 0)).symm
      simp only [vsub_eq_sub, h1, h0, sub_zero] at hv
      rw [hv]
      simp [ContinuousLinearMap.comp_apply, hB2clm_apply, hLclm_apply]
    -- Components of the block split on the standard basis.
    have hB1comp : ∀ (w : EuclideanSpace ℝ (Fin (k + l))) (j : Fin k),
        B1 w j = w (Fin.castAdd l j) := by
      intro w j
      simp [hB1def, hBsplitdef]
    have hB2comp : ∀ (w : EuclideanSpace ℝ (Fin (k + l))) (j : Fin l),
        B2 w j = w (Fin.natAdd k j) := by
      intro w j
      simp [hB2def, hBsplitdef]
    have hb1cast : ∀ i : Fin k,
        B1 (EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ)) =
          EuclideanSpace.single i 1 := by
      intro i
      ext j
      rw [hB1comp]
      by_cases h : j = i
      · subst h
        simp
      · have hne : Fin.castAdd l j ≠ Fin.castAdd l i := by
          intro hh
          apply h
          have hv := congrArg Fin.val hh
          simp only [Fin.val_castAdd] at hv
          exact Fin.ext hv
        simp [hne, h]
    have hb2nat : ∀ j : Fin l,
        B2 (EuclideanSpace.single (Fin.natAdd k j) (1 : ℝ)) =
          EuclideanSpace.single j 1 := by
      intro j
      ext j'
      rw [hB2comp]
      by_cases h : j' = j
      · subst h
        simp
      · have hne : Fin.natAdd k j' ≠ Fin.natAdd k j := by
          intro hh
          apply h
          have hv := congrArg Fin.val hh
          simp only [Fin.val_natAdd] at hv
          exact Fin.ext (by omega)
        simp [hne, h]
    have hb2cast : ∀ i : Fin k,
        B2 (EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ)) = 0 := by
      intro i
      ext j
      rw [hB2comp]
      have hne : Fin.natAdd k j ≠ Fin.castAdd l i := by
        intro hh
        have hv := congrArg Fin.val hh
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        have hj := j.isLt
        have hi := i.isLt
        omega
      simp [hne]
    -- The two factor pullbacks rewritten through `L`.
    have hA1 : ∀ t ∈ TauCeti.fullSimplex (k + l),
        (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
            (fun t => (x.extension (TauCeti.simplexMapAmbient r.val.1 t),
              y.extension (TauCeti.simplexMapAmbient r.val.2 t)))
            (TauCeti.fullSimplex (k + l))
            (TauCeti.mpullback (I.prod I) I Prod.fst phi.val.val)) t =
          (((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I x.extension
              (TauCeti.fullSimplex k) phi.val.val
              (TauCeti.simplexMapAmbient r.val.1 t)).compContinuousLinearMap
              B1clm).compContinuousLinearMap Lclm) := by
      intro t ht
      rw [(hfactor r.val.1 r.val.2 t ht).1, hSAf]
      ext v
      rfl
    have hA2 : ∀ t ∈ TauCeti.fullSimplex (k + l),
        (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
            (fun t => (x.extension (TauCeti.simplexMapAmbient r.val.1 t),
              y.extension (TauCeti.simplexMapAmbient r.val.2 t)))
            (TauCeti.fullSimplex (k + l))
            (TauCeti.mpullback (I.prod I) I Prod.snd psi.val.val)) t =
          (((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
              (TauCeti.fullSimplex l) psi.val.val
              (TauCeti.simplexMapAmbient r.val.2 t)).compContinuousLinearMap
              B2clm).compContinuousLinearMap Lclm) := by
      intro t ht
      rw [(hfactor r.val.1 r.val.2 t ht).2, hSAg]
      ext v
      rfl
    -- The standard basis tuple is the append of its two blocks.
    have hstd : (fun i : Fin (k + l) => EuclideanSpace.single i (1 : ℝ)) =
        Fin.append (fun i : Fin k => EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ))
          (fun j : Fin l => EuclideanSpace.single (Fin.natAdd k j) (1 : ℝ)) := by
      funext t
      refine Fin.addCases (motive := fun t : Fin (k + l) =>
        EuclideanSpace.single t (1 : ℝ) =
          Fin.append (fun i : Fin k => EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ))
            (fun j : Fin l => EuclideanSpace.single (Fin.natAdd k j) (1 : ℝ)) t) ?_ ?_ t
      · intro i
        simp
      · intro j
        simp
    -- The pointwise integrand on one path.
    have hpt : ∀ t ∈ TauCeti.fullSimplex (k + l),
        (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + l))) (I.prod I)
            (fun t => (x.extension (TauCeti.simplexMapAmbient r.val.1 t),
              y.extension (TauCeti.simplexMapAmbient r.val.2 t)))
            (TauCeti.fullSimplex (k + l)) om.val.val) t
            (fun i => EuclideanSpace.single i 1) =
          (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ)) *
            (Fx (TauCeti.simplexMapAmbient r.val.1 t) *
              Fy (TauCeti.simplexMapAmbient r.val.2 t)) := by
      intro t ht
      have hψ : ∀ (yy : Fin l → EuclideanSpace ℝ (Fin (k + l))) (i : Fin k) (j : Fin l),
          (((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
              (TauCeti.fullSimplex l) psi.val.val
              (TauCeti.simplexMapAmbient r.val.2 t)).compContinuousLinearMap B2clm)
            (Function.update yy j (EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ)))) = 0 := by
        intro yy i j
        have hup : (B2clm ∘ Function.update yy j
              (EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ))) =
            Function.update (fun s => B2 (yy s)) j 0 := by
          funext s
          by_cases hs : s = j
          · subst hs
            simp [Function.comp_apply, Function.update_self, hB2clm_apply, hb2cast i]
          · simp [Function.comp_apply, hs, hB2clm_apply]
        calc (((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
                (TauCeti.fullSimplex l) psi.val.val
                (TauCeti.simplexMapAmbient r.val.2 t)).compContinuousLinearMap B2clm)
              (Function.update yy j (EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ))))
            = (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
                (TauCeti.fullSimplex l) psi.val.val
                (TauCeti.simplexMapAmbient r.val.2 t))
              (B2clm ∘ Function.update yy j
                (EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ))) :=
            ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _
          _ = (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
                (TauCeti.fullSimplex l) psi.val.val
                (TauCeti.simplexMapAmbient r.val.2 t))
              (Function.update (fun s => B2 (yy s)) j 0) :=
            congrArg _ hup
          _ = 0 := ContinuousAlternatingMap.map_update_zero _ _ j
      have hÃ1a : (((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I x.extension
              (TauCeti.fullSimplex k) phi.val.val
              (TauCeti.simplexMapAmbient r.val.1 t)).compContinuousLinearMap B1clm)
            (fun i : Fin k => EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ))) =
          Fx (TauCeti.simplexMapAmbient r.val.1 t) := by
        have hfun : (B1clm ∘ (fun i : Fin k =>
              EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ))) =
            (fun i : Fin k => EuclideanSpace.single i (1 : ℝ)) := by
          funext i
          simp [Function.comp_apply, hB1clm_apply, hb1cast i]
        calc (((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I x.extension
                (TauCeti.fullSimplex k) phi.val.val
                (TauCeti.simplexMapAmbient r.val.1 t)).compContinuousLinearMap B1clm)
              (fun i : Fin k => EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ)))
            = (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I x.extension
                (TauCeti.fullSimplex k) phi.val.val
                (TauCeti.simplexMapAmbient r.val.1 t))
              (B1clm ∘ (fun i : Fin k =>
                EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ))) :=
            ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _
          _ = (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I x.extension
                (TauCeti.fullSimplex k) phi.val.val
                (TauCeti.simplexMapAmbient r.val.1 t))
              (fun i : Fin k => EuclideanSpace.single i (1 : ℝ)) :=
            congrArg _ hfun
          _ = Fx (TauCeti.simplexMapAmbient r.val.1 t) := rfl
      have hÃ2b : (((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
              (TauCeti.fullSimplex l) psi.val.val
              (TauCeti.simplexMapAmbient r.val.2 t)).compContinuousLinearMap B2clm)
            (fun j : Fin l => EuclideanSpace.single (Fin.natAdd k j) (1 : ℝ))) =
          Fy (TauCeti.simplexMapAmbient r.val.2 t) := by
        have hfun : (B2clm ∘ (fun j : Fin l =>
              EuclideanSpace.single (Fin.natAdd k j) (1 : ℝ))) =
            (fun j : Fin l => EuclideanSpace.single j (1 : ℝ)) := by
          funext j
          simp [Function.comp_apply, hB2clm_apply, hb2nat j]
        calc (((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
                (TauCeti.fullSimplex l) psi.val.val
                (TauCeti.simplexMapAmbient r.val.2 t)).compContinuousLinearMap B2clm)
              (fun j : Fin l => EuclideanSpace.single (Fin.natAdd k j) (1 : ℝ)))
            = (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
                (TauCeti.fullSimplex l) psi.val.val
                (TauCeti.simplexMapAmbient r.val.2 t))
              (B2clm ∘ (fun j : Fin l =>
                EuclideanSpace.single (Fin.natAdd k j) (1 : ℝ))) :=
            ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _
          _ = (TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
                (TauCeti.fullSimplex l) psi.val.val
                (TauCeti.simplexMapAmbient r.val.2 t))
              (fun j : Fin l => EuclideanSpace.single j (1 : ℝ)) :=
            congrArg _ hfun
          _ = Fy (TauCeti.simplexMapAmbient r.val.2 t) := rfl
      have hdet' : LinearMap.det Lclm.toLinearMap = LinearMap.det L.toLinearMap := by
        simp [hLclmdef]
      have hwedge_t := congrFun (hwedge r.val.1 r.val.2) t
      rw [hwedge_t, TauCeti.RoughForm.wedgeWith_apply', hA1 t ht, hA2 t ht]
      trans ((ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
          (ContinuousLinearMap.mul ℝ ℂ).continuous₂
          ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I x.extension
              (TauCeti.fullSimplex k) phi.val.val
              (TauCeti.simplexMapAmbient r.val.1 t)).compContinuousLinearMap B1clm)
          ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
              (TauCeti.fullSimplex l) psi.val.val
              (TauCeti.simplexMapAmbient r.val.2 t)).compContinuousLinearMap
            B2clm)).compContinuousLinearMap Lclm) (fun i => EuclideanSpace.single i 1)
      · exact DFunLike.congr_fun (ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap
          (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ).continuous₂
          ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I x.extension
              (TauCeti.fullSimplex k) phi.val.val
              (TauCeti.simplexMapAmbient r.val.1 t)).compContinuousLinearMap B1clm)
          ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
              (TauCeti.fullSimplex l) psi.val.val
              (TauCeti.simplexMapAmbient r.val.2 t)).compContinuousLinearMap
            B2clm) Lclm).symm _
      · trans ((LinearMap.det Lclm.toLinearMap) •
          (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
            (ContinuousLinearMap.mul ℝ ℂ).continuous₂
            ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I x.extension
                (TauCeti.fullSimplex k) phi.val.val
                (TauCeti.simplexMapAmbient r.val.1 t)).compContinuousLinearMap B1clm)
            ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
                (TauCeti.fullSimplex l) psi.val.val
                (TauCeti.simplexMapAmbient r.val.2 t)).compContinuousLinearMap
              B2clm))) (fun i => EuclideanSpace.single i 1)
        · exact DFunLike.congr_fun (ContinuousAlternatingMap.compContinuousLinearMap_eq_det_smul
            (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
              (ContinuousLinearMap.mul ℝ ℂ).continuous₂
              ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I x.extension
                  (TauCeti.fullSimplex k) phi.val.val
                  (TauCeti.simplexMapAmbient r.val.1 t)).compContinuousLinearMap B1clm)
              ((TauCeti.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin l)) I y.extension
                  (TauCeti.fullSimplex l) psi.val.val
                  (TauCeti.simplexMapAmbient r.val.2 t)).compContinuousLinearMap
                B2clm))
            (EuclideanSpace.basisFun (Fin (k + l)) ℝ).toBasis Lclm) _
        · rw [hdet', smul_apply, hstd,
            ContinuousAlternatingMap.pairedWedge_apply_append_of_forall _ _ _ _ _ _ hψ,
            hÃ1a, hÃ2b]
          show (LinearMap.det L.toLinearMap) •
              (Fx (TauCeti.simplexMapAmbient r.val.1 t) *
                Fy (TauCeti.simplexMapAmbient r.val.2 t)) =
            (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ)) *
              (Fx (TauCeti.simplexMapAmbient r.val.1 t) *
                Fy (TauCeti.simplexMapAmbient r.val.2 t))
          rw [Complex.real_smul, hdetC]
    have hInt : (σ r).integral om.val.val =
        ∫ t in TauCeti.fullSimplex (k + l),
          (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ)) *
            (Fx (TauCeti.simplexMapAmbient r.val.1 t) *
              Fy (TauCeti.simplexMapAmbient r.val.2 t)) := by
      rw [(σ r).integral_eq_setIntegral_mpullbackWithin om.val.val
        (g := fun t => (x.extension (TauCeti.simplexMapAmbient r.val.1 t),
          y.extension (TauCeti.simplexMapAmbient r.val.2 t))) (fun z => hσ r z)]
      exact MeasureTheory.setIntegral_congr_fun
        (TauCeti.isClosed_fullSimplex (k + l)).measurableSet (fun t ht => hpt t ht)
    have hwz2 : (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ)) *
        (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ)) = 1 := by
      have hwz : (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ)) = (1 : ℂ) ∨
          (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ)) = -1 := by
        have hcast : (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ)) =
            (-1 : ℂ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) := by simp
        rw [hcast]
        exact neg_one_pow_eq_or _ _
      rcases hwz with h | h <;> rw [h] <;> norm_num
    calc (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ)) *
          (σ r).integral om.val.val
        = ∫ t in TauCeti.fullSimplex (k + l),
            (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ)) *
              (((( -1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ)) *
                F (TauCeti.simplexMapAmbient r.val.1 t,
                  TauCeti.simplexMapAmbient r.val.2 t)) := by
          rw [hInt, ← MeasureTheory.integral_const_mul]
      _ = ∫ t in TauCeti.fullSimplex (k + l),
            F (TauCeti.simplexMapAmbient r.val.1 t,
              TauCeti.simplexMapAmbient r.val.2 t) := by
          apply MeasureTheory.setIntegral_congr_fun
            (TauCeti.isClosed_fullSimplex (k + l)).measurableSet
          intro t _
          dsimp only
          rw [← mul_assoc, hwz2, one_mul]
  -- Integrability of the factors and their product.
  have hphi0 : TauCeti.IsSmoothForm I 0 phi.val.val :=
    (TauCeti.SmoothForm.isSmoothForm phi.val).of_le (by simp)
  have hpsi0 : TauCeti.IsSmoothForm I 0 psi.val.val :=
    (TauCeti.SmoothForm.isSmoothForm psi.val).of_le (by simp)
  have hFxint : MeasureTheory.IntegrableOn Fx (TauCeti.fullSimplex k)
      MeasureTheory.volume :=
    x.integrableOn_mpullbackWithin (g := x.extension) hphi0
      (fun z => TauCeti.SmoothSimplex.extension_coe x z)
  have hFyint : MeasureTheory.IntegrableOn Fy (TauCeti.fullSimplex l)
      MeasureTheory.volume :=
    y.integrableOn_mpullbackWithin (g := y.extension) hpsi0
      (fun z => TauCeti.SmoothSimplex.extension_coe y z)
  have hFint : MeasureTheory.IntegrableOn F
      (TauCeti.fullSimplex k ×ˢ TauCeti.fullSimplex l) MeasureTheory.volume := by
    have hFxint' : MeasureTheory.Integrable Fx
        (MeasureTheory.volume.restrict (TauCeti.fullSimplex k)) := hFxint
    have hFyint' : MeasureTheory.Integrable Fy
        (MeasureTheory.volume.restrict (TauCeti.fullSimplex l)) := hFyint
    have h := hFxint'.mul_prod hFyint'
    rw [MeasureTheory.Measure.prod_restrict] at h
    exact h
  have hxeq : (∫ u in TauCeti.fullSimplex k, Fx u) = x.integral phi.val.val := by
    rw [x.integral_eq_setIntegral_mpullbackWithin phi.val.val (g := x.extension)
      (fun z => TauCeti.SmoothSimplex.extension_coe x z)]
  have hyeq : (∫ u in TauCeti.fullSimplex l, Fy u) = y.integral psi.val.val := by
    rw [y.integral_eq_setIntegral_mpullbackWithin psi.val.val (g := y.extension)
      (fun z => TauCeti.SmoothSimplex.extension_coe y z)]
  have hprod : (∫ y in TauCeti.fullSimplex k ×ˢ TauCeti.fullSimplex l, F y) =
      x.integral phi.val.val * y.integral psi.val.val := by
    have hmeas : (MeasureTheory.volume.restrict
        (TauCeti.fullSimplex k ×ˢ TauCeti.fullSimplex l) :
        MeasureTheory.Measure (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))) =
        (MeasureTheory.volume.restrict (TauCeti.fullSimplex k)).prod
          (MeasureTheory.volume.restrict (TauCeti.fullSimplex l)) := by
      rw [MeasureTheory.Measure.prod_restrict]
      rfl
    rw [hmeas]
    simp only [hFdef]
    rw [MeasureTheory.integral_prod_mul, hxeq, hyeq]
  calc (∑ r : {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val},
        (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ) *
          (σ r).integral om.val.val))
      = ∑ r : {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val},
        ∫ z in TauCeti.fullSimplex (k + l),
          F (TauCeti.simplexMapAmbient r.val.1 z,
            TauCeti.simplexMapAmbient r.val.2 z) :=
      Finset.sum_congr rfl (fun r _ => hpath r)
    _ = ∫ y in TauCeti.fullSimplex k ×ˢ TauCeti.fullSimplex l, F y :=
      shuffleSimplex_setIntegral_sum F hFint
    _ = x.integral phi.val.val * y.integral psi.val.val := hprod

end HodgeAtoms
