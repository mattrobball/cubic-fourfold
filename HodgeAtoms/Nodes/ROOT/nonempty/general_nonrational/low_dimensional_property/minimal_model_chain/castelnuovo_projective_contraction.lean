module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Ample
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Contraction
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.ProjectiveMap
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Twist
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.Topology.KrullDimension.Irreducible
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- Projective contraction of an exceptional curve of the first kind on an integral projective
scheme over any field `k`: constructs a projective `k`-scheme `Y`, a closed point `q : Y`, and a
`k`-morphism `π : X ⟶ Y` that is a contraction and modification with centre `{q}`, isomorphism
away from `q`, and scheme-theoretic fibre `E` over `q`. -/
@[blueprint "castelnuovo_projective_contraction"]
theorem HodgeAtoms.castelnuovo_projective_contraction
    {k : Type u} [Field k] (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X]
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    (E : X.IdealSheafData) (hE : (AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind E)) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : Y.IsProjectiveOver k)
      (π : X ⟶ Y),
      π.IsOver (Spec (.of k)) ∧
      IsContraction π ∧
      IsModification π ∧
      ∃ q : Y,
        IsClosed ({q} : Set Y) ∧
        π.centre = {q} ∧
        (Y.fromSpecResidueField q).ker.support.compl ≤ π.isoLocus ∧
        (Y.fromSpecResidueField q).ker.comap π = E := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  obtain ⟨κ, _, e, -⟩ := hE.exists_iso
  -- Step 1: Pick an ample line bundle `L₀` on the projective `k`-scheme `X`.
  obtain ⟨L₀, hL₀⟩ := Scheme.IsProjectiveOver.exists_isAmple k X
  -- Step 2: Show `L₀` has strictly positive degree on `E ≅ ℙ¹_κ`.
  have hdeg₀ : 0 < LineBundleClass.intersectionNumber κ (e.hom ≫ E.subschemeι)
      (LineBundleClass.mk L₀) := by
    by_contra hle
    push Not at hle
    let N := (InvertibleSheaf.pullback (e.hom ≫ E.subschemeι)).obj L₀
    have hN : (LineBundleClass.mk N).IsAmple := by
      rw [← LineBundleClass.pullback_mk]
      exact hL₀.pullback (e.hom ≫ E.subschemeι)
    obtain ⟨m, hm, ht⟩ := N.exists_common_power_nonvanishing_cover hN
    let x₀ : projectiveLine κ := Classical.arbitrary _
    obtain ⟨s, hxs, haff⟩ := ht x₀
    by_cases hlt : LineBundleClass.intersectionNumber κ (e.hom ≫ E.subschemeι)
        (LineBundleClass.mk L₀) < 0
    · have hdegNm : ((InvertibleSheaf.pullback (Iso.refl (projectiveLine κ)).hom).obj
          (N.objTensorPow m)).eulerDegree κ < 0 := by
        rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
          LineBundleClass.mk_objTensorPow, ← LineBundleClass.intersectionNumber_def,
          LineBundleClass.intersectionNumber_pow_of_isIntegral]
        have hdegN : LineBundleClass.intersectionNumber κ (Iso.refl (projectiveLine κ)).hom
            (LineBundleClass.mk N) =
            LineBundleClass.intersectionNumber κ (e.hom ≫ E.subschemeι)
              (LineBundleClass.mk L₀) := by
          rw [LineBundleClass.intersectionNumber_def, ← LineBundleClass.pullback_mk,
            LineBundleClass.pullback_comp, Iso.refl_hom, Category.id_comp,
            ← LineBundleClass.intersectionNumber_def]
        rw [hdegN]
        exact mul_neg_of_pos_of_neg (by exact_mod_cast hm) hlt
      have hsub : Subsingleton Γ((N.objTensorPow m).obj, ⊤) :=
        projectiveLine.subsingleton_sections_of_iso (Iso.refl (projectiveLine κ))
          (N.objTensorPow m) hdegNm
      have hs0 : s = 0 := hsub.elim s 0
      rw [hs0, Scheme.Modules.nonvanishingLocus_zero] at hxs
      exact hxs
    · have heq0 : LineBundleClass.intersectionNumber κ (e.hom ≫ E.subschemeι)
          (LineBundleClass.mk L₀) = 0 := le_antisymm hle (not_lt.mp hlt)
      have hN1 : LineBundleClass.mk N = 1 := by
        apply (LineBundleClass.eulerDegree_eq_zero_iff_of_genus_eq_zero
          (Scheme.IsCurveOver.coheight_le_one (k := κ))
          (projectiveLine.bijective_baseRingToGlobalSections κ).surjective
          (projectiveLine.genus_eq_zero κ) _).mp
        rw [LineBundleClass.eulerDegree_mk, ← LineBundleClass.intersectionNumber_mk]
        exact heq0
      have hNm1 : LineBundleClass.mk (N.objTensorPow m) = 1 := by
        rw [LineBundleClass.mk_objTensorPow, hN1, one_pow]
      have hmem : (N.objTensorPow m).obj.nonvanishingLocus s ∈
          Set.range (Scheme.basicOpen (projectiveLine κ) (U := ⊤)) := by
        rw [← InvertibleSheaf.range_nonvanishingLocus_eq_range_basicOpen_of_mk_eq_one hNm1 ⊤]
        exact ⟨s, rfl⟩
      obtain ⟨r, hr⟩ := hmem
      have hfield : IsField Γ(projectiveLine κ, ⊤) :=
        isField_of_universallyClosed κ (projectiveLine κ ↘ Spec (.of κ))
      let : Field Γ(projectiveLine κ, ⊤) := hfield.toField
      by_cases hr0 : r = 0
      · rw [hr0, Scheme.basicOpen_zero] at hr
        rw [← hr] at hxs
        exact hxs
      · have hru : IsUnit r := Ne.isUnit hr0
        have htop : (projectiveLine κ).basicOpen r = ⊤ := by
          refine top_unique fun y _ => ?_
          rw [Scheme.mem_basicOpen_top]
          exact hru.map _
        rw [htop] at hr
        have haffTop : IsAffineOpen (⊤ : (projectiveLine κ).Opens) := hr ▸ haff
        have hsubSpec : Subsingleton (Spec Γ(projectiveLine κ, ⊤)) :=
          inferInstanceAs (Subsingleton (PrimeSpectrum Γ(projectiveLine κ, ⊤)))
        have : Subsingleton (projectiveLine κ) :=
          ((projectiveLine κ).topIso.symm ≪≫ haffTop.isoSpec).hom.homeomorph.toEquiv.subsingleton
        have hdim0 : topologicalKrullDim (projectiveLine κ) = 0 :=
          TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr this
        have hdim1 : topologicalKrullDim (projectiveLine κ) = 1 :=
          (projectiveLine.isCurveOver κ).topologicalKrullDim_eq_one
        exact one_ne_zero (hdim1.symm.trans hdim0)
  -- Step 3: Pick a high power `L = L₀^{⊗ P}` with `H¹(X, L) = 0`, an affine nonvanishing cover,
  -- and degree `n ≥ 2` on `E`.
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (L₀.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple hL₀
      (X ↘ Spec (.of k)) (𝟙_ X.Modules))
  obtain ⟨D, hD, S, hSaff, hScov, hSdiv⟩ := L₀.exists_finset_nonvanishingLocus_eq_of_dvd hL₀
  let P : ℕ := D * max (N₀ + 1) 2
  have hPpos : 0 < P := Nat.mul_pos hD (lt_of_lt_of_le (by omega) (le_max_right _ _))
  have hPN : N₀ ≤ P := by
    have h1 : N₀ + 1 ≤ max (N₀ + 1) 2 := le_max_left _ _
    have h2 : max (N₀ + 1) 2 ≤ D * max (N₀ + 1) 2 := Nat.le_mul_of_pos_left _ hD
    omega
  have hP2 : 2 ≤ P := by
    have h1 : 2 ≤ max (N₀ + 1) 2 := le_max_right _ _
    have h2 : max (N₀ + 1) 2 ≤ D * max (N₀ + 1) 2 := Nat.le_mul_of_pos_left _ hD
    exact h1.trans h2
  set L : InvertibleSheaf X := L₀.objTensorPow P
  have hL1 : Subsingleton (Cohomology L.obj 1) := by
    have h := hN₀ P hPN 1 Nat.one_pos
    exact (AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_congr
      (eqToIso (InvertibleSheaf.objTensorPow_obj L₀ P) ≪≫ (λ_ (TauCeti.tensorPow L₀.obj P)).symm)
      1).mpr h
  have hLcov : ∀ x : X, ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s ∧
      IsAffineOpen (L.obj.nonvanishingLocus s) := fun x => by
    have hx : x ∈ sSup (S : Set X.Opens) := hScov ▸ TopologicalSpace.Opens.mem_top x
    obtain ⟨U, hUS, hxU⟩ := TopologicalSpace.Opens.mem_sSup.mp hx
    obtain ⟨t, ht⟩ := hSdiv P (dvd_mul_right D _) hPpos U hUS
    have hrange := Scheme.Modules.range_nonvanishingLocus_eq_of_iso
      (eqToIso (InvertibleSheaf.objTensorPow_obj L₀ P)) ⊤
    have hUmem : U ∈ Set.range (L.obj.nonvanishingLocus (U := ⊤)) := by
      rw [hrange]; exact ⟨t, ht⟩
    obtain ⟨s, hs⟩ := hUmem
    exact ⟨s, hs.symm ▸ hxU, hs.symm ▸ hSaff U hUS⟩
  have hdegL : 2 ≤ LineBundleClass.intersectionNumber κ (e.hom ≫ E.subschemeι)
      (LineBundleClass.mk L) := by
    change 2 ≤ LineBundleClass.intersectionNumber κ (e.hom ≫ E.subschemeι)
      (LineBundleClass.mk (L₀.objTensorPow P))
    rw [LineBundleClass.mk_objTensorPow, LineBundleClass.intersectionNumber_pow_of_isIntegral]
    have h1 : (1 : ℤ) ≤ LineBundleClass.intersectionNumber κ (e.hom ≫ E.subschemeι)
        (LineBundleClass.mk L₀) := hdeg₀
    have h2 : (2 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP2
    nlinarith
  let n : ℕ := (LineBundleClass.intersectionNumber κ (e.hom ≫ E.subschemeι)
    (LineBundleClass.mk L)).toNat
  have hn_eq : (n : ℤ) = LineBundleClass.intersectionNumber κ (e.hom ≫ E.subschemeι)
      (LineBundleClass.mk L) := Int.toNat_of_nonneg (by omega)
  have hn2 : 2 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  -- Step 4: Construct `M = L(nE)` and lift sections along `E` via TauCeti `Twist.lean`.
  obtain ⟨M, hM⟩ := LineBundleClass.mk_surjective
    (LineBundleClass.mk L * (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ n)
  have ha_exists : ∃ a : Γ(M.obj, ⊤), (E.support : Set X) ⊆ M.obj.nonvanishingLocus a := by
    have hM' : LineBundleClass.mk M = LineBundleClass.mk L *
        (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ ((n - 1) + 1) := by
      rw [Nat.sub_add_cancel hn_pos]; exact hM
    exact hE.exists_support_subset_nonvanishingLocus_of_mk_eq e hL1 (i := n - 1)
      (by omega) hM'
  obtain ⟨a, ha⟩ := ha_exists
  have hgen : letI := M.property
      letI := hE.isEffectiveCartier.isInvertible_sheaf
      ∀ x ∈ E.support, ∃ t : Γ(E.sheaf ⊗ M.obj, ⊤), x ∈ (E.sheaf ⊗ M.obj).nonvanishingLocus t := by
    let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M.obj := M.property
    let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X E.sheaf :=
      hE.isEffectiveCartier.isInvertible_sheaf
    let M' : InvertibleSheaf X := ⟨E.sheaf ⊗ M.obj, inferInstance⟩
    have hM'eq : LineBundleClass.mk M' =
        LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf * LineBundleClass.mk M := by
      rw [← LineBundleClass.mk_tensorProduct, LineBundleClass.mk_eq_mk_iff]
      refine ⟨eqToIso ?_ ≪≫
        (InvertibleSheaf.tensorProductObjIso hE.isEffectiveCartier.toInvertibleSheaf M).symm⟩
      change E.sheaf ⊗ M.obj = hE.isEffectiveCartier.toInvertibleSheaf.obj ⊗ M.obj
      rw [hE.isEffectiveCartier.toInvertibleSheaf_obj]
    have hM' : LineBundleClass.mk M' = LineBundleClass.mk L *
        (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ ((n - 2) + 1) := by
      rw [hM'eq, hM]
      have hpow : (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ n =
          (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ *
            (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ ((n - 2) + 1) := by
        rw [← pow_succ', show (n - 2) + 1 + 1 = n by omega]
      rw [hpow, ← mul_assoc, mul_comm (LineBundleClass.mk _), mul_assoc, mul_inv_cancel_left]
    intro x hx
    exact hE.exists_mem_nonvanishingLocus_of_mk_eq e hL1 (i := n - 2) (by omega) hM' hx
  -- Step 5: Produce the projective collapsing map `g : X ⟶ Proj k[X_I]` (TauCeti `ProjectiveMap`).
  obtain ⟨I, hIfin, g, p, hg, hproper, hp, hEeq, hquasi⟩ :=
    hE.exists_projective_morphism_with_exceptional_fiber_of_twist (X ↘ Spec (.of k))
      L M hn_pos hM hLcov a ha hgen
  -- Step 6: Take the relative normalization (Stein factor) `Y = g.normalization` (`Contraction`).
  let Y : Scheme.{u} := g.normalization
  let : Y.Over (Spec (.of k)) := ⟨g.fromNormalization ≫ Proj.toSpecCoeff _⟩
  let π : X ⟶ Y := g.toNormalization
  have hπOver : π.IsOver (Spec (.of k)) :=
    ⟨by change g.toNormalization ≫ g.fromNormalization ≫ Proj.toSpecCoeff _ = X ↘ Spec (.of k)
        rw [← Category.assoc, g.toNormalization_fromNormalization, hg]⟩
  have hContr : IsContraction π := inferInstance
  have hMod : IsModification π := hE.isModification_toNormalization g hquasi
  have : IsLocallyNoetherian (Proj (MvPolynomial.homogeneousSubmodule I k)) :=
    LocallyOfFiniteType.isLocallyNoetherian (Proj.toSpecCoeff _)
  have : IsFinite g.fromNormalization := inferInstance
  have : IsProper (Y ↘ Spec (.of k)) := by
    change IsProper (g.fromNormalization ≫ Proj.toSpecCoeff _)
    infer_instance
  have hYproj : Y.IsProjectiveOver k := by
    obtain ⟨A, hA⟩ := Scheme.IsProjectiveOver.exists_isAmple k
      (Proj (MvPolynomial.homogeneousSubmodule I k))
    exact Scheme.IsProjectiveOver.of_isAmple k (hA.pullback g.fromNormalization)
  obtain ⟨q, -, hcentre, hfib⟩ :=
    hE.exists_centre_toNormalization_eq_singleton_and_comap_ker_fromSpecResidueField_eq
      g hp hEeq hquasi
  have hq : IsClosed ({q} : Set Y) := hcentre ▸ π.isClosed_centre
  have hU : (Y.fromSpecResidueField q).ker.support.compl ≤ π.isoLocus := by
    intro y hy
    have hsupp : ((Y.fromSpecResidueField q).ker.support : Set Y) = {q} := by
      rw [AlgebraicGeometry.Scheme.Hom.ker_eq_vanishingIdeal_closure_range, Scheme.range_fromSpecResidueField,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact hq.closure_eq
    have hyq : y ≠ q := by
      change y ∉ ((Y.fromSpecResidueField q).ker.support : Set Y) at hy
      rw [hsupp] at hy
      exact hy
    have hyc : y ∉ π.centre := by rw [hcentre]; exact hyq
    rw [Scheme.Hom.mem_centre_iff] at hyc
    push Not at hyc
    obtain ⟨U, hyU, hIsoU⟩ := hyc
    exact (Scheme.Hom.mem_isoLocus_iff π).mpr ⟨U, hyU, hIsoU⟩
  exact ⟨Y, inferInstance, hYproj, π, hπOver, hContr, hMod, q, hq, hcentre, hU, hfib⟩
