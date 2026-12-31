module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Translation
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.GeneralLinear
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Prestable
import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.affine_of_nilpotent_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.rigidity

public section

namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits

theorem projectiveLine_translation_family
    {K : Type} [Field K] [IsAlgClosed K]
    (Y : Scheme.{0}) (l : Spec (.of K) ⟶ Y) [IsClosedImmersion l] (hn : IsNilpotent l.ker)
    (x : Y ⟶ projectiveLine K)
    (hx : l ≫ x = projectiveLine.polynomialPoint K (RingHom.id K) 1 0) :
    let p := projectiveLine K ↘ Spec (.of K)
    let o := projectiveLine.polynomialPoint K (RingHom.id K) 1 0
    ∃ (X₀ X : Scheme.{0}) (f : X ⟶ Y) (_ : PrestableFamily f)
      (i : X₀ ⟶ X) (_ : IsClosedImmersion i) (_ : Surjective i) (_ : IsNilpotent i.ker)
      (t : X₀ ⟶ Spec (.of K)) (u v : Y ⟶ X) (g g' : X ⟶ projectiveLine K),
      i ≫ f = t ≫ l ∧ u ≫ f = 𝟙 _ ∧ v ≫ f = 𝟙 _ ∧
      g ≫ p = f ≫ x ≫ p ∧ g' ≫ p = f ≫ x ≫ p ∧
      i ≫ g = i ≫ g' ∧ u ≫ g = u ≫ g' ∧ v ≫ g = x ∧ v ≫ g' = x ≫ p ≫ o := by
  classical
  dsimp only
  let P : Scheme.{0} := projectiveLine K
  let p : P ⟶ Spec (.of K) := projectiveLine K ↘ Spec (.of K)
  let o : Spec (.of K) ⟶ P := projectiveLine.polynomialPoint K (RingHom.id K) 1 0
  haveI hYaff : IsAffine Y :=
    HodgeAtoms.affine_of_nilpotent_closed_immersion l hn
  let R : Type := Γ(Y, ⊤)
  let e : Y ≅ Spec (.of R) := Y.isoSpec
  let pR : projectiveLine R ⟶ Spec (.of R) := projectiveLine R ↘ Spec (.of R)
  let qR : Spec (.of R) ⟶ Spec (.of K) := e.inv ≫ x ≫ p
  let φcat : CommRingCat.of K ⟶ CommRingCat.of R :=
    (Scheme.ΓSpecIso (.of K)).inv ≫ qR.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom
  let φ : K →+* R := φcat.hom
  have hφcat : CommRingCat.ofHom φ = φcat := CommRingCat.ofHom_hom φcat
  have hqR : qR = Spec.map (CommRingCat.ofHom φ) := by
    apply ext_of_isAffine
    rw [Spec.map_appTop, hφcat]
    dsimp only [φcat]
    simp [Category.assoc]
  let ψ : Spec (.of R) ⟶ projectiveLine K := e.inv ≫ x
  have hψ : ψ ≫ p = Spec.map (CommRingCat.ofHom φ) := by
    rw [show ψ ≫ p = qR from rfl, hqR]
  have hl_surj : Surjective l := HodgeAtoms.surjective_of_isNilpotent_ker l hn
  have hr : Set.range ψ ⊆ Set.range (projectiveLine.polynomialChartι K 1) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨s, hs⟩ := hl_surj.surj (e.inv z)
    refine ⟨Spec.map (CommRingCat.ofHom
        (Polynomial.eval₂RingHom (RingHom.id K) (0 : K))) s, ?_⟩
    have h1 : ψ z = projectiveLine.polynomialPoint K (RingHom.id K) 1 0 s := by
      have hx_s := congrArg (fun f => f s) hx
      simp only [Scheme.Hom.comp_apply] at hx_s
      change x (e.inv z) = _
      rw [← hs]
      exact hx_s
    rw [h1]
    rw [projectiveLine.polynomialPoint_def]
    rfl
  obtain ⟨c, hc⟩ := HodgeAtoms.exists_eq_polynomialPoint φ 1 ψ hψ hr
  let l' : Spec (.of K) ⟶ Spec (.of R) := l ≫ e.hom
  let ρcat : CommRingCat.of R ⟶ CommRingCat.of K :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ l'.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom
  let ρ : R →+* K := ρcat.hom
  have hρcat : CommRingCat.ofHom ρ = ρcat := CommRingCat.ofHom_hom ρcat
  have hl'_eq : l' = Spec.map (CommRingCat.ofHom ρ) := by
    apply ext_of_isAffine
    rw [Spec.map_appTop, hρcat]
    dsimp only [ρcat]
    simp [Category.assoc]
  have hlq : l' ≫ qR = 𝟙 (Spec (.of K)) := by
    calc
      l' ≫ qR = (l ≫ e.hom) ≫ (e.inv ≫ x ≫ p) := rfl
      _ = l ≫ (e.hom ≫ e.inv) ≫ x ≫ p := by simp only [Category.assoc]
      _ = l ≫ x ≫ p := by rw [e.hom_inv_id, Category.id_comp]
      _ = (l ≫ x) ≫ p := by simp only [Category.assoc]
      _ = o ≫ p := by rw [hx]
      _ = 𝟙 (Spec (.of K)) := by
        dsimp [o, p]
        rw [projectiveLine.polynomialPoint_over]
        simp
  have hρ : ρ.comp φ = RingHom.id K := by
    have hlq' : Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom φ) =
        𝟙 (Spec (.of K)) := by
      rw [← hl'_eq, ← hqR]
      exact hlq
    have hcat : φcat ≫ ρcat = 𝟙 (CommRingCat.of K) := by
      have hmap : Spec.map (φcat ≫ ρcat) = Spec.map (𝟙 (CommRingCat.of K)) := by
        rw [Spec.map_comp]
        rw [← hρcat, ← hφcat]
        exact hlq'.trans (Spec.map_id _).symm
      exact Spec.map_injective hmap
    exact congrArg CommRingCat.Hom.hom hcat
  have hl'ψ : l' ≫ ψ = o := by
    calc
      l' ≫ ψ = (l ≫ e.hom) ≫ (e.inv ≫ x) := rfl
      _ = l ≫ (e.hom ≫ e.inv) ≫ x := by simp only [Category.assoc]
      _ = l ≫ x := by rw [e.hom_inv_id, Category.id_comp]
      _ = o := hx
  have hcρ : ρ c = 0 := by
    rw [hl'_eq, hc] at hl'ψ
    rw [projectiveLine.SpecMap_polynomialPoint, hρ] at hl'ψ
    exact projectiveLine.polynomialPoint_injective K (RingHom.id K) 1 hl'ψ
  letI : Algebra K R := RingHom.toAlgebra φ
  letI : Algebra R K := RingHom.toAlgebra ρ
  have halgKR : algebraMap K R = φ := rfl
  have halgRK : algebraMap R K = ρ := rfl
  let X : Scheme.{0} := projectiveLine R
  let f : X ⟶ Y := pR ≫ e.inv
  let X₀ : Scheme.{0} := pullback f l
  let i : X₀ ⟶ X := pullback.fst f l
  let t : X₀ ⟶ Spec (.of K) := pullback.snd f l
  have hPrest : PrestableFamily f := by
    dsimp only [f]
    exact MorphismProperty.RespectsIso.postcomp (P := @PrestableFamily) e.inv pR
      (inferInstance : PrestableFamily pR)
  have hclosed_i : IsClosedImmersion i :=
    IsClosedImmersion.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f l).flip (inferInstance : IsClosedImmersion l)
  have hnil_i : IsNilpotent i.ker := by
    simpa only [i] using Stacks.IdealSheaf.isNilpotent_ker_pullback_fst l f hn
  have hsurj_i : Surjective i :=
    HodgeAtoms.surjective_of_isNilpotent_ker i hnil_i
  let pt00 : Spec (.of R) ⟶ projectiveLine R :=
    projectiveLine.polynomialPoint R (RingHom.id R) 0 0
  let pt10 : Spec (.of R) ⟶ projectiveLine R :=
    projectiveLine.polynomialPoint R (RingHom.id R) 1 0
  have hcoord0 :
      (projectiveLine.pointCoordinates R (RingHom.id R) (0 : Fin 2) (0 : R)).comp
        (_root_.SymmetricAlgebra.gradedMap R
          (projectiveLine.transvection R c).toLinearMap).toRingHom =
      projectiveLine.pointCoordinates R (RingHom.id R) 0 0 := by
    ext r
    · simp
    · simp only [RingHom.comp_apply, _root_.SymmetricAlgebra.gradedMap_toRingHom,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, _root_.SymmetricAlgebra.map_apply_ι,
        projectiveLine.pointCoordinates_ι, RingHom.id_apply, mul_zero, add_zero]
      exact projectiveLine.transvection_apply_zero R c r
  have hS : projectiveLine.polynomialChartι R 1 ≫
      (Proj.symmetricAlgebraMapIso R (projectiveLine.transvection R c)).hom =
      projectiveLine.polynomialPoint R Polynomial.C 1
        (Polynomial.X + Polynomial.C c) := by
    rw [← projectiveLine.polynomialPoint_X (R := R) (i := 1)]
    rw [projectiveLine.polynomialPoint_comp_symmetricAlgebraMapIso_hom
      (f := Polynomial.C) (i := 1) (a := Polynomial.X)
      (e := projectiveLine.transvection R c)]
    rw [projectiveLine.polynomialPoint_eq_fromGlobalSections R Polynomial.C 1
      (Polynomial.X + Polynomial.C c)]
    congr 1
    rw [RingHom.comp_assoc, projectiveLine.pointCoordinates_comp_transvection]
  have htrans_eq : (projectiveLine.translationBy R c).hom =
      (Proj.symmetricAlgebraMapIso R (projectiveLine.transvection R c)).hom := by
    apply TauCeti.ext_of_isSchemeTheoreticallyDominant
      (projectiveLine.polynomialChartι R 1) (projectiveLine R ↘ Spec (.of R))
    · rw [projectiveLine.translationBy_hom_over]
      symm
      simpa only [TauCeti.SymmetricAlgebra.over_eq_projToSpec R (Fin 2 → R)] using
        Proj.symmetricAlgebraMapIso_hom_projToSpec R (projectiveLine.transvection R c)
    · rw [projectiveLine.polynomialChartι_comp_translationBy, hS]
  have hpt00 : pt00 ≫ (projectiveLine.translationBy R c).hom = pt00 := by
    dsimp only [pt00]
    rw [htrans_eq]
    rw [projectiveLine.polynomialPoint_comp_symmetricAlgebraMapIso_hom
      (f := RingHom.id R) (i := 0) (a := (0 : R))
      (e := projectiveLine.transvection R c)]
    rw [projectiveLine.polynomialPoint_eq_fromGlobalSections R (RingHom.id R) 0 0]
    congr 1
    rw [RingHom.comp_assoc, hcoord0]
  have hpt00_over : pt00 ≫ pR = 𝟙 (Spec (.of R)) := by
    dsimp only [pt00, pR]
    rw [projectiveLine.polynomialPoint_over]
    simp
  have hpt10_over : pt10 ≫ pR = 𝟙 (Spec (.of R)) := by
    dsimp only [pt10, pR]
    rw [projectiveLine.polynomialPoint_over]
    simp
  let u : Y ⟶ X := e.hom ≫ pt00
  let v : Y ⟶ X := e.hom ≫ pt10
  have huf : u ≫ f = 𝟙 Y := by
    calc
      u ≫ f = e.hom ≫ (pt00 ≫ pR) ≫ e.inv := by
        dsimp only [u, f]
        simp only [Category.assoc]
      _ = e.hom ≫ 𝟙 (Spec (.of R)) ≫ e.inv := by rw [hpt00_over]
      _ = e.hom ≫ e.inv := by rw [Category.id_comp]
      _ = 𝟙 Y := e.hom_inv_id
  have hvf : v ≫ f = 𝟙 Y := by
    calc
      v ≫ f = e.hom ≫ (pt10 ≫ pR) ≫ e.inv := by
        dsimp only [v, f]
        simp only [Category.assoc]
      _ = e.hom ≫ 𝟙 (Spec (.of R)) ≫ e.inv := by rw [hpt10_over]
      _ = e.hom ≫ e.inv := by rw [Category.id_comp]
      _ = 𝟙 Y := e.hom_inv_id
  have h0 : IsPullback i t f l := by
    simpa only [i, t] using (IsPullback.of_hasPullback f l)
  have hX : IsPullback i t pR (Spec.map (CommRingCat.ofHom ρ)) := by
    refine h0.of_iso (Iso.refl X₀) (Iso.refl X) (Iso.refl (Spec (.of K))) e
      ?_ ?_ ?_ ?_
    · simp
    · simp
    · dsimp only [f]
      rw [Category.assoc, e.inv_hom_id, Category.comp_id]
      simp
    · simpa only [l', Iso.refl_hom, Category.id_comp] using hl'_eq
  let q : projectiveLine K ⟶ projectiveLine R :=
    projectiveLine.baseChangeProjection R K
  have hq : IsPullback q p pR (Spec.map (CommRingCat.ofHom ρ)) := by
    simpa only [q, p, pR, halgRK] using
      (projectiveLine.isPullback_baseChangeProjection (R := R) (S := K))
  have hqg' : q ≫ projectiveLine.baseChangeProjection K R = 𝟙 (projectiveLine K) := by
    apply projectiveLine.hom_ext_polynomialChartι K
    intro i
    have hch1 : projectiveLine.polynomialChartι K i ≫ q =
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ρ)) ≫
          projectiveLine.polynomialChartι R i := by
      simpa only [q, halgRK] using
        (projectiveLine.polynomialChartι_comp_baseChangeProjection (R := R) (S := K) i)
    have hch2 : projectiveLine.polynomialChartι R i ≫
        projectiveLine.baseChangeProjection K R =
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) ≫
          projectiveLine.polynomialChartι K i := by
      simpa only [halgKR] using
        (projectiveLine.polynomialChartι_comp_baseChangeProjection (R := K) (S := R) i)
    have hcomp :
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ρ)) ≫
          Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) =
          𝟙 (Spec (.of (Polynomial K))) := by
      rw [← Spec.map_comp]
      rw [← CommRingCat.ofHom_comp]
      rw [Polynomial.mapRingHom_comp, hρ, Polynomial.mapRingHom_id]
      exact Spec.map_id _
    calc
      projectiveLine.polynomialChartι K i ≫
          (q ≫ projectiveLine.baseChangeProjection K R)
          = (projectiveLine.polynomialChartι K i ≫ q) ≫
              projectiveLine.baseChangeProjection K R := by rw [Category.assoc]
      _ = (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ρ)) ≫
              projectiveLine.polynomialChartι R i) ≫
              projectiveLine.baseChangeProjection K R := by rw [hch1]
      _ = Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ρ)) ≫
            (projectiveLine.polynomialChartι R i ≫
              projectiveLine.baseChangeProjection K R) := by rw [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ρ)) ≫
            (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) ≫
              projectiveLine.polynomialChartι K i) := by rw [hch2]
      _ = (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ρ)) ≫
            Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))) ≫
            projectiveLine.polynomialChartι K i := by rw [Category.assoc]
      _ = 𝟙 (Spec (.of (Polynomial K))) ≫ projectiveLine.polynomialChartι K i := by
            rw [hcomp]
      _ = projectiveLine.polynomialChartι K i := by rw [Category.id_comp]
      _ = projectiveLine.polynomialChartι K i ≫ 𝟙 (projectiveLine K) := by
            rw [Category.comp_id]
  have hqtrans : q ≫ (projectiveLine.translationBy R c).hom = q := by
    refine projectiveLine.comp_translationBy_eq_self (R := K) (S := R)
      ρ ?_ c hcρ q ?_ ?_
    · simpa only [halgKR] using hρ
    · exact hqg'
    · simpa only [p, pR] using hq.w
  let e₀ : X₀ ≅ projectiveLine K := hX.isoPullback ≪≫ hq.isoPullback.symm
  have he₀q : e₀.hom ≫ q = i := by
    simp only [e₀, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [hq.isoPullback_inv_fst, hX.isoPullback_hom_fst]
  have hitrans : i ≫ (projectiveLine.translationBy R c).hom = i := by
    rw [← he₀q, Category.assoc, hqtrans]
  let g' : X ⟶ projectiveLine K := projectiveLine.baseChangeProjection K R
  let g : X ⟶ projectiveLine K := (projectiveLine.translationBy R c).hom ≫ g'
  have hig : i ≫ g = i ≫ g' := by
    dsimp only [g]
    rw [← Category.assoc, hitrans]
  have hug : u ≫ g = u ≫ g' := by
    dsimp only [u, g]
    calc
      (e.hom ≫ pt00) ≫ ((projectiveLine.translationBy R c).hom ≫ g')
          = e.hom ≫ (pt00 ≫ (projectiveLine.translationBy R c).hom) ≫ g' := by
            simp only [Category.assoc]
      _ = e.hom ≫ pt00 ≫ g' := by rw [hpt00]
      _ = (e.hom ≫ pt00) ≫ g' := by rw [Category.assoc]
  have hx' : e.hom ≫ ψ = x := by
    dsimp only [ψ]
    rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
  have hpt10trans : pt10 ≫ (projectiveLine.translationBy R c).hom =
      projectiveLine.polynomialPoint R (RingHom.id R) 1 c := by
    dsimp only [pt10]
    rw [projectiveLine.polynomialPoint_comp_translationBy]
    simp
  have hvg : v ≫ g = x := by
    dsimp only [v, g]
    calc
      (e.hom ≫ pt10) ≫ ((projectiveLine.translationBy R c).hom ≫ g')
          = e.hom ≫ (pt10 ≫ (projectiveLine.translationBy R c).hom) ≫ g' := by
            simp only [Category.assoc]
      _ = e.hom ≫ projectiveLine.polynomialPoint R (RingHom.id R) 1 c ≫ g' := by
            rw [hpt10trans]
      _ = e.hom ≫ projectiveLine.polynomialPoint K φ 1 c := by
            rw [projectiveLine.polynomialPoint_comp_baseChangeProjection]
            simp [halgKR]
      _ = e.hom ≫ ψ := by rw [hc]
      _ = x := hx'
  have hvpt : pt10 ≫ g' = projectiveLine.polynomialPoint K φ 1 0 := by
    dsimp only [pt10, g']
    rw [projectiveLine.polynomialPoint_comp_baseChangeProjection]
    simp [halgKR]
  have hspecpt : Spec.map (CommRingCat.ofHom φ) ≫ o =
      projectiveLine.polynomialPoint K φ 1 0 := by
    dsimp only [o]
    rw [projectiveLine.SpecMap_polynomialPoint]
    simp
  have hvg' : v ≫ g' = x ≫ p ≫ o := by
    dsimp only [v]
    calc
      (e.hom ≫ pt10) ≫ g'
          = e.hom ≫ (pt10 ≫ g') := by rw [Category.assoc]
      _ = e.hom ≫ projectiveLine.polynomialPoint K φ 1 0 := by rw [hvpt]
      _ = e.hom ≫ (Spec.map (CommRingCat.ofHom φ) ≫ o) := by rw [hspecpt]
      _ = e.hom ≫ ((ψ ≫ p) ≫ o) := by rw [hψ]
      _ = (e.hom ≫ (ψ ≫ p)) ≫ o := by simp only [Category.assoc]
      _ = ((e.hom ≫ ψ) ≫ p) ≫ o := by simp only [Category.assoc]
      _ = (x ≫ p) ≫ o := by rw [hx']
      _ = x ≫ p ≫ o := by rw [Category.assoc]
  have hg'rel : g' ≫ p = pR ≫ Spec.map (CommRingCat.ofHom φ) := by
    simpa only [g', p, pR, halgKR] using
      (projectiveLine.isPullback_baseChangeProjection (R := K) (S := R)).w
  have hfxp : f ≫ x ≫ p = pR ≫ Spec.map (CommRingCat.ofHom φ) := by
    have hfac : f ≫ x ≫ p = pR ≫ qR := by
      dsimp only [f, qR]
      rw [Category.assoc]
    rw [hfac, hqR]
  have hg'p : g' ≫ p = f ≫ x ≫ p := hg'rel.trans hfxp.symm
  have hgp : g ≫ p = f ≫ x ≫ p := by
    dsimp only [g]
    calc
      ((projectiveLine.translationBy R c).hom ≫ g') ≫ p
          = (projectiveLine.translationBy R c).hom ≫ (g' ≫ p) := by rw [Category.assoc]
      _ = (projectiveLine.translationBy R c).hom ≫
            (pR ≫ Spec.map (CommRingCat.ofHom φ)) := by rw [hg'rel]
      _ = ((projectiveLine.translationBy R c).hom ≫ pR) ≫
            Spec.map (CommRingCat.ofHom φ) := by rw [Category.assoc]
      _ = pR ≫ Spec.map (CommRingCat.ofHom φ) := by
            rw [projectiveLine.translationBy_hom_over]
      _ = f ≫ x ≫ p := hfxp.symm
  refine ⟨X₀, X, f, hPrest, i, hclosed_i, hsurj_i, hnil_i, t, u, v, g, g',
    ?_, huf, hvf, hgp, hg'p, hig, hug, hvg, hvg'⟩
  exact pullback.condition

end HodgeAtoms.Stack
