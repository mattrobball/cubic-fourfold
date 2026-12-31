module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.tautological_chart_point_pullback_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.affine_pullback_form_section_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.symmetric_algebra_restriction_eval_line_projective_eq_zero_iff
import StacksFrontier.AlgebraicGeometry.Modules.PullbackVanishing

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

universe u

/-- Affine vanishing at a chart point obtained by base change: if the polynomial
restriction to `x + T y` vanishes and the base-changed point lies in a standard
chart, then the pulled-back form section at that point vanishes. -/
private theorem affine_chart_vanishing
    {𝕜 : Type u} [Field 𝕜] {V : Type u} [AddCommGroup V] [Module 𝕜 V]
    [Module.Finite 𝕜 V]
    (hV : 2 ≤ Module.finrank 𝕜 V)
    (d : ℕ)
    (F : SymmetricAlgebra 𝕜 (Module.Dual 𝕜 V))
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule 𝕜 (Module.Dual 𝕜 V) d)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 V)
    (Fpoly : MvPolynomial ι 𝕜)
    (hFpoly : Fpoly = SymmetricAlgebra.equivMvPolynomial b.dualBasis F)
    {A : Type u} [CommRing A] [Algebra 𝕜 A] (x y : ι → A)
    (N : Module.Grassmannian A (A ⊗[𝕜] V) (Module.finrank 𝕜 V - 2))
    (hN : N.toSubmodule = Submodule.span A
      {∑ i, x i ⊗ₜ[𝕜] b i, ∑ i, y i ⊗ₜ[𝕜] b i})
    (hpoly : MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap 𝕜 A))
        (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) Fpoly = 0)
    {B : Type u} [CommRing B] [Algebra 𝕜 B] (f : A →ₐ[𝕜] B)
    {a : Fin (Module.finrank 𝕜 V - 2) → V}
    (hmem : Module.Grassmannian.map f N ∈
      Module.Grassmannian.chart B (fun i => (1 : B) ⊗ₜ[𝕜] a i)) :
    (Scheme.Modules.pullback
      (Module.Grassmannian.toSchemeHom (Module.Grassmannian.map f N))).map
      (formSection (Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)) V
        (Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle 𝕜 V hV)
        (SheafOfModules.Submodule.ι _) d F hF) = 0 := by
  set G := Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2) with hGdef
  set S := Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle 𝕜 V hV with hSdef
  set structureMap := Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2) with hsmdef
  set inc : S ⟶ (Scheme.Modules.pullback structureMap).obj
      (tilde (ModuleCat.of (CommRingCat.of 𝕜) V)) :=
    SheafOfModules.Submodule.ι _ with hincdef
  have hS : Scheme.Modules.isFiniteLocallyFree G S :=
    (Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle_isLocallyFreeRankTwo
      𝕜 V hV _ (fun _ => rfl)).choose_spec.1.choose
  set E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf G := ⟨S, hS⟩ with hEdef
  set φ : SheafOfModules.unit G.ringCatSheaf ⟶
      (SheafOfModules.symmetricPower G.sheaf d).obj
        (SheafOfModules.dual (R := G.sheaf) S) :=
    formSection structureMap V S inc d F hF with hφdef
  set N' := Module.Grassmannian.map f N with hN'def
  set W : Submodule B (B ⊗[𝕜] V) := N'.toSubmodule with hWdef
  haveI : Module.Finite B W := inferInstanceAs (Module.Finite B N'.toSubmodule)
  haveI : Module.Projective B W := inferInstanceAs (Module.Projective B N'.toSubmodule)
  obtain ⟨eS, eT, hsq, hnorm⟩ :=
    HodgeAtoms.tautologicalRankTwo_chartPoint_pullback_square hV N' hmem
  set Wfp : (TauCeti.finiteProjectiveModules B).FullSubcategory :=
    ⟨ModuleCat.of (CommRingCat.of B) W,
      TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩ with hWfpdef
  set L : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual B W :=
    { toFun := fun ℓ => (Module.Dual.baseChange B ℓ).comp W.subtype
      map_add' := fun ℓ μ => by ext x; simp
      map_smul' := fun c ℓ => by ext x; simp } with hLdef
  have hN' : W = Submodule.span B
      {∑ i, f (x i) ⊗ₜ[𝕜] b i, ∑ i, f (y i) ⊗ₜ[𝕜] b i} := by
    have h1 : W = Submodule.span B (f.toLinearMap.rTensor V '' N.toSubmodule) :=
      Module.Grassmannian.map_toSubmodule_eq_span f N
    rw [hN, Submodule.span_rTensor_image_span, Set.image_pair] at h1
    rw [h1]
    simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
  have hpolyB : MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap 𝕜 B))
      (fun i => Polynomial.C (f (x i)) + Polynomial.C (f (y i)) * Polynomial.X)
      Fpoly = 0 := by
    have h := congrArg (Polynomial.mapRingHom (f : A →+* B)) hpoly
    rw [map_zero, MvPolynomial.hom_eval₂] at h
    convert h using 2
    · refine RingHom.ext fun r => ?_
      simp only [RingHom.comp_apply, Function.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_C, AlgHom.coe_toRingHom, AlgHom.commutes]
    · funext i
      simp only [Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, AlgHom.coe_toRingHom]
  set sx : B ⊗[𝕜] V := ∑ i, f (x i) ⊗ₜ[𝕜] b i with hsxdef
  set sy : B ⊗[𝕜] V := ∑ i, f (y i) ⊗ₜ[𝕜] b i with hsydef
  have hsxW : sx ∈ W := by
    rw [hN']
    exact Submodule.subset_span (by simp [hsxdef])
  have hsyW : sy ∈ W := by
    rw [hN']
    exact Submodule.subset_span (by simp [hsydef])
  set X : W := ⟨sx, hsxW⟩ with hXdef
  set Y : W := ⟨sy, hsyW⟩ with hYdef
  have hgen : Submodule.span B {X, Y} = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro w
    have hw : w.1 ∈ Submodule.span B {sx, sy} := by
      rw [hsxdef, hsydef, ← hN']
      exact w.2
    obtain ⟨c1, c2, hc⟩ := Submodule.mem_span_pair.mp hw
    exact Submodule.mem_span_pair.mpr ⟨c1, c2, Subtype.ext hc⟩
  have hcoord : ∀ (u : ι → B) (U : W), U.1 = ∑ i, u i ⊗ₜ[𝕜] b i →
      ∀ i, L (b.dualBasis i) U = u i := by
    intro u U hU i
    show (Module.Dual.baseChange B (b.dualBasis i)) U.1 = u i
    rw [hU, map_sum]
    simp only [Module.Dual.baseChange_apply_tmul, Module.Basis.dualBasis_apply,
      Module.Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hX : ∀ i, L (b.dualBasis i) X = f (x i) := hcoord _ X rfl
  have hY : ∀ i, L (b.dualBasis i) Y = f (y i) := hcoord _ Y rfl
  have hlift := (HodgeAtoms.symmetricAlgebraRestrictionEvalLineProjectiveEqZeroIff (A := B)
    (W := W) b d F hF L X Y (fun i => f (x i)) (fun i => f (y i)) hX hY hgen).mp (by
    rw [← hFpoly]
    exact hpolyB)
  have hg : Module.Grassmannian.toSchemeHom N' ≫ structureMap =
      Spec.map (CommRingCat.ofHom (algebraMap 𝕜 B)) :=
    Module.Grassmannian.toSchemeHom_toSpec N'
  have heval := HodgeAtoms.affinePullbackFormSectionEval structureMap E inc d F hF
    (Module.Grassmannian.toSchemeHom N') hg W eS eT hsq hnorm
  set DualW : ModuleCat.{u} (CommRingCat.of B) :=
    ModuleCat.of (CommRingCat.of B) (Module.Dual B W) with hDualWdef
  have hsymm0 := (Equiv.symm_apply_eq _).mpr
    (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_zero
      (tilde (DualW.symmetricPower d))).symm
  have hgen0 : ∀ z : DualW.symmetricPower d, z = 0 →
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        (tilde (DualW.symmetricPower d))).symm
        ((tilde.toOpen (DualW.symmetricPower d) ⊤).hom z) ≫
        (TauCeti.AlgebraicGeometry.tildeSymmetricPowerIso d DualW).hom = 0 := by
    intro z hz
    rw [hz, map_zero]
    exact (congrArg (· ≫ (TauCeti.AlgebraicGeometry.tildeSymmetricPowerIso d DualW).hom)
      hsymm0).trans Limits.zero_comp
  have h0 := heval.trans (hgen0 _ (Subtype.ext hlift))
  have h1 := (Preadditive.IsIso.comp_left_eq_zero
      (Scheme.Modules.pullbackObjUnitIso
        (Module.Grassmannian.toSchemeHom N')).inv _).mp h0
  -- Build the comparison as an Iso (eqToIso / ≪≫), then cancel once on the right.
  let eDual :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finiteProjectiveEquivDualIso
      (CommRingCat.of B) Wfp
  let mid :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso
      (Module.Grassmannian.toSchemeHom N') E).hom.hom
  haveI : IsIso mid :=
    ⟨⟨(TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso
        (Module.Grassmannian.toSchemeHom N') E).inv.hom,
      congrArg (fun h => h.hom)
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso
          (Module.Grassmannian.toSchemeHom N') E).hom_inv_id,
      congrArg (fun h => h.hom)
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso
          (Module.Grassmannian.toSchemeHom N') E).inv_hom_id⟩⟩
  haveI : IsIso eDual.inv.hom :=
    ⟨⟨eDual.hom.hom,
      congrArg (fun h => h.hom) eDual.inv_hom_id,
      congrArg (fun h => h.hom) eDual.hom_inv_id⟩⟩
  haveI : IsIso eS.inv := inferInstance
  haveI : IsIso (CategoryTheory.MonoidalClosed.pre eS.inv) := inferInstance
  haveI : IsIso ((CategoryTheory.MonoidalClosed.pre eS.inv).app
      (𝟙_ (Spec (CommRingCat.of B)).Modules)) := inferInstance
  haveI : IsIso ((Scheme.Modules.pullbackSymmetricPowerComparison
      (Module.Grassmannian.toSchemeHom N') d).app
      (SheafOfModules.dual (R := G.sheaf) E.obj)) := inferInstance
  let eΦ₁ :=
    (eqToIso
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
          (Module.Grassmannian.toSchemeHom N') E.dual).symm) ≪≫
      asIso mid ≪≫
      eqToIso
        (congrArg (SheafOfModules.dual (R := (Spec (CommRingCat.of B)).sheaf))
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
            (Module.Grassmannian.toSchemeHom N') E))
  let eΦ₂ := asIso ((CategoryTheory.MonoidalClosed.pre eS.inv).app
      (𝟙_ (Spec (CommRingCat.of B)).Modules))
  let eΦ₃ := asIso eDual.inv.hom
  let ec₁ := asIso ((Scheme.Modules.pullbackSymmetricPowerComparison
      (Module.Grassmannian.toSchemeHom N') d).app
      (SheafOfModules.dual (R := G.sheaf) E.obj))
  let eComp :=
    ec₁ ≪≫
      (SheafOfModules.symmetricPower (Spec (CommRingCat.of B)).sheaf d).mapIso eΦ₁ ≪≫
      (SheafOfModules.symmetricPower (Spec (CommRingCat.of B)).sheaf d).mapIso eΦ₂ ≪≫
      (SheafOfModules.symmetricPower (Spec (CommRingCat.of B)).sheaf d).mapIso eΦ₃
  have heq :
      eComp.hom =
        (Scheme.Modules.pullbackSymmetricPowerComparison
            (Module.Grassmannian.toSchemeHom N') d).app
          (SheafOfModules.dual (R := G.sheaf) E.obj) ≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of B)).sheaf d).map
          (eqToHom
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                (Module.Grassmannian.toSchemeHom N') E.dual).symm ≫
            mid ≫
            eqToHom
              (congrArg (SheafOfModules.dual (R := (Spec (CommRingCat.of B)).sheaf))
                (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                  (Module.Grassmannian.toSchemeHom N') E))) ≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of B)).sheaf d).map
          ((CategoryTheory.MonoidalClosed.pre eS.inv).app
            (𝟙_ (Spec (CommRingCat.of B)).Modules)) ≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of B)).sheaf d).map
          eDual.inv.hom := by
    change (ec₁ ≪≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of B)).sheaf d).mapIso eΦ₁ ≪≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of B)).sheaf d).mapIso eΦ₂ ≪≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of B)).sheaf d).mapIso eΦ₃).hom = _
    simp only [asIso_hom, Category.assoc]
    rfl
  have h1e := heq.symm ▸ h1
  exact (Iso.cancel_iso_hom_right _ _ eComp).mp
    (h1e.trans (Limits.zero_comp (f := eComp.hom)).symm)
/-- Vanishing of a pulled-back morphism descends from a principal open cover of an
affine scheme: if for each `t` in a spanning family the pullback along
`Spec A[1/t] → Spec A` followed by `p` vanishes, then the pullback along `p` vanishes. -/
private theorem pullback_map_eq_zero_of_away_cover
    {A : Type u} [CommRing A] {X : Scheme.{u}} {M N : X.Modules}
    (p : Spec (CommRingCat.of A) ⟶ X) (φ : M ⟶ N)
    {ι : Type*} (t : ι → A)
    (hcover : iSup (fun i => PrimeSpectrum.basicOpen (t i)) = ⊤)
    (h : ∀ i, (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (t i)))) ≫ p)).map φ = 0) :
    (Scheme.Modules.pullback p).map φ = 0 := by
  refine Stacks.AlgebraicGeometry.Scheme.Modules.hom_eq_zero_of_pullback_ι_map_eq_zero
    (fun i => PrimeSpectrum.basicOpen (t i)) hcover _ ?_
  intro i
  have hstep : (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (t i)))))).map
      ((Scheme.Modules.pullback p).map φ) = 0 :=
    (Stacks.AlgebraicGeometry.Scheme.Modules.pullback_comp_map_eq_zero_iff _ _ φ).mp (h i)
  rw [← AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of A) (t i)]
  exact Stacks.AlgebraicGeometry.Scheme.Modules.pullback_map_eq_zero_of_comp _ _ _ hstep

/-- If the polynomial restriction to `x + T y` vanishes, then the pulled-back section at an `A`-point whose tautological submodule is generated by `x` and `y` vanishes. -/
@[blueprint "incidence_scheme_section_restriction_eval_to_section_zero"]
theorem incidenceScheme_sectionRestriction_evalToSectionZero
    {𝕜 : Type u} [Field 𝕜] {V : Type u} [AddCommGroup V] [Module 𝕜 V]
    (hV : 2 ≤ Module.finrank 𝕜 V)
    (d : ℕ)
    (F : SymmetricAlgebra 𝕜 (Module.Dual 𝕜 V))
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule 𝕜 (Module.Dual 𝕜 V) d)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 V)
    (Fpoly : MvPolynomial ι 𝕜)
    (hFpoly : Fpoly = SymmetricAlgebra.equivMvPolynomial b.dualBasis F) :
    letI : Module.Finite 𝕜 V := Module.finite_of_finrank_pos (by omega)
    let G := Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)
    let S := Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle 𝕜 V hV
    let hS : Scheme.Modules.isFiniteLocallyFree G S := by
      dsimp only [S, Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle]
      exact (Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle_isLocallyFreeRankTwo
        𝕜 V hV _ (fun _ => rfl)).choose_spec.1.choose
    let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf G := ⟨S, hS⟩
    let B := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower G d).obj
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)
    let structureMap := Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)
    let inc : S ⟶ (Scheme.Modules.pullback structureMap).obj
        (tilde (ModuleCat.of (CommRingCat.of 𝕜) V)) :=
      SheafOfModules.Submodule.ι _
    let σ : SheafOfModules.unit G.ringCatSheaf ⟶ B.obj :=
      formSection structureMap V S inc d F hF ≫
        eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower_obj_obj d
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)).symm
    ∀ (A : Type u) [CommRing A] [Algebra 𝕜 A] (x y : ι → A)
      (N : Module.Grassmannian A (A ⊗[𝕜] V) (Module.finrank 𝕜 V - 2)),
      ∀ (hN : N.toSubmodule = Submodule.span A
        {∑ i, x i ⊗ₜ[𝕜] b i, ∑ i, y i ⊗ₜ[𝕜] b i}),
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap 𝕜 A))
          (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) Fpoly = 0 →
        (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N)).map σ = 0 := by
  intro G S hS E Bs structureMap inc σ A _ _ x y N hN hpoly
  haveI : Module.Finite 𝕜 V := Module.finite_of_finrank_pos (by omega)
  suffices hraw : (Scheme.Modules.pullback
      (Module.Grassmannian.toSchemeHom N)).map
        (formSection structureMap V S inc d F hF) = 0 by
    have hmapσ : (Scheme.Modules.pullback
        (Module.Grassmannian.toSchemeHom N)).map
          (formSection structureMap V S inc d F hF ≫
            eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower_obj_obj d
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)).symm) = 0 :=
      ((Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N)).map_comp _ _).trans
        (by rw [hraw, Limits.zero_comp])
    exact hmapσ
  set I : (Fin (Module.finrank 𝕜 V - 2) → V) → Ideal A :=
    fun a => Module.Grassmannian.chartLocus N (fun i => (1 : A) ⊗ₜ[𝕜] a i) with hIdef
  have hcover : iSup (fun p : Σ a, I a => PrimeSpectrum.basicOpen (p.2.1 : A)) = ⊤ := by
    change (⨆ p : Σ a, ↥(I a), PrimeSpectrum.basicOpen (p.2.1 : A)) = ⊤
    rw [PrimeSpectrum.iSup_basicOpen_eq_top_iff]
    have hr : Set.range (fun p : Σ a, ↥(I a) => (p.2.1 : A)) = ⋃ a, (I a : Set A) := by
      ext x
      constructor
      · rintro ⟨⟨a, t⟩, rfl⟩
        exact Set.mem_iUnion.mpr ⟨a, t.2⟩
      · intro hx
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
        exact ⟨⟨a, ⟨x, ha⟩⟩, rfl⟩
    rw [hr, Ideal.span_iUnion]
    simp only [Ideal.span_eq]
    exact Module.Grassmannian.iSup_chartLocus_tmul_eq_top N
  refine pullback_map_eq_zero_of_away_cover (Module.Grassmannian.toSchemeHom N)
    (formSection structureMap V S inc d F hF)
    (fun p : Σ a, I a => (p.2.1 : A)) hcover ?_
  rintro ⟨a, t⟩
  set f : A →ₐ[𝕜] Localization.Away t.1 :=
    IsScalarTower.toAlgHom 𝕜 A (Localization.Away t.1) with hfdef
  have hmem : Module.Grassmannian.map f N ∈
      Module.Grassmannian.chart (Localization.Away t.1)
        (fun i => (1 : Localization.Away t.1) ⊗ₜ[𝕜] a i) := by
    rw [Module.Grassmannian.map_mem_chart_iff]
    exact Ideal.eq_top_of_isUnit_mem _
      (Ideal.mem_map_of_mem (f : A →+* Localization.Away t.1) t.2)
      (IsLocalization.Away.algebraMap_isUnit t.1)
  have haffine := affine_chart_vanishing hV d F hF b Fpoly hFpoly x y N hN hpoly f hmem
  have hcomp : (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (f : A →+* Localization.Away t.1)) ≫
        Module.Grassmannian.toSchemeHom N)).map
        (formSection structureMap V S inc d F hF) = 0 := by
    rw [← Module.Grassmannian.toSchemeHom_map f N]
    exact haffine
  exact hcomp

end HodgeAtoms

