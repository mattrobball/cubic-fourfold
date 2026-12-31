module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_inc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.p5_pair_public.p5Pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_inc.eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_inc.eval_public.chartInc
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
public import TauCeti.Data.Finsupp.Weight
import TauCeti.Topology.Sheaves.Presheaf

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Restricting an affine chart `φ : Spec R ⟶ X` to a closed subscheme `I.subscheme` whose ideal
on `φ.opensRange` corresponds to `J : Ideal R` yields an open immersion `Spec (R ⧸ J) ⟶ I.subscheme`
whose image is `I.subschemeι ⁻¹ᵁ φ.opensRange`. -/
lemma subscheme_chart_of_ideal_eq
    {X : Scheme.{0}} (I : X.IdealSheafData)
    {R : Type} [CommRing R] (φ : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion φ]
    (hAff : IsAffineOpen φ.opensRange) (J : Ideal R)
    (hJ : (I.ideal ⟨φ.opensRange, hAff⟩).map
      ((φ.appLE φ.opensRange ⊤ (by simp) ≫ (Scheme.ΓSpecIso (.of R)).hom).hom) = J) :
    ∃ (φI : Spec (CommRingCat.of (R ⧸ J)) ⟶ I.subscheme) (_ : IsOpenImmersion φI),
      φI ≫ I.subschemeι = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ φ ∧
      φI.opensRange = I.subschemeι ⁻¹ᵁ φ.opensRange := by
  let U : X.affineOpens := ⟨φ.opensRange, hAff⟩
  have hUle : ⊤ ≤ φ ⁻¹ᵁ U.1 := fun x _ => ⟨x, rfl⟩
  haveI : IsIso (φ.appLE U.1 ⊤ hUle) := openImmersion_appLE_isIso φ hUle
  let eΓIso : Γ(X, U.1) ≅ CommRingCat.of R :=
    asIso (φ.appLE U.1 ⊤ hUle) ≪≫ Scheme.ΓSpecIso (.of R)
  let eQuot : Γ(X, U.1) ⧸ I.ideal U ≃+* R ⧸ J :=
    Ideal.quotientEquiv (I.ideal U) J eΓIso.commRingCatIsoToRingEquiv hJ.symm
  let Ucov : I.subschemeCover.I₀ := U
  let fU : Spec (CommRingCat.of (Γ(X, U.1) ⧸ I.ideal U)) ⟶ I.subscheme := I.subschemeCover.f Ucov
  let φI : Spec (CommRingCat.of (R ⧸ J)) ⟶ I.subscheme :=
    Spec.map (CommRingCat.ofHom eQuot.toRingHom) ≫ fU
  haveI : IsIso (Spec.map (CommRingCat.ofHom eQuot.toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso eQuot.toCommRingCatIso.op).hom)
  haveI : IsOpenImmersion fU := I.subschemeCover.map_prop Ucov
  haveI hOpen : IsOpenImmersion φI := inferInstance
  have hComp : φI ≫ I.subschemeι = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ φ := by
    dsimp only [φI]
    rw [Category.assoc]
    have hCovMap : fU ≫ I.subschemeι = I.glueDataObjι U ≫ U.1.ι :=
      I.subschemeCover_map_subschemeι U
    rw [hCovMap]
    have hCharFac : φ = φ.isoOpensRange.hom ≫ U.1.ι := φ.isoOpensRange_hom_ι.symm
    rw [hCharFac, ← Category.assoc (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))]
    erw [← Category.assoc]
    congr 1
    rw [← cancel_mono U.2.isoSpec.hom]
    dsimp only [Scheme.IdealSheafData.glueDataObjι, Scheme.IdealSheafData.glueDataObj]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Spec.map_comp]
    have hIso : φ.isoOpensRange.hom ≫ U.2.isoSpec.hom = Spec.map eΓIso.hom :=
      openImmersion_isoOpensRange_isoSpec φ hAff hUle
    rw [Category.assoc, hIso, ← Spec.map_comp]
    congr 1
  have hRange : φI.opensRange = I.subschemeι ⁻¹ᵁ φ.opensRange := by
    ext x
    change x ∈ Set.range φI ↔ x ∈ I.subschemeι ⁻¹ᵁ φ.opensRange
    rw [← I.opensRange_subschemeCover_map U]
    change x ∈ Set.range (Spec.map (CommRingCat.ofHom eQuot.toRingHom) ≫ fU) ↔
      x ∈ Set.range fU
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨(inv (Spec.map (CommRingCat.ofHom eQuot.toRingHom))) y, ?_⟩
      exact congrArg (fun g : _ ⟶ I.subscheme => g y)
        (IsIso.inv_hom_id_assoc (Spec.map (CommRingCat.ofHom eQuot.toRingHom)) fU)
  exact ⟨φI, hOpen, hComp, hRange⟩

/-- For an affine chart `φ : Spec R ⟶ X` and a prime `p : Spec R`, the vanishing ideal of
`closure {φ p}` on `φ.opensRange` corresponds to `p.asIdeal`, yielding an affine chart
`Spec (R ⧸ p.asIdeal) ⟶ cycleComponent X (φ p)`. -/
lemma cycleComponent_chart
    {X : Scheme.{0}} {R : Type} [CommRing R]
    (φ : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion φ] (p : Spec (CommRingCat.of R)) :
    ∃ (φZ : Spec (CommRingCat.of (R ⧸ p.asIdeal)) ⟶ cycleComponent X (φ p)) (_ : IsOpenImmersion φZ),
      φZ ≫ cycleComponentι X (φ p) = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p.asIdeal)) ≫ φ ∧
      φZ.opensRange = (cycleComponentι X (φ p)) ⁻¹ᵁ φ.opensRange := by
  have hAff : IsAffineOpen φ.opensRange := isAffineOpen_opensRange φ
  exact subscheme_chart_of_ideal_eq
    (Scheme.IdealSheafData.vanishingIdeal ⟨closure {φ p}, isClosed_closure⟩) φ hAff p.asIdeal
    (openImmersion_vanishingIdeal_closure_singleton φ hAff p (by simp))

/-- Pulling back a regular section `s ∈ Γ(W, U)` along a dominant open immersion `φ : Spec R ⟶ W`
with `φ.opensRange ≤ U` preserves orders of vanishing at every point `q : Spec R`. -/
lemma ord_germToFunctionField_eq_spec_ord
    {W : Scheme.{0}} [AlgebraicGeometry.IsIntegral W] [IsLocallyNoetherian W]
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (φ : Spec (CommRingCat.of R) ⟶ W) [IsOpenImmersion φ]
    {U : W.Opens} [Nonempty U] (hLe : ⊤ ≤ φ ⁻¹ᵁ U) (s : Γ(W, U))
    (f : R) (hf : (Scheme.ΓSpecIso (.of R)).hom (φ.appLE U ⊤ hLe s) = f)
    (q : Spec (CommRingCat.of R)) :
    W.ord (W.germToFunctionField U s) (φ q) =
      (Spec (CommRingCat.of R)).ord
        ((Spec (CommRingCat.of R)).germToFunctionField ⊤
          ((Scheme.ΓSpecIso (.of R)).inv f)) q := by
  haveI : IsDominant φ :=
    ⟨φ.isOpenEmbedding.isOpen_range.dense ⟨φ q, Set.mem_range_self q⟩⟩
  rw [← TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap φ (W.germToFunctionField U s) q]
  congr 1
  have hFunc : AlgebraicGeometry.Scheme.Hom.functionFieldMap φ (W.germToFunctionField U s) =
      (Spec (CommRingCat.of R)).germToFunctionField ⊤ (φ.appLE U ⊤ hLe s) := by
    have h := congrArg (fun ψ => ψ s) (Scheme.Hom.germToFunctionField_functionFieldMap φ U)
    simp only [ConcreteCategory.comp_apply] at h
    rw [h]
    exact ((Spec (CommRingCat.of R)).presheaf.germ_res_apply (homOfLE hLe)
      (genericPoint (Spec (CommRingCat.of R))) _ _).symm
  have hInv : φ.appLE U ⊤ hLe s = (Scheme.ΓSpecIso (.of R)).inv f := by
    rw [← hf]
    have hhi := congrArg (fun ψ => ψ (φ.appLE U ⊤ hLe s)) (Scheme.ΓSpecIso (.of R)).hom_inv_id
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using hhi.symm
  rw [hFunc, hInv]

/-- Dehomogenization at any coordinate `s : Fin 6` is injective on homogeneous polynomials of
fixed degree over `ℂ`. -/
lemma dehomog_ne_zero_of_homogeneous_ne_zero
    {d : ℕ} {G : MvPolynomial (Fin 6) ℂ} (hG : G.IsHomogeneous d) (hNe : G ≠ 0) (s : Fin 6) :
    MvPolynomial.aeval (Fin.insertNth s (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X) G ≠ 0 := by
  intro hd0
  apply hNe
  apply MvPolynomial.funext
  intro v
  let P1 : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C
    (fun k : Fin 6 => if k = s then Polynomial.X else Polynomial.C (v k)) G
  have hP1 : ∀ t : ℂ, P1.eval t = MvPolynomial.eval (Function.update v s t) G := fun t => by
    change (Polynomial.evalRingHom t) P1 = _
    dsimp only [P1]
    rw [MvPolynomial.hom_eval₂]
    change MvPolynomial.eval₂ _ _ G = MvPolynomial.eval₂ (RingHom.id ℂ) _ G
    congr 1
    · ext c; simp
    · funext k; by_cases hk : k = s <;> simp [hk]
  have hP1_zero : P1 = 0 := by
    by_contra hne
    have hfin : (P1.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    obtain ⟨t, ht0, htnr⟩ : ∃ t : ℂ, t ≠ 0 ∧ t ∉ (P1.roots.toFinset : Set ℂ) := by
      obtain ⟨t, ht⟩ := (Set.infinite_univ.diff (hfin.union (Set.finite_singleton 0))).nonempty
      exact ⟨t, fun h => ht.2 (Or.inr h), fun h => ht.2 (Or.inl h)⟩
    have hrt : P1.eval t = 0 := by
      rw [hP1 t]
      have hsc := hG.eval_smul t (Fin.insertNth s 1 (fun i : Fin 5 => v (s.succAbove i) / t))
      have hvec : t • Fin.insertNth s (1 : ℂ) (fun i : Fin 5 => v (s.succAbove i) / t) =
          Function.update v s t := by
        funext k
        obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove s k
        · simp [Fin.insertNth_apply_same]
        · simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne, mul_div_cancel₀ _ ht0]
      have hev : MvPolynomial.eval (Fin.insertNth s 1 (fun i : Fin 5 => v (s.succAbove i) / t)) G = 0 := by
        have := congrArg (MvPolynomial.eval (fun i : Fin 5 => v (s.succAbove i) / t)) hd0
        rw [map_zero] at this
        convert this using 1
        change MvPolynomial.aeval _ G = ((MvPolynomial.aeval _).comp (MvPolynomial.aeval _)) G
        congr 1; apply MvPolynomial.algHom_ext; intro k
        obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove s k
        · simp [Fin.insertNth_apply_same]
        · simp [Fin.insertNth_apply_succAbove]
      rw [hvec, hev, mul_zero] at hsc; exact hsc
    exact htnr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hrt))
  have h0 := congrArg (Polynomial.eval (v s)) hP1_zero
  rw [hP1 (v s), Function.update_eq_self, Polynomial.eval_zero] at h0
  exact h0


lemma appLE_eq_of_eq {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) (s : Γ(Y, U)) :
    f.appLE U V hf s = g.appLE U V hg s := by
  subst h; rfl

/-- Pulling back `evalQ` from a subscheme `f : W ⟶ Inc` along an affine chart `φ : Spec R ⟶ W`
satisfying `φ ≫ f = Spec.map ψ ≫ chartInc r s a b` evaluates to `ψ (algebraMap _ _ (dehomog2 r s Q))`. -/
lemma evalQ_pullback_chart
    (F : MvPolynomial (Fin 6) ℂ)
    {W : Scheme.{0}}
    (f : W ⟶ HodgeAtoms.LineIncidence.p5OffDiagonal.toScheme)
    (r s a b : Fin 6)
    {R : Type} [CommRing R] (ψ : Localization.Away (chartMinor r s a b) →+* R)
    (φ : Spec (CommRingCat.of R) ⟶ W)
    (hComp : φ ≫ f = Spec.map (CommRingCat.ofHom ψ) ≫ chartInc r s a b)
    (Q : MvPolynomial (Fin 6 ⊕ Fin 6) ℂ) :
    let P5_std := (standardProjectiveO1 5).1
    let W55 := pullback P5_std.hom P5_std.hom
    let P5 : Scheme.{0} := _root_.ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let openImmP5 : HodgeAtoms.LineIncidence.p5OffDiagonal.toScheme ⟶ Prod :=
      HodgeAtoms.LineIncidence.p5OffDiagonal.ι
    let cmp := standardProjectiveComparison 5
    have hcmp : cmp.hom ≫ toBaseP5 = P5_std.hom := by
      have h1 : cmp.hom ≫ toBaseP5 = Proj.projToSpec (Fin 6) ℂ :=
        IsPullback.isoPullback_hom_fst _
      have hProj : P5_std.hom = Proj.projToSpec (Fin 6) ℂ := by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
        rw [Proj.toSpecCoeff_def]
        rfl
      exact h1.trans hProj.symm
    let cmpW55 : W55 ⟶ Prod :=
      pullback.map P5_std.hom P5_std.hom toBaseP5 toBaseP5 cmp.hom cmp.hom (𝟙 _)
        (by rw [Category.comp_id, hcmp]) (by rw [Category.comp_id, hcmp])
    letI : IsIso cmpW55 := cmpW55_isIso_aux
    let j : HodgeAtoms.LineIncidence.p5OffDiagonal.toScheme ⟶ W55 := openImmP5 ≫ inv cmpW55
    let p₁ : HodgeAtoms.LineIncidence.p5OffDiagonal.toScheme ⟶ P5_std.left :=
      j ≫ pullback.fst P5_std.hom P5_std.hom
    let p₂ : HodgeAtoms.LineIncidence.p5OffDiagonal.toScheme ⟶ P5_std.left :=
      j ≫ pullback.snd P5_std.hom P5_std.hom
    let UchartW : W.Opens := (f ≫ p₁) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓ (f ≫ p₂) ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s
    ∀ (hLe : ⊤ ≤ φ ⁻¹ᵁ UchartW),
      let algW : Algebra ℂ Γ(W, UchartW) :=
        ((W.presheaf.map (homOfLE le_top : UchartW ⟶ ⊤).op).hom.comp
          (((f ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5).app ⊤).hom.comp
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)).toAlgebra
      let evalQW : Γ(W, UchartW) :=
        letI := algW
        MvPolynomial.aeval (Sum.elim
          (fun i => W.presheaf.map (homOfLE inf_le_left).op
            ((f ≫ p₁).app (ProjectiveSpace.U 5 ℂ r) (ProjectiveSpace.xDiv r i)))
          (fun k => W.presheaf.map (homOfLE inf_le_right).op
            ((f ≫ p₂).app (ProjectiveSpace.U 5 ℂ s) (ProjectiveSpace.xDiv s k)))) Q
      (Scheme.ΓSpecIso (.of R)).hom (φ.appLE UchartW ⊤ hLe evalQW) =
        ψ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (Localization.Away (chartMinor r s a b))
          (dehomog2 r s Q)) := by
  intro P5_std W55 P5 toBaseP5 Prod openImmP5 cmp hcmp cmpW55 j p₁ p₂ UchartW hLe algW evalQW
  let Uchart : HodgeAtoms.LineIncidence.p5OffDiagonal.toScheme.Opens :=
    p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓ p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s
  let algInc : Algebra ℂ Γ(HodgeAtoms.LineIncidence.p5OffDiagonal.toScheme, Uchart) :=
    ((HodgeAtoms.LineIncidence.p5OffDiagonal.toScheme.presheaf.map
      (homOfLE le_top : Uchart ⟶ ⊤).op).hom.comp
      (((openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5).app ⊤).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)).toAlgebra
  let evalQInc : Γ(HodgeAtoms.LineIncidence.p5OffDiagonal.toScheme, Uchart) :=
    letI := algInc
    MvPolynomial.aeval (Sum.elim
      (fun i => HodgeAtoms.LineIncidence.p5OffDiagonal.toScheme.presheaf.map
        (homOfLE inf_le_left).op
        (p₁.app (ProjectiveSpace.U 5 ℂ r) (ProjectiveSpace.xDiv r i)))
      (fun k => HodgeAtoms.LineIncidence.p5OffDiagonal.toScheme.presheaf.map
        (homOfLE inf_le_right).op
        (p₂.app (ProjectiveSpace.U 5 ℂ s) (ProjectiveSpace.xDiv s k)))) Q
  -- Step 1: `f.appLE Uchart UchartW le_rfl evalQInc = evalQW`!
  have hfEval : f.appLE Uchart UchartW le_rfl evalQInc = evalQW := by
    letI := algInc
    letI := algW
    have hHom : (f.appLE Uchart UchartW le_rfl).hom.comp
        (MvPolynomial.aeval (R := ℂ) (Sum.elim
          (fun i => HodgeAtoms.LineIncidence.p5OffDiagonal.toScheme.presheaf.map
            (homOfLE inf_le_left).op
            (p₁.app (ProjectiveSpace.U 5 ℂ r) (ProjectiveSpace.xDiv r i)))
          (fun k => HodgeAtoms.LineIncidence.p5OffDiagonal.toScheme.presheaf.map
            (homOfLE inf_le_right).op
            (p₂.app (ProjectiveSpace.U 5 ℂ s) (ProjectiveSpace.xDiv s k))))).toRingHom =
        (MvPolynomial.aeval (R := ℂ) (Sum.elim
          (fun i => W.presheaf.map (homOfLE inf_le_left).op
            ((f ≫ p₁).app (ProjectiveSpace.U 5 ℂ r) (ProjectiveSpace.xDiv r i)))
          (fun k => W.presheaf.map (homOfLE inf_le_right).op
            ((f ≫ p₂).app (ProjectiveSpace.U 5 ℂ s) (ProjectiveSpace.xDiv s k))))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
        change f.appLE Uchart UchartW le_rfl
          (HodgeAtoms.LineIncidence.p5OffDiagonal.toScheme.presheaf.map (homOfLE le_top).op
          ((openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5).app ⊤ ((Scheme.ΓSpecIso (.of ℂ)).inv c))) =
          W.presheaf.map (homOfLE le_top).op
            ((f ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5).app ⊤ ((Scheme.ΓSpecIso (.of ℂ)).inv c))
        have h1 := congrArg (fun g => g ((Scheme.ΓSpecIso (.of ℂ)).inv c))
          (Scheme.Hom.appLE_comp_appLE f (openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)
            ⊤ Uchart UchartW le_top le_rfl)
        simp only [Scheme.Hom.appLE, Category.assoc, ConcreteCategory.comp_apply] at h1
        exact h1
      · rintro (i | k)
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Sum.elim_inl]
          have h1 := congrArg (fun g => g (ProjectiveSpace.xDiv r i))
            (Scheme.Hom.appLE_comp_appLE f p₁ (ProjectiveSpace.U 5 ℂ r) Uchart UchartW inf_le_left le_rfl)
          simp only [Scheme.Hom.appLE, Category.assoc, ConcreteCategory.comp_apply] at h1
          exact h1
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Sum.elim_inr]
          have h1 := congrArg (fun g => g (ProjectiveSpace.xDiv s k))
            (Scheme.Hom.appLE_comp_appLE f p₂ (ProjectiveSpace.U 5 ℂ s) Uchart UchartW inf_le_right le_rfl)
          simp only [Scheme.Hom.appLE, Category.assoc, ConcreteCategory.comp_apply] at h1
          exact h1
    exact RingHom.congr_fun hHom Q
  have hCompApp1 := congrArg (fun g => g evalQInc)
    (Scheme.Hom.appLE_comp_appLE φ f Uchart UchartW ⊤ le_rfl hLe)
  simp only [ConcreteCategory.comp_apply] at hCompApp1
  rw [← hfEval, hCompApp1]
  have hLeChart : ⊤ ≤ chartInc r s a b ⁻¹ᵁ Uchart := fun q _ =>
    (chartInc_properties F).2.2.1 r s a b ⟨q, rfl⟩
  have hAppEq : (φ ≫ f).appLE Uchart ⊤ (hLe.trans (Set.preimage_mono le_rfl)) evalQInc =
      (Spec.map (CommRingCat.ofHom ψ) ≫ chartInc r s a b).appLE Uchart ⊤ (by
        intro q _; exact hLeChart trivial) evalQInc :=
    appLE_eq_of_eq hComp Uchart ⊤ _ _ evalQInc
  have hCompApp2 := congrArg (fun g => g evalQInc)
    (Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom ψ)) (chartInc r s a b) Uchart ⊤ ⊤ hLeChart le_rfl)
  simp only [ConcreteCategory.comp_apply] at hCompApp2
  rw [hAppEq, ← hCompApp2]
  have hBase := (chartInc_properties F).2.2.2.2.1 r s a b Q hLeChart
  have hInv : (chartInc r s a b).appLE Uchart ⊤ hLeChart evalQInc =
      (Scheme.ΓSpecIso (.of (Localization.Away (chartMinor r s a b)))).inv
        (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (Localization.Away (chartMinor r s a b)) (dehomog2 r s Q)) := by
    rw [← hBase]
    exact (congrArg (fun g => g ((chartInc r s a b).appLE Uchart ⊤ hLeChart evalQInc))
      (Scheme.ΓSpecIso (.of (Localization.Away (chartMinor r s a b)))).hom_inv_id).symm
  rw [hInv]
  have hAppTop : ∀ {A B : Scheme.{0}} (f : A ⟶ B) (x : Γ(B, ⊤)),
      f.appLE ⊤ ⊤ le_rfl x = f.appTop x := fun f x => by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]; rfl
  rw [hAppTop]
  have hNat := congrArg
    (fun g : CommRingCat.of (Localization.Away (chartMinor r s a b)) ⟶ _ =>
      g (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) (Localization.Away (chartMinor r s a b)) (dehomog2 r s Q)))
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ))
  simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at hNat
  rw [← hNat]
  exact congrArg (fun g => g (ψ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)
    (Localization.Away (chartMinor r s a b)) (dehomog2 r s Q)))) (Scheme.ΓSpecIso (.of R)).inv_hom_id



end HodgeAtoms.IncidenceChowClass

end
