module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction

import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Localization
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeConjecture.Mathlib.AlgebraicGeometry.Over.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.Topology.Sheaves.Presheaf
import StacksFrontier.AlgebraicGeometry.Smooth.CotangentRestrictNatural
import TauCeti.Algebra.Polynomial.Bivariate.Basic

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms


/-- Topological rectangle step: an open partial homeomorphism `e : X ⇌ B × F` whose first
component is `p` on its source yields a local product chart over `B` with fibre the part of
`V` lying over `p y`. -/
private theorem localProductChart_of_openPartialHomeomorph
    {X B F : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
    {p : X → B} (hp : Continuous p) (y : X)
    (e : OpenPartialHomeomorph X (B × F)) (hy : y ∈ e.source)
    (hfirst : ∀ z ∈ e.source, (e z).1 = p z) :
    ∃ (U : Set B) (V : Set X), IsOpen U ∧ IsOpen V ∧ p y ∈ U ∧ y ∈ V ∧
      ∃ e' : {z : X // z ∈ V ∧ p z ∈ U} ≃ₜ
          {s : B // s ∈ U} × {z : X // z ∈ V ∧ p z = p y},
        (∀ z, ((e' z).1 : B) = p z.1) ∧
        (∀ (s : {s : B // s ∈ U}) (w : {z : X // z ∈ V ∧ p z = p y}),
          p ((e'.symm (s, w)).1) = s.1) := by
  have htarget : e.target ∈ nhds ((e y).1, (e y).2) :=
    e.open_target.mem_nhds (e.map_source hy)
  obtain ⟨U₀, hU₀, W₀, hW₀, hsub⟩ := mem_nhds_prod_iff.mp htarget
  obtain ⟨U, hUsub, hUo, hyU'⟩ := mem_nhds_iff.mp hU₀
  obtain ⟨W, hWsub, hWo, hyW'⟩ := mem_nhds_iff.mp hW₀
  have hUW : U ×ˢ W ⊆ e.target := (Set.prod_mono hUsub hWsub).trans hsub
  have hy1 : (e y).1 = p y := hfirst y hy
  have hyU : p y ∈ U := by rw [← hy1]; exact hyU'
  set V := e.source ∩ ⇑e ⁻¹' (U ×ˢ W) with hVdef
  have hVmem : ∀ z : X, z ∈ V ↔ z ∈ e.source ∧ e z ∈ U ×ˢ W := fun z ↦ Iff.rfl
  have hVo : IsOpen V := by
    rw [hVdef]; exact e.isOpen_inter_preimage (hUo.prod hWo)
  have hyV : y ∈ V := ⟨hy, Set.mk_mem_prod hyU' hyW'⟩
  have hkey : ∀ (s : B) (w : F), s ∈ U → w ∈ W →
      e.symm (s, w) ∈ V ∧ p (e.symm (s, w)) = s := by
    intro s w hs hw
    have hpair : (s, w) ∈ U ×ˢ W := ⟨hs, hw⟩
    have htgt : (s, w) ∈ e.target := hUW hpair
    have hsrc : e.symm (s, w) ∈ e.source := e.map_target htgt
    refine ⟨⟨hsrc, ?_⟩, ?_⟩
    · show e (e.symm (s, w)) ∈ U ×ˢ W
      rw [e.right_inv htgt]; exact hpair
    · rw [← hfirst _ hsrc, e.right_inv htgt]
  have hmemW : ∀ z ∈ V, (e z).2 ∈ W := fun z hz ↦ ((hVmem z).mp hz).2.2
  have hsrcV : ∀ z ∈ V, z ∈ e.source := fun z hz ↦ ((hVmem z).mp hz).1
  -- The fibre over `p y` inside `V` is homeomorphic to `W`.
  let hW : {z : X // z ∈ V ∧ p z = p y} ≃ₜ {w : F // w ∈ W} :=
    { toFun := fun w ↦ ⟨(e w.1).2, hmemW w.1 w.2.1⟩
      invFun := fun w ↦ ⟨e.symm (p y, w.1), (hkey (p y) w.1 hyU w.2).1,
        (hkey (p y) w.1 hyU w.2).2⟩
      left_inv := by
        intro w
        apply Subtype.ext
        show e.symm (p y, (e w.1).2) = w.1
        have htgt : (p y, (e w.1).2) ∈ e.target := hUW ⟨hyU, hmemW w.1 w.2.1⟩
        have h1 : e (e.symm (p y, (e w.1).2)) = e w.1 := by
          rw [e.right_inv htgt]
          exact Prod.ext (by rw [hfirst w.1 (hsrcV w.1 w.2.1), w.2.2]) rfl
        exact e.injOn (e.map_target htgt) (hsrcV w.1 w.2.1) h1
      right_inv := by
        intro w
        apply Subtype.ext
        show (e (e.symm (p y, w.1))).2 = w.1
        rw [e.right_inv (hUW ⟨hyU, w.2⟩)]
      continuous_toFun := by
        exact (continuous_snd.comp
          (e.continuousOn.comp_continuous continuous_subtypeVal
            (fun w ↦ hsrcV w.1 w.2.1))).subtype_mk _
      continuous_invFun := by
        exact (e.continuousOn_symm.comp_continuous
          (continuous_const.prodMk continuous_subtypeVal)
          (fun w ↦ hUW ⟨hyU, w.2⟩)).subtype_mk _ }
  have hhW : ∀ w : {w : F // w ∈ W}, (hW.symm w).1 = e.symm (p y, w.1) :=
    fun w ↦ rfl
  have hcont_toFun : Continuous (fun z : {z : X // z ∈ V ∧ p z ∈ U} ↦
      ((⟨p z.1, z.2.2⟩ : {s : B // s ∈ U}),
        hW.symm ⟨(e z.1).2, hmemW z.1 z.2.1⟩)) :=
    ((hp.comp continuous_subtypeVal).subtype_mk _).prodMk
      (hW.symm.continuous.comp
        ((continuous_snd.comp
          (e.continuousOn.comp_continuous continuous_subtypeVal
            (fun z ↦ hsrcV z.1 z.2.1))).subtype_mk _))
  have hinvU : ∀ q : {s : B // s ∈ U} × {z : X // z ∈ V ∧ p z = p y},
      p (e.symm (q.1.1, (e q.2.1).2)) ∈ U := by
    intro q
    rw [(hkey q.1.1 (e q.2.1).2 q.1.2 (hmemW q.2.1 q.2.2.1)).2]
    exact q.1.2
  have hcont_invFun : Continuous (fun q : {s : B // s ∈ U} ×
        {z : X // z ∈ V ∧ p z = p y} ↦
      (⟨e.symm (q.1.1, (e q.2.1).2),
        (hkey q.1.1 (e q.2.1).2 q.1.2 (hmemW q.2.1 q.2.2.1)).1,
        hinvU q⟩ : {z : X // z ∈ V ∧ p z ∈ U})) :=
    (e.continuousOn_symm.comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_snd.comp
          (e.continuousOn.comp_continuous
            (continuous_subtypeVal.comp continuous_snd)
            (fun q ↦ hsrcV q.2.1 q.2.2.1))))
      (fun q ↦ hUW ⟨q.1.2, hmemW q.2.1 q.2.2.1⟩)).subtype_mk _
  refine ⟨U, V, hUo, hVo, hyU, hyV,
    { toFun := fun z ↦ ((⟨p z.1, z.2.2⟩ : {s : B // s ∈ U}),
        hW.symm ⟨(e z.1).2, hmemW z.1 z.2.1⟩)
      invFun := fun q ↦ ⟨e.symm (q.1.1, (e q.2.1).2),
        (hkey q.1.1 (e q.2.1).2 q.1.2 (hmemW q.2.1 q.2.2.1)).1,
        hinvU q⟩
      left_inv := by
        intro z
        apply Subtype.ext
        show e.symm (p z.1, (e (hW.symm ⟨(e z.1).2, hmemW z.1 z.2.1⟩).1).2) = z.1
        rw [hhW]
        have htgt : (p y, (e z.1).2) ∈ e.target := hUW ⟨hyU, hmemW z.1 z.2.1⟩
        rw [e.right_inv htgt]
        have hpair : (p z.1, (e z.1).2) = e z.1 :=
          Prod.ext (hfirst z.1 (hsrcV z.1 z.2.1)).symm rfl
        rw [hpair]
        exact e.left_inv (hsrcV z.1 z.2.1)
      right_inv := by
        intro q
        apply Prod.ext
        · apply Subtype.ext
          show p (e.symm (q.1.1, (e q.2.1).2)) = q.1.1
          exact (hkey q.1.1 (e q.2.1).2 q.1.2 (hmemW q.2.1 q.2.2.1)).2
        · apply Subtype.ext
          show (hW.symm ⟨(e (e.symm (q.1.1, (e q.2.1).2))).2,
            hmemW _ (hkey q.1.1 (e q.2.1).2 q.1.2 (hmemW q.2.1 q.2.2.1)).1⟩).1
              = q.2.1
          have htgt : (q.1.1, (e q.2.1).2) ∈ e.target :=
            hUW ⟨q.1.2, hmemW q.2.1 q.2.2.1⟩
          simp only [hhW, e.right_inv htgt]
          have htgt2 : (p y, (e q.2.1).2) ∈ e.target :=
            hUW ⟨hyU, hmemW q.2.1 q.2.2.1⟩
          apply e.injOn (e.map_target htgt2) (hsrcV q.2.1 q.2.2.1)
          rw [e.right_inv htgt2]
          exact Prod.ext (by rw [hfirst q.2.1 (hsrcV q.2.1 q.2.2.1), q.2.2.2]) rfl
      continuous_toFun := hcont_toFun
      continuous_invFun := hcont_invFun }, fun z ↦ rfl, ?_⟩
  intro s w
  show p (e.symm (s.1, (e w.1).2)) = s.1
  exact (hkey s.1 (e w.1).2 s.2 (hmemW w.1 w.2.1)).2


/-- Restriction of complex points along an étale map of complex algebras is a local
homeomorphism. This is the relative form of the standard étale chart: at a point, an étale
algebra is standard étale after a principal localization, and the defining equation is
solved for its distinguished variable by the implicit function theorem, with the finitely
many coefficients of that equation as parameters. -/
private theorem etale_isLocalHomeomorph_restrict
    {A T : Type} [CommRing A] [CommRing T] [Algebra ℂ A] [Algebra ℂ T]
    [Algebra A T] [IsScalarTower ℂ A T] [Algebra.Etale A T] :
    @IsLocalHomeomorph (T →ₐ[ℂ] ℂ) (A →ₐ[ℂ] ℂ)
      (ComplexPoint.affineAlgebraHomTopology T) (ComplexPoint.affineAlgebraHomTopology A)
      (fun u ↦ u.comp (IsScalarTower.toAlgHom ℂ A T)) := by
  classical
  have hevT : ∀ t : T, Continuous (fun u : T →ₐ[ℂ] ℂ ↦ u t) :=
    fun t ↦ ComplexPoint.continuous_affineAlgebraHom_apply T t
  have hevA : ∀ a : A, Continuous (fun v : A →ₐ[ℂ] ℂ ↦ v a) :=
    fun a ↦ ComplexPoint.continuous_affineAlgebraHom_apply A a
  -- Evaluating a polynomial in the varying algebra homomorphisms and a scalar.
  have hevalSum : ∀ (p : Polynomial A) (v : A →ₐ[ℂ] ℂ) (x : ℂ),
      Polynomial.eval₂ v.toRingHom x p =
        ∑ i ∈ p.support, v (p.coeff i) * x ^ i := by
    intro p v x
    rw [Polynomial.eval₂_eq_sum_range]
    symm
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_range]
      exact lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i hi) (Nat.lt_succ_self _)
    · intro i _ hi
      simp only [Polynomial.mem_support_iff, not_not] at hi
      rw [hi]; simp
  have hevalCont : ∀ p : Polynomial A,
      Continuous (fun q : (A →ₐ[ℂ] ℂ) × ℂ ↦ Polynomial.eval₂ q.1.toRingHom q.2 p) := by
    intro p
    have h : (fun q : (A →ₐ[ℂ] ℂ) × ℂ ↦ Polynomial.eval₂ q.1.toRingHom q.2 p) =
        fun q ↦ ∑ i ∈ p.support, q.1 (p.coeff i) * q.2 ^ i :=
      funext fun q ↦ hevalSum p q.1 q.2
    rw [h]
    apply continuous_finsetSum
    intro i _
    exact ((hevA _).comp continuous_fst).mul (continuous_snd.pow _)
  apply IsLocalHomeomorph.mk
  intro u
  let Q : Ideal T := RingHom.ker u.toRingHom
  let : Q.IsPrime := RingHom.ker_isPrime u.toRingHom
  let : Algebra.IsEtaleAt A Q := by
    have : Algebra.FormallyEtale T (Localization.AtPrime Q) :=
      Algebra.FormallyEtale.of_isLocalization Q.primeCompl
    exact Algebra.FormallyEtale.comp A T (Localization.AtPrime Q)
  obtain ⟨f, hfQ, hfstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) Q
  have hfu : u f ≠ 0 := by simpa [Q, RingHom.mem_ker] using hfQ
  letI : Algebra.IsStandardEtale A (Localization.Away f) := hfstd
  obtain ⟨Pr⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation
    (R := A) (S := Localization.Away f)
  let uAway : Localization.Away f →ₐ[ℂ] ℂ :=
    (ComplexAlgHom.localizationAwayAlgHomHomeomorph T f).symm ⟨u, hfu⟩
  have huAway : ∀ t : T, uAway (algebraMap T (Localization.Away f) t) = u t := by
    intro t
    exact ComplexAlgHom.nonvanishingAlgHomExtension_algebraMap T f ⟨u, hfu⟩ t
  have huAwayMap : ComplexAlgHom.localizationAwayAlgHomMap T f uAway = u := by
    ext t
    exact huAway t
  -- HasMap equations for every complex point of the standard étale localization.
  have hwHas : ∀ w : Localization.Away f →ₐ[ℂ] ℂ,
      Polynomial.eval₂ (w.comp (IsScalarTower.toAlgHom ℂ A _)).toRingHom (w Pr.x) Pr.f = 0 ∧
        Polynomial.eval₂ (w.comp (IsScalarTower.toAlgHom ℂ A _)).toRingHom (w Pr.x) Pr.g ≠ 0 ∧
        Polynomial.eval₂ (w.comp (IsScalarTower.toAlgHom ℂ A _)).toRingHom (w Pr.x)
          Pr.f.derivative ≠ 0 := by
    intro w
    letI : Algebra A ℂ :=
      (w.comp (IsScalarTower.toAlgHom ℂ A _)).toRingHom.toAlgebra
    let wA : Localization.Away f →ₐ[A] ℂ :=
      { toRingHom := w.toRingHom
        commutes' := fun a ↦ rfl }
    have hHas : Pr.P.HasMap (w Pr.x) := Pr.hasMap.map wA
    refine ⟨?_, ?_, ?_⟩
    · simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hHas.1
    · simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra, isUnit_iff_ne_zero] using
        hHas.2
    · simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra, isUnit_iff_ne_zero] using
        hHas.isUnit_derivative_f
  have hevAway : ∀ t : Localization.Away f,
      Continuous (fun w : Localization.Away f →ₐ[ℂ] ℂ ↦ w t) :=
    fun t ↦ ComplexPoint.continuous_affineAlgebraHom_apply (Localization.Away f) t
  set v0 : A →ₐ[ℂ] ℂ := uAway.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))
    with hv0def
  set x0 : ℂ := uAway Pr.x with hx0def
  -- The point of the localization determined by a base point and a root of the equation.
  have ptOf_exists : ∀ (v : A →ₐ[ℂ] ℂ) (x : ℂ),
      Polynomial.eval₂ v.toRingHom x Pr.f = 0 →
      Polynomial.eval₂ v.toRingHom x Pr.g ≠ 0 →
      ∃ w : Localization.Away f →ₐ[ℂ] ℂ,
        w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f)) = v ∧
        w Pr.x = x ∧
        ∀ (s : Localization.Away f) (Q : Polynomial (Polynomial A)),
          Ideal.Quotient.mk _ Q = Pr.equivRing s →
          w s = Polynomial.eval₂ (Polynomial.eval₂RingHom v.toRingHom x)
            ((Polynomial.eval₂ v.toRingHom x Pr.g)⁻¹) Q := by
    intro v x hf hg
    letI : Algebra A ℂ := v.toRingHom.toAlgebra
    haveI : IsScalarTower ℂ A ℂ :=
      IsScalarTower.of_algebraMap_eq fun c ↦ by
        simp only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        exact (v.commutes c).symm
    have hHas' : Pr.P.HasMap x := by
      rw [StandardEtalePair.HasMap]
      constructor
      · simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hf
      · simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra, isUnit_iff_ne_zero] using hg
    refine ⟨((Pr.P.lift x hHas').comp Pr.equivRing.toAlgHom).restrictScalars ℂ, ?_, ?_, ?_⟩
    · ext a
      simp [AlgEquiv.commutes, RingHom.algebraMap_toAlgebra]
    · simp
    · intro s Q hQ
      have h1 : ((Pr.P.lift x hHas').comp Pr.equivRing.toAlgHom).restrictScalars ℂ s =
          Pr.P.lift x hHas' (Pr.equivRing s) := rfl
      rw [h1, ← hQ]
      have hring : (Polynomial.aeval x).toRingHom =
          Polynomial.eval₂RingHom v.toRingHom x := by
        apply RingHom.ext
        intro p
        show Polynomial.aeval x p = Polynomial.eval₂ v.toRingHom x p
        simp [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra, AlgHom.coe_toRingHom]
      have hunit : ((hHas'.2.unit⁻¹ : ℂˣ) : ℂ) =
          (Polynomial.eval₂ v.toRingHom x Pr.g)⁻¹ := by
        simp [IsUnit.unit_spec, Polynomial.aeval_def, RingHom.algebraMap_toAlgebra]
      simp only [StandardEtalePair.lift]
      show Polynomial.aevalAeval x ((hHas'.2.unit⁻¹ : ℂˣ) : ℂ) Q = _
      rw [Polynomial.aevalAeval_eq_eval₂, hring, hunit]
  let ptOf : ∀ (v : A →ₐ[ℂ] ℂ) (x : ℂ),
      Polynomial.eval₂ v.toRingHom x Pr.f = 0 →
      Polynomial.eval₂ v.toRingHom x Pr.g ≠ 0 →
      (Localization.Away f →ₐ[ℂ] ℂ) :=
    fun v x hf hg ↦ Classical.choose (ptOf_exists v x hf hg)
  have ptOf_restrict : ∀ (v : A →ₐ[ℂ] ℂ) (x : ℂ) (hf hg),
      (ptOf v x hf hg).comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f)) = v :=
    fun v x hf hg ↦ (Classical.choose_spec (ptOf_exists v x hf hg)).1
  have ptOf_x : ∀ (v : A →ₐ[ℂ] ℂ) (x : ℂ) (hf hg), ptOf v x hf hg Pr.x = x :=
    fun v x hf hg ↦ (Classical.choose_spec (ptOf_exists v x hf hg)).2.1
  have ptOf_apply : ∀ (v : A →ₐ[ℂ] ℂ) (x : ℂ) (hf hg) (s : Localization.Away f)
      (Q : Polynomial (Polynomial A)), Ideal.Quotient.mk _ Q = Pr.equivRing s →
      ptOf v x hf hg s = Polynomial.eval₂ (Polynomial.eval₂RingHom v.toRingHom x)
        ((Polynomial.eval₂ v.toRingHom x Pr.g)⁻¹) Q :=
    fun v x hf hg s Q hQ ↦
      (Classical.choose_spec (ptOf_exists v x hf hg)).2.2 s Q hQ
  -- Two points of the localization with the same base point and root value agree.
  have huniq : ∀ (p q : Localization.Away f →ₐ[ℂ] ℂ),
      p.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f)) =
        q.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f)) →
      p Pr.x = q Pr.x → p = q := by
    intro p q hpq hx
    letI : Algebra A ℂ :=
      (p.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))).toRingHom.toAlgebra
    let pA : Localization.Away f →ₐ[A] ℂ :=
      { toRingHom := p.toRingHom
        commutes' := fun a ↦ rfl }
    let qA : Localization.Away f →ₐ[A] ℂ :=
      { toRingHom := q.toRingHom
        commutes' := fun a ↦ by
          have ha := DFunLike.congr_fun hpq a
          simpa [RingHom.algebraMap_toAlgebra, IsScalarTower.toAlgHom_apply] using ha.symm }
    have hEq : pA = qA := Pr.hom_ext hx
    refine AlgHom.ext fun s ↦ congrArg (fun F : Localization.Away f →ₐ[A] ℂ ↦ F s) hEq
  -- The defining equation, with the finitely many coefficients as parameters.
  set coeffs : Finset A :=
    (Pr.f.support.image fun i ↦ Pr.f.coeff i) ∪ (Pr.g.support.image fun i ↦ Pr.g.coeff i) ∪
      (Pr.f.derivative.support.image fun i ↦ Pr.f.derivative.coeff i) with hcoeffsdef
  have hcoeff_f : ∀ i ∈ Pr.f.support, Pr.f.coeff i ∈ coeffs :=
    fun i hi ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
  have hcoeff_g : ∀ i ∈ Pr.g.support, Pr.g.coeff i ∈ coeffs :=
    fun i hi ↦ Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hi))
  set coeffOf : (A →ₐ[ℂ] ℂ) → (↥coeffs → ℂ) := fun v j ↦ v j.1 with hcoeffOfdef
  set Φ : (↥coeffs → ℂ) × ℂ → ℂ := fun cx ↦
    ∑ i : ↥Pr.f.support, cx.1 ⟨Pr.f.coeff i.1, hcoeff_f i.1 i.2⟩ * cx.2 ^ i.1 with hΦdef
  have hΦeval : ∀ (v : A →ₐ[ℂ] ℂ) (x : ℂ),
      Φ (coeffOf v, x) = Polynomial.eval₂ v.toRingHom x Pr.f := by
    intro v x
    rw [hevalSum]
    show (∑ i : ↥Pr.f.support, coeffOf v ⟨Pr.f.coeff i.1, hcoeff_f i.1 i.2⟩ * x ^ i.1) =
      ∑ i ∈ Pr.f.support, v (Pr.f.coeff i) * x ^ i
    simp only [hcoeffOfdef]
    rw [Finset.sum_coe_sort Pr.f.support (fun i ↦ v (Pr.f.coeff i) * x ^ i)]
  have hΦdiff : ContDiffAt ℂ ⊤ Φ (coeffOf v0, x0) := by
    rw [hΦdef]
    apply ContDiffAt.sum
    intro i _
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ↥coeffs ↦ ℂ)
      ⟨Pr.f.coeff i.1, hcoeff_f i.1 i.2⟩).comp
        (ContinuousLinearMap.fst ℂ (↥coeffs → ℂ) ℂ)).contDiff.contDiffAt).mul
      (((ContinuousLinearMap.snd ℂ (↥coeffs → ℂ) ℂ).contDiff.contDiffAt).pow _)
  have hderiv_ne : Polynomial.eval₂ v0.toRingHom x0 Pr.f.derivative ≠ 0 :=
    (hwHas uAway).2.2
  have hderiv_inr : fderiv ℂ Φ (coeffOf v0, x0) ∘L
        ContinuousLinearMap.inr ℂ (↥coeffs → ℂ) ℂ =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (Polynomial.eval₂ v0.toRingHom x0 Pr.f.derivative) := by
    have hins : HasFDerivAt (fun t : ℂ ↦ (coeffOf v0, t))
        (ContinuousLinearMap.inr ℂ (↥coeffs → ℂ) ℂ) x0 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have hchain := ((hΦdiff.differentiableAt (by simp)).hasFDerivAt).comp x0 hins
    have hpoly : HasFDerivAt (fun t : ℂ ↦ Polynomial.eval₂ v0.toRingHom t Pr.f)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (Polynomial.eval₂ v0.toRingHom x0 Pr.f.derivative)) x0 := by
      have h := (Pr.f.map v0.toRingHom).hasFDerivAt x0
      simpa [Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map] using h
    have hchain' : HasFDerivAt (fun t : ℂ ↦ Polynomial.eval₂ v0.toRingHom t Pr.f)
        (fderiv ℂ Φ (coeffOf v0, x0) ∘L ContinuousLinearMap.inr ℂ (↥coeffs → ℂ) ℂ) x0 :=
      hchain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ (hΦeval v0 t).symm)
    exact hchain'.unique hpoly
  have hinv : (fderiv ℂ Φ (coeffOf v0, x0) ∘L
      ContinuousLinearMap.inr ℂ (↥coeffs → ℂ) ℂ).IsInvertible := by
    rw [hderiv_inr]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (Polynomial.eval₂ v0.toRingHom x0 Pr.f.derivative)⁻¹)
    · ext x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.one_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_assoc]
      rw [show (Polynomial.eval₂ v0.toRingHom x0 Pr.f.derivative)⁻¹ *
          Polynomial.eval₂ v0.toRingHom x0 Pr.f.derivative = 1 from
        inv_mul_cancel₀ hderiv_ne, mul_one]
    · ext x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.one_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_assoc]
      rw [show Polynomial.eval₂ v0.toRingHom x0 Pr.f.derivative *
          (Polynomial.eval₂ v0.toRingHom x0 Pr.f.derivative)⁻¹ = 1 from
        mul_inv_cancel₀ hderiv_ne, mul_one]
  set φdata := (hΦdiff.hasStrictFDerivAt (hΦdiff.differentiableAt (by simp)).hasFDerivAt
    (by simp)).implicitFunctionDataOfProdDomain hinv with hφdatadef
  set E := φdata.toOpenPartialHomeomorph with hEdef
  have hEapply : ∀ cx, E cx = (Φ cx, cx.1) := by
    intro cx
    simp [hEdef, hφdatadef, ImplicitFunctionData.toOpenPartialHomeomorph_apply]
  have hEcenter : (coeffOf v0, x0) ∈ E.source := by
    have h := φdata.pt_mem_toOpenPartialHomeomorph_source
    rw [hEdef]
    have hpt : φdata.pt = (coeffOf v0, x0) := by
      simp [hφdatadef]
    rw [hpt] at h
    exact h
  set Gval : (A →ₐ[ℂ] ℂ) → ℂ → ℂ := fun v x ↦
    ∑ i ∈ Pr.g.support, v (Pr.g.coeff i) * x ^ i with hGvaldef
  have hGval : ∀ (v : A →ₐ[ℂ] ℂ) (x : ℂ),
      Gval v x = Polynomial.eval₂ v.toRingHom x Pr.g :=
    fun v x ↦ (hevalSum Pr.g v x).symm
  set φsol : (A →ₐ[ℂ] ℂ) → ℂ := fun v ↦ (E.symm (0, coeffOf v)).2 with hφsoldef
  have hφsol_mem : ∀ (v : A →ₐ[ℂ] ℂ), (0, coeffOf v) ∈ E.target →
      (coeffOf v, φsol v) ∈ E.source ∧ Φ (coeffOf v, φsol v) = 0 := by
    intro v hv
    have h2 := E.right_inv hv
    rw [hEapply] at h2
    have heq : (coeffOf v, φsol v) = E.symm (0, coeffOf v) := by
      apply Prod.ext
      · exact (congrArg Prod.snd h2).symm
      · rfl
    refine ⟨?_, ?_⟩
    · rw [heq]; exact E.map_target hv
    · rw [heq]; exact congrArg Prod.fst h2
  set targetAway : Set (A →ₐ[ℂ] ℂ) :=
    {v | (0, coeffOf v) ∈ E.target ∧ Gval v (φsol v) ≠ 0} with htgtdef
  set sourceAway : Set (Localization.Away f →ₐ[ℂ] ℂ) :=
    {w | (coeffOf (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))), w Pr.x) ∈
        E.source ∧
      Gval (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))) (w Pr.x) ≠ 0}
    with hsrcdef
  have hgood : ∀ (v : A →ₐ[ℂ] ℂ) (hv : v ∈ targetAway),
      Polynomial.eval₂ v.toRingHom (φsol v) Pr.f = 0 ∧
        Polynomial.eval₂ v.toRingHom (φsol v) Pr.g ≠ 0 := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := hv
    refine ⟨?_, ?_⟩
    · rw [← hΦeval v (φsol v)]; exact (hφsol_mem v hv1).2
    · rw [← hGval v (φsol v)]; exact hv2
  let invFunAway : (A →ₐ[ℂ] ℂ) → (Localization.Away f →ₐ[ℂ] ℂ) := fun v ↦
    if hv : v ∈ targetAway then ptOf v (φsol v) (hgood v hv).1 (hgood v hv).2 else uAway
  have hinvFunAway_of_mem : ∀ (v : A →ₐ[ℂ] ℂ) (hv : v ∈ targetAway),
      invFunAway v = ptOf v (φsol v) (hgood v hv).1 (hgood v hv).2 :=
    fun v hv ↦ dif_pos hv
  have hφsol_of_source : ∀ w ∈ sourceAway,
      φsol (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))) = w Pr.x := by
    intro w hw
    obtain ⟨hw1, -⟩ := hw
    have hEw : E (coeffOf (w.comp (IsScalarTower.toAlgHom ℂ A _)), w Pr.x) =
        (0, coeffOf (w.comp (IsScalarTower.toAlgHom ℂ A _))) := by
      rw [hEapply]
      apply Prod.ext
      · rw [hΦeval]; exact (hwHas w).1
      · rfl
    have hleft := E.left_inv hw1
    rw [hEw] at hleft
    exact congrArg Prod.snd hleft
  have hmap_source : ∀ w ∈ sourceAway,
      (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))) ∈ targetAway := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := hw
    refine ⟨?_, ?_⟩
    · have hEw : E (coeffOf (w.comp (IsScalarTower.toAlgHom ℂ A _)), w Pr.x) =
          (0, coeffOf (w.comp (IsScalarTower.toAlgHom ℂ A _))) := by
        rw [hEapply]
        apply Prod.ext
        · rw [hΦeval]; exact (hwHas w).1
        · rfl
      rw [← hEw]; exact E.map_source hw1
    · rw [hφsol_of_source w ⟨hw1, hw2⟩, hGval]; exact (hwHas w).2.1
  have hmap_target : ∀ v ∈ targetAway, invFunAway v ∈ sourceAway := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := hv
    rw [hinvFunAway_of_mem v ⟨hv1, hv2⟩]
    have h1 : (ptOf v (φsol v) (hgood v ⟨hv1, hv2⟩).1
        (hgood v ⟨hv1, hv2⟩).2).comp
        (IsScalarTower.toAlgHom ℂ A (Localization.Away f)) = v :=
      ptOf_restrict v (φsol v) (hgood v ⟨hv1, hv2⟩).1 (hgood v ⟨hv1, hv2⟩).2
    have h2 : ptOf v (φsol v) (hgood v ⟨hv1, hv2⟩).1 (hgood v ⟨hv1, hv2⟩).2 Pr.x =
        φsol v :=
      ptOf_x v (φsol v) (hgood v ⟨hv1, hv2⟩).1 (hgood v ⟨hv1, hv2⟩).2
    refine ⟨?_, ?_⟩
    · rw [h1, h2]; exact (hφsol_mem v hv1).1
    · rw [h1, h2]; exact hv2
  have hleft : ∀ w ∈ sourceAway,
      invFunAway (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))) = w := by
    intro w hw
    rw [hinvFunAway_of_mem _ (hmap_source w hw)]
    apply huniq
    · exact ptOf_restrict (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f)))
        (φsol (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))))
        (hgood _ (hmap_source w hw)).1 (hgood _ (hmap_source w hw)).2
    · have h2 : ptOf (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f)))
          (φsol (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))))
          (hgood _ (hmap_source w hw)).1 (hgood _ (hmap_source w hw)).2 Pr.x =
          φsol (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))) :=
        ptOf_x (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f)))
          (φsol (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))))
          (hgood _ (hmap_source w hw)).1 (hgood _ (hmap_source w hw)).2
      rw [h2]; exact hφsol_of_source w hw
  have hright : ∀ v ∈ targetAway,
      (invFunAway v).comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f)) = v := by
    intro v hv
    rw [hinvFunAway_of_mem v hv]
    exact ptOf_restrict v (φsol v) (hgood v hv).1 (hgood v hv).2
  have hcont_coeffOf : Continuous coeffOf := by
    apply continuous_pi
    intro j
    exact hevA j.1
  have hcont_coeffOf_comp : Continuous
      (fun w : Localization.Away f →ₐ[ℂ] ℂ ↦
        coeffOf (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f)))) := by
    apply continuous_pi
    intro j
    exact hevAway (algebraMap A (Localization.Away f) j.1)
  have hcont_Gsrc : Continuous
      (fun w : Localization.Away f →ₐ[ℂ] ℂ ↦
        Gval (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))) (w Pr.x)) := by
    rw [hGvaldef]
    apply continuous_finsetSum
    intro i _
    exact (hevAway (algebraMap A (Localization.Away f) (Pr.g.coeff i))).mul
      ((hevAway Pr.x).pow _)
  have hopen_source : IsOpen sourceAway := by
    have h1 : IsOpen ((fun w : Localization.Away f →ₐ[ℂ] ℂ ↦
        (coeffOf (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))), w Pr.x)) ⁻¹'
        E.source) :=
      E.open_source.preimage (hcont_coeffOf_comp.prodMk (hevAway Pr.x))
    have h2 : IsOpen ((fun w : Localization.Away f →ₐ[ℂ] ℂ ↦
        Gval (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))) (w Pr.x)) ⁻¹'
        {0}ᶜ) :=
      isOpen_compl_singleton.preimage hcont_Gsrc
    have heq : sourceAway =
        (fun w : Localization.Away f →ₐ[ℂ] ℂ ↦
          (coeffOf (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))), w Pr.x)) ⁻¹'
          E.source ∩
        (fun w : Localization.Away f →ₐ[ℂ] ℂ ↦
          Gval (w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))) (w Pr.x)) ⁻¹'
          {0}ᶜ := by
      ext w
      simp [hsrcdef]
    rw [heq]
    exact h1.inter h2
  set t0 : Set (A →ₐ[ℂ] ℂ) := {v | (0, coeffOf v) ∈ E.target} with ht0def
  have ht0open : IsOpen t0 :=
    E.open_target.preimage (continuous_const.prodMk hcont_coeffOf)
  have hφsol_cont : ContinuousOn φsol t0 := by
    have hc : ContinuousOn (fun v ↦ E.symm (0, coeffOf v)) t0 :=
      E.continuousOn_invFun.comp (continuous_const.prodMk hcont_coeffOf).continuousOn
        (fun v hv ↦ hv)
    exact continuous_snd.comp_continuousOn hc
  have hGcont_t0 : ContinuousOn (fun v ↦ Gval v (φsol v)) t0 := by
    rw [hGvaldef]
    apply continuousOn_finsetSum
    intro i _
    exact (hevA _).continuousOn.mul (hφsol_cont.pow _)
  have hopen_target : IsOpen targetAway := by
    have heq : targetAway = t0 ∩ (fun v ↦ Gval v (φsol v)) ⁻¹' {0}ᶜ := by
      ext v
      simp [htgtdef, ht0def]
    rw [heq]
    exact hGcont_t0.isOpen_inter_preimage ht0open isOpen_compl_singleton
  have hcont_toFunOn : ContinuousOn
      (fun w ↦ w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))) sourceAway := by
    rw [continuousOn_iff_continuous_restrict, continuous_induced_rng]
    apply continuous_pi
    intro a
    exact continuousOn_iff_continuous_restrict.mp
      (hevAway (algebraMap A (Localization.Away f) a)).continuousOn
  have hbiv : ∀ Q : Polynomial (Polynomial A), Continuous
      (fun p : (A →ₐ[ℂ] ℂ) × ℂ × ℂ ↦
        Polynomial.eval₂ (Polynomial.eval₂RingHom p.1.toRingHom p.2.1) p.2.2 Q) := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ h1 h2 =>
      convert h1.add h2 using 1
      funext p
      simp [Polynomial.eval₂_add]
    | monomial k a =>
      have heq : (fun p : (A →ₐ[ℂ] ℂ) × ℂ × ℂ ↦
          Polynomial.eval₂ (Polynomial.eval₂RingHom p.1.toRingHom p.2.1) p.2.2
            (Polynomial.monomial k a)) =
          fun p ↦ Polynomial.eval₂ p.1.toRingHom p.2.1 a * p.2.2 ^ k := by
        funext p
        simp [Polynomial.eval₂_monomial]
      rw [heq]
      exact ((hevalCont a).comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).mul
        ((continuous_snd.comp continuous_snd).pow k)
  have hcont_invFunOn_pi : ∀ s : Localization.Away f,
      ContinuousOn (fun v ↦ invFunAway v s) targetAway := by
    intro s
    obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective (Pr.equivRing s)
    have hφt : ContinuousOn φsol targetAway :=
      hφsol_cont.mono (fun v hv ↦ hv.1)
    have hGt : ContinuousOn (fun v ↦ Gval v (φsol v)) targetAway :=
      hGcont_t0.mono (fun v hv ↦ hv.1)
    have hinvG : ContinuousOn
        (fun v ↦ (Polynomial.eval₂ v.toRingHom (φsol v) Pr.g)⁻¹) targetAway :=
      (hGt.congr (fun v _ ↦ (hGval v (φsol v)).symm)).inv₀ (fun v hv ↦ by
        rw [← hGval v (φsol v)]; exact hv.2)
    have hcont_eval : ContinuousOn
        (fun v ↦ Polynomial.eval₂ (Polynomial.eval₂RingHom v.toRingHom (φsol v))
          ((Polynomial.eval₂ v.toRingHom (φsol v) Pr.g)⁻¹) Q) targetAway := by
      apply ContinuousOn.comp (hbiv Q).continuousOn
        (continuousOn_id.prodMk (hφt.prodMk hinvG)) (fun v _ ↦ Set.mem_univ _)
    apply hcont_eval.congr
    intro v hv
    show invFunAway v s =
      Polynomial.eval₂ (Polynomial.eval₂RingHom v.toRingHom (φsol v))
        ((Polynomial.eval₂ v.toRingHom (φsol v) Pr.g)⁻¹) Q
    rw [hinvFunAway_of_mem v hv]
    exact ptOf_apply v (φsol v) (hgood v hv).1 (hgood v hv).2 s Q hQ
  have hcont_invFunOn : ContinuousOn invFunAway targetAway := by
    rw [continuousOn_iff_continuous_restrict, continuous_induced_rng]
    apply continuous_pi
    intro s
    exact continuousOn_iff_continuous_restrict.mp (hcont_invFunOn_pi s)
  let eAway : OpenPartialHomeomorph (Localization.Away f →ₐ[ℂ] ℂ) (A →ₐ[ℂ] ℂ) :=
    { toFun := fun w ↦ w.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f))
      invFun := invFunAway
      source := sourceAway
      target := targetAway
      map_source' := hmap_source
      map_target' := hmap_target
      left_inv' := hleft
      right_inv' := hright
      open_source := hopen_source
      open_target := hopen_target
      continuousOn_toFun := hcont_toFunOn
      continuousOn_invFun := hcont_invFunOn }
  haveI : Nonempty (A →ₐ[ℂ] ℂ) := ⟨v0⟩
  let eT := eAway.lift_openEmbedding
    (ComplexAlgHom.isOpenEmbedding_localizationAwayAlgHomMap T f)
  refine ⟨eT, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    refine ⟨uAway, ⟨hEcenter, ?_⟩, huAwayMap⟩
    rw [hGval]
    exact (hwHas uAway).2.1
  · intro w hw
    rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    have heTapply : eT (ComplexAlgHom.localizationAwayAlgHomMap T f w') = eAway w' :=
      OpenPartialHomeomorph.lift_openEmbedding_apply eAway _
    have heAway_apply : ∀ w' : Localization.Away f →ₐ[ℂ] ℂ,
        eAway w' = w'.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away f)) :=
      fun w' ↦ rfl
    rw [heTapply, heAway_apply]
    ext a
    simp only [ComplexAlgHom.localizationAwayAlgHomMap,
      ComplexAlgHom.localizationAwayAlgHomRestriction_apply, AlgHom.comp_apply,
      IsScalarTower.toAlgHom_apply]
    congr 1


/-- Transporting a section of an open subscheme along the canonical identification of its
global sections with sections over the image open, applying the inverse of the canonical
`appIso` isomorphism, and transporting back is the identity. -/
private theorem appIso_inv_map_eqToHom {X : Scheme} {W : X.Opens} (s : Γ(X, W)) :
    X.presheaf.map (eqToHom W.ι_image_top.symm).op
      ((W.ι.appIso ⊤).inv (X.presheaf.map (eqToHom W.ι_image_top).op s)) = s := by
  have hcomp : X.presheaf.map (eqToHom W.ι_image_top).op ≫
        X.presheaf.map (eqToHom W.ι_image_top.symm).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp]
    have hEq : (eqToHom W.ι_image_top).op ≫ (eqToHom W.ι_image_top.symm).op =
        𝟙 (Opposite.op W) := by
      rw [← CategoryTheory.op_comp, CategoryTheory.eqToHom_trans]
      simp
    rw [hEq, CategoryTheory.Functor.map_id]
  have h := CategoryTheory.ConcreteCategory.congr_hom hcomp s
  rw [CategoryTheory.ConcreteCategory.comp_apply,
    CategoryTheory.ConcreteCategory.id_apply] at h
  simp only [Scheme.Opens.ι_appIso]
  exact h


/-- Local product charts from smoothness: for a smooth morphism `p : Y ⟶ S` of schemes
over `Spec ℂ` and a complex point `y` of `Y`, there are open neighbourhoods `U` of `p(y)`
in `S(ℂ)` and `V` of `y` in `Y(ℂ)` such that the points of `V` lying over `U` are
homeomorphic, over `U`, to `U` times the points of `V` in the fibre over `p(y)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.family_invariance.ehresmann_fibration.local_product_chart"]
theorem ehresmannFibration_localProductChart {Y S : Over (Spec ↧ℂ)} (p : Y ⟶ S)
    [Smooth p.left] (y : Point ℂ Y) :
    ∃ (U : Set (Point ℂ S)) (V : Set (Point ℂ Y)), IsOpen U ∧ IsOpen V ∧
      (Point.continuousMap p) y ∈ U ∧ y ∈ V ∧
      ∃ e : {z : Point ℂ Y // z ∈ V ∧ (Point.continuousMap p) z ∈ U} ≃ₜ
          {s : Point ℂ S // s ∈ U} ×
            {z : Point ℂ Y // z ∈ V ∧ (Point.continuousMap p) z = (Point.continuousMap p) y},
        (∀ z, ((e z).1 : Point ℂ S) = (Point.continuousMap p) z.1) ∧
        (∀ (s : {s : Point ℂ S // s ∈ U})
          (w : {z : Point ℂ Y // z ∈ V ∧ (Point.continuousMap p) z = (Point.continuousMap p) y}),
          (Point.continuousMap p) ((e.symm (s, w)).1) = s.1) := by
  classical
  obtain ⟨U, hUaff, V, hVaff, hyV, hVle, hφsmooth⟩ :=
    Smooth.exists_isStandardSmooth p.left y.underlying
  set R := Γ(S.left, U) with hRdef
  set T := Γ(Y.left, V) with hTdef
  set φ : R →+* T := (CommRingCat.Hom.hom (p.left.appLE U V hVle)) with hφdef
  obtain ⟨n, g, hgC, hgEtale⟩ := hφsmooth.exists_etale_mvPolynomial
  letI : Algebra ℂ R := overSpecAlgebra S U
  letI : Algebra ℂ T := overSpecAlgebra Y V
  have hφC : algebraMap ℂ T = φ.comp (algebraMap ℂ R) := by
    have h := Scheme.Hom.appLE_comp_appLE p.left S.hom ⊤ U V (by simp) hVle
    simp only [p.w] at h
    ext c
    have hc := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h)
      ((Scheme.ΓSpecIso ↧ℂ).inv.hom c)
    show (Y.hom.appLE ⊤ V (by simp)).hom ((Scheme.ΓSpecIso ↧ℂ).inv.hom c) =
      φ ((S.hom.appLE ⊤ U (by simp)).hom ((Scheme.ΓSpecIso ↧ℂ).inv.hom c))
    exact hc.symm
  letI : Algebra (MvPolynomial (Fin n) R) T := g.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin n) R) T := RingHom.etale_algebraMap.mp hgEtale
  haveI : IsScalarTower ℂ (MvPolynomial (Fin n) R) T := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [hφC]
    simp [RingHom.algebraMap_toAlgebra, ← hgC]
  set φAlgHom : R →ₐ[ℂ] T :=
    { toRingHom := φ
      commutes' := fun r ↦ by
        have hr := DFunLike.congr_fun hφC r
        simpa using hr.symm } with hφAlgHomdef
  have happTop : ∀ {Z₁ Z₂ : Scheme} (f : Z₁ ⟶ Z₂) (e : (⊤ : Z₁.Opens) ≤ f ⁻¹ᵁ ⊤),
      f.appLE ⊤ ⊤ e = f.appTop := by
    intro Z₁ Z₂ f e
    exact Stacks.Smooth.appLE_top_top f
  have haffinePt : ∀ (X : Over (Spec ↧ℂ)) (W : X.left.Opens) (_hW : IsAffineOpen W),
      ∃ e : {z : Point ℂ X // z ∈ Point.overOpen W} ≃ₜ
          (@AlgHom ℂ Γ(X.left, W) ℂ _ _ _ (overSpecAlgebra X W) _),
        ∀ (z : {z : Point ℂ X // z ∈ Point.overOpen W}) (s : Γ(X.left, W)),
          e z s = Point.evaluate W s z.1 := by
    intro X W hW
    letI : Algebra ℂ Γ(W.toScheme, ⊤) := overSpecAlgebra (ComplexPoint.openScheme X W) ⊤
    letI : Algebra ℂ Γ(X.left, W) := overSpecAlgebra X W
    haveI : IsAffine W.toScheme := hW
    have he : W.toScheme.toSpecΓ ≫ ComplexPoint.affineSpecStructureMap Γ(W.toScheme, ⊤) =
        W.ι ≫ X.hom := by
      let φ : ↧ℂ ⟶ Γ(W.toScheme, ⊤) :=
        CommRingCat.ofHom (algebraMap ℂ Γ(W.toScheme, ⊤))
      have hC : φ = (Scheme.ΓSpecIso ↧ℂ).inv ≫ (W.ι ≫ X.hom).appTop := by
        show CommRingCat.ofHom (algebraMap ℂ Γ(W.toScheme, ⊤)) =
          (Scheme.ΓSpecIso ↧ℂ).inv ≫ (W.ι ≫ X.hom).appTop
        show CommRingCat.ofHom (((W.ι ≫ X.hom).appLE ⊤ ⊤ (by simp)).hom.comp
          (Scheme.ΓSpecIso ↧ℂ).inv.hom) = _
        rw [show ((W.ι ≫ X.hom).appLE ⊤ ⊤ (by simp)) = (W.ι ≫ X.hom).appTop from
          happTop _ _]
        rfl
      apply ext_to_Spec
      exact (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ).trans hC
    have htopApp : ∀ s : Γ(X.left, W),
        W.topIso.symm.hom s = X.left.presheaf.map (eqToHom W.ι_image_top).op s :=
      fun s ↦ rfl
    have htopCompat : ∀ c : ℂ, W.topIso.symm.hom (algebraMap ℂ Γ(X.left, W) c) =
        algebraMap ℂ Γ(W.toScheme, ⊤) c := by
      intro c
      show W.topIso.symm.hom ((X.hom.appLE ⊤ W (by simp)).hom
          ((Scheme.ΓSpecIso ↧ℂ).inv.hom c)) =
        ((W.ι ≫ X.hom).appLE ⊤ ⊤ (by simp)).hom ((Scheme.ΓSpecIso ↧ℂ).inv.hom c)
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Stacks.Smooth.appLE_comp_topIso_inv X.hom W (by simp) (by simp)))
        ((Scheme.ΓSpecIso ↧ℂ).inv.hom c)
      exact h
    let topAlgEquiv : Γ(X.left, W) ≃ₐ[ℂ] Γ(W.toScheme, ⊤) :=
      AlgEquiv.ofRingEquiv W.topIso.symm.commRingCatIsoToRingEquiv (fun c ↦ htopCompat c)
    have htopAlgEquiv : ∀ s : Γ(X.left, W), topAlgEquiv s = W.topIso.symm.hom s :=
      fun s ↦ rfl
    haveI : IsIso W.toScheme.toSpecΓ := IsAffine.affine
    let isoPt : Point ℂ (ComplexPoint.openScheme X W) ≃ₜ
        Point ℂ (Over.mk (ComplexPoint.affineSpecStructureMap Γ(W.toScheme, ⊤))) :=
      Point.isoMapHomeomorph (Over.isoMk (asIso W.toScheme.toSpecΓ) he)
    refine ⟨(ComplexPoint.openHomeomorph X W).symm.trans
      (isoPt.trans
        ((ComplexPoint.affineSpecHomeomorph Γ(W.toScheme, ⊤)).trans
          (ComplexAlgHom.precompAlgEquivHomeomorph topAlgEquiv))), ?_⟩
    intro z s
    have h1 : ∀ (pt : Point ℂ (ComplexPoint.openScheme X W)) (t : Γ(W.toScheme, ⊤)),
        (ComplexPoint.affineSpecHomeomorph Γ(W.toScheme, ⊤) (isoPt pt)) t =
          Point.evaluate ⊤ t pt := by
      intro pt t
      show ComplexPoint.affineSpecEquiv Γ(W.toScheme, ⊤)
          (Point.map (Over.homMk W.toScheme.toSpecΓ he) pt) t = Point.evaluate ⊤ t pt
      rw [ComplexPoint.affineSpecEquiv_apply, Point.evaluate_map]
      change Point.evaluate ⊤
          (W.toScheme.toSpecΓ.appTop ((Scheme.ΓSpecIso ↧Γ(W.toScheme, ⊤)).inv t)) pt = _
      rw [Scheme.toSpecΓ_appTop]
      have hh := DFunLike.congr_fun
        (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso ↧Γ(W.toScheme, ⊤)).inv_hom_id) t
      exact congrArg (fun u ↦ Point.evaluate ⊤ u pt) hh
    have hz1 : z.1 = Point.map (ComplexPoint.openInclusion X W)
        ((ComplexPoint.openHomeomorph X W).symm z) :=
      (congrArg Subtype.val ((ComplexPoint.openHomeomorph X W).apply_symm_apply z)).symm.trans
        (ComplexPoint.openEquiv_coe X W ((ComplexPoint.openHomeomorph X W).symm z))
    calc (ComplexAlgHom.precompAlgEquivHomeomorph topAlgEquiv)
          (ComplexPoint.affineSpecHomeomorph Γ(W.toScheme, ⊤)
            (isoPt ((ComplexPoint.openHomeomorph X W).symm z))) s
        = Point.evaluate ⊤ (topAlgEquiv s) ((ComplexPoint.openHomeomorph X W).symm z) :=
          h1 _ _
      _ = Point.evaluate (W.ι ''ᵁ ⊤) ((W.ι.appIso ⊤).inv (topAlgEquiv s))
            (Point.map (ComplexPoint.openInclusion X W)
              ((ComplexPoint.openHomeomorph X W).symm z)) :=
          (ComplexPoint.evaluate_openEquiv X W (topAlgEquiv s) _).symm
      _ = Point.evaluate W
            (X.left.presheaf.map (eqToHom W.ι_image_top.symm).op
              ((W.ι.appIso ⊤).inv (topAlgEquiv s)))
            (Point.map (ComplexPoint.openInclusion X W)
              ((ComplexPoint.openHomeomorph X W).symm z)) :=
          ComplexPoint.evaluate_eq W.ι_image_top _ _
      _ = Point.evaluate W s z.1 := by
          rw [← hz1]
          congr 1
          exact appIso_inv_map_eqToHom s
  obtain ⟨hY, hYapply⟩ := haffinePt Y V hVaff
  obtain ⟨hS, hSapply⟩ := haffinePt S U hUaff
  have hyV' : y ∈ Point.overOpen V := hyV
  set u0 : T →ₐ[ℂ] ℂ := hY ⟨y, hyV'⟩ with hu0def
  obtain ⟨eT, heTmem, heTeq⟩ := etale_isLocalHomeomorph_restrict
    (A := MvPolynomial (Fin n) R) (T := T) u0
  have heTapply : ∀ w : T →ₐ[ℂ] ℂ,
      eT w = w.comp (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) R) T) :=
    fun w ↦ (congrFun heTeq w).symm
  let invFunA : ((R →ₐ[ℂ] ℂ) × (Fin n → ℂ)) → ((MvPolynomial (Fin n) R) →ₐ[ℂ] ℂ) :=
    fun q ↦ by
      letI : Algebra R ℂ := q.1.toRingHom.toAlgebra
      haveI : IsScalarTower ℂ R ℂ :=
        IsScalarTower.of_algebraMap_eq fun c ↦ by
          simp only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
            AlgHom.coe_toRingHom]
          exact (q.1.commutes c).symm
      exact (MvPolynomial.eval₂AlgHom R q.2).restrictScalars ℂ
  have hinvFunA_apply : ∀ (q : (R →ₐ[ℂ] ℂ) × (Fin n → ℂ)) (p : MvPolynomial (Fin n) R),
      invFunA q p = MvPolynomial.eval₂ q.1.toRingHom q.2 p := by
    intro q p
    letI : Algebra R ℂ := q.1.toRingHom.toAlgebra
    show (MvPolynomial.eval₂AlgHom R q.2).restrictScalars ℂ p =
      MvPolynomial.eval₂ q.1.toRingHom q.2 p
    simp [MvPolynomial.eval₂AlgHom, RingHom.algebraMap_toAlgebra]
  let hAhomeo : ((MvPolynomial (Fin n) R) →ₐ[ℂ] ℂ) ≃ₜ (R →ₐ[ℂ] ℂ) × (Fin n → ℂ) :=
    { toFun := fun v ↦ (v.comp (IsScalarTower.toAlgHom ℂ R _), fun i ↦ v (MvPolynomial.X i))
      invFun := invFunA
      left_inv := by
        intro v
        refine AlgHom.ext fun p ↦ ?_
        induction p using MvPolynomial.induction_on with
        | C a =>
          rw [hinvFunA_apply]
          simp [MvPolynomial.eval₂_C]
        | add p q ihp ihq =>
          simp only [hinvFunA_apply, MvPolynomial.eval₂_add, map_add] at ihp ihq ⊢
          rw [ihp, ihq]
        | mul_X p i ih =>
          simp only [hinvFunA_apply, MvPolynomial.eval₂_mul, map_mul] at ih ⊢
          rw [ih]
          simp [MvPolynomial.eval₂_X]
      right_inv := by
        intro q
        apply Prod.ext
        · ext r
          show invFunA q (MvPolynomial.C r) = q.1 r
          rw [hinvFunA_apply]
          simp [MvPolynomial.eval₂_C]
        · ext i
          show invFunA q (MvPolynomial.X i) = q.2 i
          rw [hinvFunA_apply]
          simp [MvPolynomial.eval₂_X]
      continuous_toFun := by
        apply Continuous.prodMk
        · rw [continuous_induced_rng]
          apply continuous_pi
          intro r
          exact ComplexPoint.continuous_affineAlgebraHom_apply _ (algebraMap R _ r)
        · apply continuous_pi
          intro i
          exact ComplexPoint.continuous_affineAlgebraHom_apply _ (MvPolynomial.X i)
      continuous_invFun := by
        rw [continuous_induced_rng]
        apply continuous_pi
        intro p
        induction p using MvPolynomial.induction_on with
        | C a =>
          apply Continuous.congr
            ((ComplexPoint.continuous_affineAlgebraHom_apply R a).comp continuous_fst)
          intro q
          show q.1 a = invFunA q (MvPolynomial.C a)
          rw [hinvFunA_apply]
          simp [MvPolynomial.eval₂_C]
        | add p q ihp ihq =>
          apply Continuous.congr (ihp.add ihq)
          intro x
          show invFunA x p + invFunA x q = invFunA x (p + q)
          simp only [hinvFunA_apply, MvPolynomial.eval₂_add, map_add]
        | mul_X p i ih =>
          apply Continuous.congr (ih.mul ((continuous_apply i).comp continuous_snd))
          intro x
          show invFunA x p * x.2 i = invFunA x (p * MvPolynomial.X i)
          simp only [hinvFunA_apply, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul]
    }
  have hUopen : IsOpen (Point.overOpen U : Set (Point ℂ S)) := Point.isOpen_overOpen U
  have hVopen : IsOpen (Point.overOpen V : Set (Point ℂ Y)) := Point.isOpen_overOpen V
  haveI : Nonempty {z : Point ℂ Y // z ∈ Point.overOpen V} := ⟨⟨y, hyV'⟩⟩
  haveI : Nonempty {z : Point ℂ S // z ∈ Point.overOpen U} :=
    ⟨⟨Point.map p y, hVle hyV⟩⟩
  set inclY := hVopen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph with hinclYdef
  set inclS := hUopen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph with hinclSdef
  set E1 : OpenPartialHomeomorph (Point ℂ Y) (T →ₐ[ℂ] ℂ) :=
    inclY.symm.trans hY.toOpenPartialHomeomorph with hE1def
  set E2 : OpenPartialHomeomorph (T →ₐ[ℂ] ℂ) ((R →ₐ[ℂ] ℂ) × (Fin n → ℂ)) :=
    eT.trans hAhomeo.toOpenPartialHomeomorph with hE2def
  set E3 : OpenPartialHomeomorph ((R →ₐ[ℂ] ℂ) × (Fin n → ℂ)) (Point ℂ S × (Fin n → ℂ)) :=
    ((hS.symm.toOpenPartialHomeomorph).trans inclS).prod
      (OpenPartialHomeomorph.refl (Fin n → ℂ)) with hE3def
  set E : OpenPartialHomeomorph (Point ℂ Y) (Point ℂ S × (Fin n → ℂ)) :=
    (E1.trans E2).trans E3 with hEdef
  have hφAlg : ∀ w : T →ₐ[ℂ] ℂ,
      (w.comp (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) R) T)).comp
        (IsScalarTower.toAlgHom ℂ R (MvPolynomial (Fin n) R)) = w.comp φAlgHom := by
    intro w
    ext r
    show w (g (MvPolynomial.C r)) = w (φ r)
    rw [show g (MvPolynomial.C r) = φ r from DFunLike.congr_fun hgC r]
  have hyy : inclY.symm y = ⟨y, hyV'⟩ := by
    have h := inclY.left_inv (x := ⟨y, hyV'⟩) (Set.mem_univ _)
    rw [hinclYdef, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] at h
    exact h
  have hyE : y ∈ E.source := by
    simp only [hEdef, OpenPartialHomeomorph.trans_source, Set.mem_inter_iff,
      Set.mem_preimage, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [hE1def, OpenPartialHomeomorph.trans_source, Set.mem_inter_iff,
        Set.mem_preimage]
      refine ⟨?_, Set.mem_univ _⟩
      rw [hinclYdef, OpenPartialHomeomorph.symm_source,
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨⟨y, hyV'⟩, rfl⟩
    · have hE1y : E1 y = hY ⟨y, hyV'⟩ := by
        simp [hE1def, hyy]
      rw [hE1y, hE2def, OpenPartialHomeomorph.trans_source]
      exact ⟨heTmem, Set.mem_univ _⟩
    · simp [hE3def, hinclSdef]
  have hfirst : ∀ z ∈ E.source, (E z).1 = (Point.continuousMap p) z := by
    intro z hz
    have hz1 : z ∈ E1.source := by
      have hh := hz
      simp only [hEdef, OpenPartialHomeomorph.trans_source, Set.mem_inter_iff,
        Set.mem_preimage] at hh
      exact hh.1.1
    have hzV : z ∈ Point.overOpen V := by
      have hh := hz1
      simp only [hE1def, OpenPartialHomeomorph.trans_source, Set.mem_inter_iff,
        Set.mem_preimage] at hh
      rw [hinclYdef, OpenPartialHomeomorph.symm_source,
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at hh
      obtain ⟨w, rfl⟩ := hh.1
      exact w.2
    obtain ⟨w, rfl⟩ : z ∈ Set.range (Subtype.val : {z : Point ℂ Y // z ∈ Point.overOpen V} →
        Point ℂ Y) := ⟨⟨z, hzV⟩, rfl⟩
    have hzz : inclY.symm (w : Point ℂ Y) = w := by
      have h := inclY.left_inv (x := w) (Set.mem_univ _)
      rw [hinclYdef, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] at h
      exact h
    have hcomp : hS ⟨Point.map p (w : Point ℂ Y), hVle w.2⟩ =
        (hY w).comp φAlgHom := by
      ext r
      show hS ⟨Point.map p (w : Point ℂ Y), hVle w.2⟩ r = hY w (φ r)
      rw [hSapply, hYapply, Point.evaluate_map, Point.evaluate_res hVle _ _ w.2]
      congr 1
    have hEz : (E (w : Point ℂ Y)).1 =
        ((hS.symm ((hY w).comp φAlgHom)).1 : Point ℂ S) := by
      simp [hEdef, hE1def, hE2def, hE3def, hinclSdef, hAhomeo, hzz, heTapply, hφAlg]
    calc (E (w : Point ℂ Y)).1 =
          ((hS.symm ((hY w).comp φAlgHom)).1 : Point ℂ S) := hEz
      _ = Point.map p (w : Point ℂ Y) := by
          rw [← hcomp]
          simp
      _ = (Point.continuousMap p) (w : Point ℂ Y) := rfl
  exact localProductChart_of_openPartialHomeomorph
    (Point.continuousMap p).continuous y E hyE hfirst


end HodgeAtoms
