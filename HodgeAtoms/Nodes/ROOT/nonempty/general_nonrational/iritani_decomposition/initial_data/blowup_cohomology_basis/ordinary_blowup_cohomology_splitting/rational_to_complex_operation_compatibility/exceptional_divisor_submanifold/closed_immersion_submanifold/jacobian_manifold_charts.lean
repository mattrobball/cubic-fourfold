module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Hironaka.Manifold.AdaptedChart
public import Hironaka.Manifold.Submanifold.Charts
public import TauCeti.RingTheory.Kaehler.FormallyEtale

import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2

@[expose] public section

open CategoryTheory Topology AlgebraicGeometry
open scoped Manifold ContDiff AlgebraicGeometry TensorProduct

namespace HodgeAtoms



/-! The projective cover in Chow's lemma is used only on complex points here.  The admitted
proposition records that the actual cover is a proper projective-algebraic domination; compactness
is then proved from the existing projective analytification result. -/

/-! Proper complex schemes admit projective algebraic dominations by Chow's lemma.  The induced
map on complex points is continuous, and its source is compact by projective analytification. -/

/-- A basis of algebraic cotangent differentials gives an invertible complex derivative in the
chosen analytic chart. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts.kahler_basis_gives_complex_derivative_equiv"]
theorem kahler_basis_gives_complex_derivative_equiv
    (Y : Over (Spec ↧ℂ)) (m : ℕ)
    [SmoothOfRelativeDimension m Y.hom]
    (U : Y.left.Opens) (y : ComplexPoint Y)
    (hy : y ∈ Point.overOpen U) (f : Fin m → Γ(Y.left, U))
    (hb :
      let A := Y.left.presheaf.stalk y.underlying
      let κ := Y.left.residueField y.underlying
      letI : Algebra ℂ Γ(Y.left, ⊤) := overSpecAlgebra Y ⊤
      letI : Algebra ℂ A :=
        ((Y.left.presheaf.germ ⊤ y.underlying trivial).hom.comp
          (algebraMap ℂ Γ(Y.left, ⊤))).toAlgebra
      letI : Algebra A κ := (Y.left.residue y.underlying).hom.toAlgebra
      ∃ b : Module.Basis (Fin m) κ (κ ⊗[A] KaehlerDifferential ℂ A),
        ∀ i, b i =
          (1 : κ) ⊗ₜ[A] KaehlerDifferential.D ℂ A
            (Y.left.presheaf.germ U y.underlying hy (f i))) :
    ∃ L : (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ),
      HasFDerivAt
        (fun v i => Point.evaluate U (f i)
          ((ComplexPoint.localChart Y m y).symm v))
        (L : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ))
        (ComplexPoint.localChart Y m y y) := by
  classical
  let c := ComplexPoint.localChart Y m y
  let a := c y
  let F : (Fin m → ℂ) → (Fin m → ℂ) :=
    fun w i => Point.evaluate U (f i) (c.symm w)
  have hcy : y ∈ c.source := ComplexPoint.mem_localChart_source Y m y
  have ha : a ∈ c.target := c.map_source hcy
  have hUy : c.symm a ∈ Point.overOpen U := by
    rw [show c.symm a = y from c.left_inv hcy]
    exact hy
  have hF : AnalyticAt ℂ F a := by
    apply AnalyticAt.pi
    intro i
    exact ComplexPoint.analyticAt_localChart_symm_evaluate Y m y ha U (f i) hUy
  let J := fderiv ℂ F a
  have hJ : HasFDerivAt F J a := hF.differentiableAt.hasFDerivAt
  let A := Y.left.presheaf.stalk y.underlying
  let κ := Y.left.residueField y.underlying
  let : Algebra ℂ Γ(Y.left, ⊤) := overSpecAlgebra Y ⊤
  let : Algebra ℂ A :=
    ((Y.left.presheaf.germ ⊤ y.underlying trivial).hom.comp
      (algebraMap ℂ Γ(Y.left, ⊤))).toAlgebra
  let : Algebra A κ := (Y.left.residue y.underlying).hom.toAlgebra
  let : Algebra κ ℂ := (Y.left.descResidueField y.stalkHom).hom.toAlgebra
  obtain ⟨b, hb⟩ := hb
  have hzero (v : Fin m → ℂ) (hv : J v = 0) : v = 0 := by
    have hcotangent_directional_derivative :
        ∃ T : (κ ⊗[A] KaehlerDifferential ℂ A) →ₗ[κ] ℂ,
          ∀ (V : Y.left.Opens) (s : Γ(Y.left, V)) (hyV : y ∈ Point.overOpen V),
            T ((1 : κ) ⊗ₜ[A] KaehlerDifferential.D ℂ A
              (Y.left.presheaf.germ V y.underlying hyV s)) =
              fderiv ℂ (fun w => Point.evaluate V s (c.symm w)) a v := by
      have heq (V W : Y.left.Opens) (s : Γ(Y.left, V)) (t : Γ(Y.left, W))
          (hyV : y ∈ Point.overOpen V) (hyW : y ∈ Point.overOpen W)
          (h : Y.left.presheaf.germ V y.underlying hyV s =
            Y.left.presheaf.germ W y.underlying hyW t) :
          fderiv ℂ (fun w => Point.evaluate V s (c.symm w)) a =
            fderiv ℂ (fun w => Point.evaluate W t (c.symm w)) a := by
        obtain ⟨Z, hyZ, iV, iW, hres⟩ :=
          Y.left.presheaf.germ_eq y.underlying hyV hyW s t h
        have hyZ' : c.symm a ∈ Point.overOpen Z := by
          rw [show c.symm a = y from c.left_inv hcy]
          exact hyZ
        have hZ : ∀ᶠ w in nhds a, c.symm w ∈ Point.overOpen Z :=
          c.continuousAt_symm ha ((Point.isOpen_overOpen Z).mem_nhds hyZ')
        apply Filter.EventuallyEq.fderiv_eq
        filter_upwards [hZ] with w hw
        rw [Point.evaluate_res (CategoryTheory.leOfHom iV) s (c.symm w) hw,
          Point.evaluate_res (CategoryTheory.leOfHom iW) t (c.symm w) hw]
        have hiV : homOfLE (CategoryTheory.leOfHom iV) = iV := Subsingleton.elim _ _
        have hiW : homOfLE (CategoryTheory.leOfHom iW) = iW := Subsingleton.elim _ _
        rw [hiV, hiW, hres]
      choose W hW s hs using fun r : A => Y.left.presheaf.exists_germ_eq r
      let d : A → ℂ := fun r =>
        fderiv ℂ (fun w => Point.evaluate (W r) (s r) (c.symm w)) a v
      have hd (V : Y.left.Opens) (t : Γ(Y.left, V)) (hyV : y ∈ Point.overOpen V) :
          d (Y.left.presheaf.germ V y.underlying hyV t) =
            fderiv ℂ (fun w => Point.evaluate V t (c.symm w)) a v := by
        dsimp only [d]
        rw [heq (W _) V (s _) t (hW _) hyV (hs _)]
      have hrep (r t : A) :
          ∃ (V : Y.left.Opens) (hyV : y ∈ Point.overOpen V)
            (sr st : Γ(Y.left, V)),
            Y.left.presheaf.germ V y.underlying hyV sr = r ∧
              Y.left.presheaf.germ V y.underlying hyV st = t := by
        obtain ⟨V, hVW, hyV, st, hst⟩ :=
          Y.left.presheaf.exists_le_germ_eq t (hW r)
        refine ⟨V, hyV, Y.left.presheaf.map (homOfLE hVW).op (s r), st, ?_, hst⟩
        exact (Y.left.presheaf.germ_res_apply (homOfLE hVW)
          y.underlying hyV (s r)).trans (hs r)
      have hdiff (V : Y.left.Opens) (t : Γ(Y.left, V)) (hyV : y ∈ Point.overOpen V) :
          DifferentiableAt ℂ (fun w => Point.evaluate V t (c.symm w)) a := by
        have hyV' : c.symm a ∈ Point.overOpen V := by
          rw [show c.symm a = y from c.left_inv hcy]
          exact hyV
        exact (ComplexPoint.analyticAt_localChart_symm_evaluate
          Y m y ha V t hyV').differentiableAt
      have heval (V : Y.left.Opens) (t : Γ(Y.left, V)) (hyV : y ∈ Point.overOpen V) :
          Point.evaluate V t (c.symm a) =
            y.stalkHom (Y.left.presheaf.germ V y.underlying hyV t) := by
        rw [show c.symm a = y from c.left_inv hcy]
        exact dite_eq_left hyV
      have hevaladd (V : Y.left.Opens) (sr st : Γ(Y.left, V)) :
          (fun w => Point.evaluate V (sr + st) (c.symm w)) =
            (fun w => Point.evaluate V sr (c.symm w)) +
              (fun w => Point.evaluate V st (c.symm w)) := by
        funext w
        by_cases hw : (c.symm w).underlying ∈ V <;>
          simp [Point.evaluate, hw, map_add]
      have hevalmul (V : Y.left.Opens) (sr st : Γ(Y.left, V)) :
          (fun w => Point.evaluate V (sr * st) (c.symm w)) =
            (fun w => Point.evaluate V sr (c.symm w)) *
              (fun w => Point.evaluate V st (c.symm w)) := by
        funext w
        by_cases hw : (c.symm w).underlying ∈ V <;>
          simp [Point.evaluate, hw, map_mul]
      have hadd (r t : A) : d (r + t) = d r + d t := by
        obtain ⟨V, hyV, sr, st, hr, ht⟩ := hrep r t
        rw [← hr, ← ht, ← map_add, hd, hd, hd, hevaladd,
          fderiv_add (hdiff V sr hyV) (hdiff V st hyV)]
        rfl
      have hmul (r t : A) :
          d (r * t) = y.stalkHom r * d t + y.stalkHom t * d r := by
        obtain ⟨V, hyV, sr, st, hr, ht⟩ := hrep r t
        rw [← hr, ← ht, ← map_mul, hd, hd, hd, hevalmul,
          fderiv_mul (hdiff V sr hyV) (hdiff V st hyV),
          add_apply, smul_apply,
          smul_apply, heval V sr hyV, heval V st hyV]
        rfl
      have htopEval (k : ℂ) (z : ComplexPoint Y) :
          Point.evaluate ⊤ (algebraMap ℂ Γ(Y.left, ⊤) k) z = k := by
        rw [ComplexPoint.evaluate_top_eq_appTop]
        change (Scheme.ΓSpecIso ↧ℂ).hom (z.left.appTop
          (Y.hom.appLE ⊤ ⊤ (by simp) ((Scheme.ΓSpecIso ↧ℂ).inv k))) = k
        have htop : Y.hom.appLE ⊤ ⊤ (by simp) = Y.hom.appTop :=
          (Y.hom.app_eq_appLE (U := ⊤)).symm
        rw [htop]
        have hw := congrArg (fun t : Spec ↧ℂ ⟶ Spec ↧ℂ => t.appTop) (Over.w z)
        rw [Scheme.Hom.comp_appTop] at hw
        change (Scheme.ΓSpecIso ↧ℂ).hom
          ((Y.hom.appTop ≫ z.left.appTop) ((Scheme.ΓSpecIso ↧ℂ).inv k)) = k
        rw [hw]
        simp
      have hdconst (k : ℂ) : d (algebraMap ℂ A k) = 0 := by
        have hytop : y ∈ Point.overOpen (⊤ : Y.left.Opens) := by trivial
        have hder := hd ⊤ (algebraMap ℂ Γ(Y.left, ⊤) k) hytop
        change d (algebraMap ℂ A k) =
          fderiv ℂ (fun w => Point.evaluate ⊤ (algebraMap ℂ Γ(Y.left, ⊤) k)
            (c.symm w)) a v at hder
        rw [hder]
        have hfun : (fun w => Point.evaluate ⊤ (algebraMap ℂ Γ(Y.left, ⊤) k)
            (c.symm w)) = fun w : Fin m → ℂ => k :=
          funext fun w => htopEval k (c.symm w)
        rw [hfun]
        exact congrArg (fun L : (Fin m → ℂ) →L[ℂ] ℂ => L v)
          (hasFDerivAt_const (𝕜 := ℂ) k a).fderiv
      have hscalar (k : ℂ) : y.stalkHom (algebraMap ℂ A k) = k := by
        have hytop : y ∈ Point.overOpen (⊤ : Y.left.Opens) := by trivial
        have ht := heval ⊤ (algebraMap ℂ Γ(Y.left, ⊤) k) hytop
        change Point.evaluate ⊤ (algebraMap ℂ Γ(Y.left, ⊤) k) (c.symm a) =
          y.stalkHom (algebraMap ℂ A k) at ht
        rw [htopEval] at ht
        exact ht.symm
      let : Algebra A ℂ := y.stalkHom.hom.toAlgebra
      have : IsScalarTower ℂ A ℂ := IsScalarTower.of_algebraMap_eq' (by
        ext k
        exact (hscalar k).symm)
      let δ : Derivation ℂ A ℂ :=
        { toFun := d
          map_add' := hadd
          map_smul' := fun k r => by
            rw [Algebra.smul_def, hmul, hdconst, hscalar, mul_zero, add_zero]
            rfl
          map_one_eq_zero' := by
            change d 1 = 0
            simpa only [map_one] using hdconst 1
          leibniz' := hmul }
      have : IsScalarTower A κ ℂ := IsScalarTower.of_algebraMap_eq' (by
        exact congrArg CommRingCat.Hom.hom (Y.left.residue_descResidueField y.stalkHom))
      let B : κ →ₗ[κ] (KaehlerDifferential ℂ A →ₗ[A] ℂ) :=
        { toFun := fun k => k • δ.liftKaehlerDifferential
          map_add' := fun k l => add_smul k l δ.liftKaehlerDifferential
          map_smul' := fun k l => mul_smul k l δ.liftKaehlerDifferential }
      let T : (κ ⊗[A] KaehlerDifferential ℂ A) →ₗ[κ] ℂ :=
        TensorProduct.AlgebraTensorModule.lift B
      have hTd (r : A) : T ((1 : κ) ⊗ₜ[A] KaehlerDifferential.D ℂ A r) = d r := by
        simp only [T, TensorProduct.AlgebraTensorModule.lift_tmul, B,
          LinearMap.coe_mk, AddHom.coe_mk, one_smul,
          Derivation.liftKaehlerDifferential_comp_D]
        rfl
      exact ⟨T, fun V t hyV => (hTd _).trans (hd V t hyV)⟩
    obtain ⟨T, hT⟩ := hcotangent_directional_derivative
    have hTb : ∀ i, T (b i) = 0 := by
      intro i
      rw [hb i, hT U (f i) hy]
      have hi := (hasFDerivAt_pi'.mp hJ) i
      rw [hi.fderiv]
      exact congrFun hv i
    have hTzero : T = 0 := b.ext hTb
    let D := ComplexPoint.localEtaleCoordinates Y m y
    have hyD : y ∈ Point.overOpen D.ambientCoordinateOpen := by
      simpa only [D, LocalEtaleCoordinates.ambientCoordinateOpen,
        Scheme.Opens.ι_image_top] using ComplexPoint.mem_localEtaleCoordinates Y m y
    have hcoord (i : Fin m) :
        HasFDerivAt
          (fun w => Point.evaluate D.ambientCoordinateOpen
            (D.ambientCoordinateSection i) (c.symm w))
          (ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ) a := by
      apply (ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ).hasFDerivAt.congr_of_eventuallyEq
      have htarget : ∀ᶠ w in nhds a, w ∈ c.target := c.open_target.mem_nhds ha
      filter_upwards [htarget] with w hw
      have hcomp := ComplexPoint.localChart_apply_component_eq_evaluate
        Y m y (c.symm w) (c.map_target hw) i
      change c (c.symm w) i = _ at hcomp
      rw [c.right_inv hw] at hcomp
      exact hcomp.symm
    ext i
    have hi := hT D.ambientCoordinateOpen (D.ambientCoordinateSection i) hyD
    rw [hTzero, LinearMap.zero_apply, (hcoord i).fderiv] at hi
    exact hi.symm
  have hinj : Function.Injective J.toLinearMap :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hzero)
  let L := (LinearEquiv.ofBijective J.toLinearMap
    ⟨hinj, LinearMap.surjective_of_injective hinj⟩).toContinuousLinearEquiv
  refine ⟨L, ?_⟩
  exact hJ

/-- Let `Y` be a complex scheme, `U` an affine open containing a scheme point `y`, and let `g`
give étale coordinates on `U` by an étale `ℂ`-algebra map from the polynomial ring. The
differentials of the resulting coordinate sections form a basis of
`κ(y) ⊗[O_{Y,y}] Ω^1_{O_{Y,y}/ℂ}`. This local assertion does not require smoothness of other
components of `Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts.local_etale_coordinates_cotangent_basis"]
theorem local_etale_coordinates_cotangent_basis
    (Y : Over (Spec ↧ℂ)) (m : ℕ) (U : Y.left.Opens) (hU : IsAffineOpen U)
    (y : Y.left) (hy : y ∈ U)
    (g : MvPolynomial (Fin m) ℂ →+* Γ(Y.left, U)) (hg : g.Etale)
    (hC : CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom g =
      (Scheme.ΓSpecIso ↧ℂ).inv ≫
        Y.hom.appLE ⊤ U (by simp)) :
    ∃ b : Module.Basis (Fin m) (Y.left.residueField y)
      (@TensorProduct (Y.left.presheaf.stalk y) _ (Y.left.residueField y)
        (@KaehlerDifferential ℂ (Y.left.presheaf.stalk y) _ _
          ((Y.left.presheaf.germ ⊤ y trivial).hom.comp
            (@algebraMap ℂ Γ(Y.left, ⊤) _ _ (overSpecAlgebra Y ⊤))).toAlgebra) _ _
          (Y.left.residue y).hom.toAlgebra.toModule _),
      ∀ i, b i =
        @TensorProduct.tmul (Y.left.presheaf.stalk y) _ (Y.left.residueField y)
          (@KaehlerDifferential ℂ (Y.left.presheaf.stalk y) _ _
          ((Y.left.presheaf.germ ⊤ y trivial).hom.comp
            (@algebraMap ℂ Γ(Y.left, ⊤) _ _ (overSpecAlgebra Y ⊤))).toAlgebra) _ _
          (Y.left.residue y).hom.toAlgebra.toModule _ 1
          ((@KaehlerDifferential.D ℂ (Y.left.presheaf.stalk y) _ _
            ((Y.left.presheaf.germ ⊤ y trivial).hom.comp
            (@algebraMap ℂ Γ(Y.left, ⊤) _ _ (overSpecAlgebra Y ⊤))).toAlgebra)
            (Y.left.presheaf.germ U y hy (g (MvPolynomial.X i)))) := by
  let S := Γ(Y.left, U)
  let P := MvPolynomial (Fin m) ℂ
  let A := Y.left.presheaf.stalk y
  let κ := Y.left.residueField y
  let : Algebra ℂ Γ(Y.left, ⊤) := overSpecAlgebra Y ⊤
  let : Algebra ℂ A :=
    ((Y.left.presheaf.germ ⊤ y trivial).hom.comp
      (algebraMap ℂ Γ(Y.left, ⊤))).toAlgebra
  let : Algebra A κ := (Y.left.residue y).hom.toAlgebra
  let : Algebra ℂ S := overSpecAlgebra Y U
  let : Algebra S A := Y.left.presheaf.algebra_section_stalk ⟨y, hy⟩
  let : Algebra P S := g.toAlgebra
  have hC' : g.comp MvPolynomial.C = algebraMap ℂ S := by
    change (CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom g).hom = _
    rw [hC]
    rfl
  have : IsScalarTower ℂ P S := IsScalarTower.of_algebraMap_eq' hC'.symm
  have : Algebra.FormallyEtale P S := (RingHom.etale_algebraMap.mp hg).formallyEtale
  have hscalar : (Y.left.presheaf.germ U y hy).hom.comp
      (algebraMap ℂ S) = algebraMap ℂ A := by
    ext c
    have hr := ConcreteCategory.congr_hom
      (Y.hom.appLE_map (show (⊤ : Y.left.Opens) ≤ Y.hom ⁻¹ᵁ ⊤ from le_top)
        (homOfLE (show U ≤ ⊤ from le_top)).op) ((Scheme.ΓSpecIso ↧ℂ).inv c)
    exact (congrArg (fun r : S => Y.left.presheaf.germ U y hy r) hr).symm.trans
      (Y.left.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top))
        y hy (Y.hom.appLE ⊤ ⊤ (by simp) ((Scheme.ΓSpecIso ↧ℂ).inv c)))
  have : IsScalarTower ℂ S A := IsScalarTower.of_algebraMap_eq' hscalar.symm
  have : IsLocalization.AtPrime A (hU.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hU.isLocalization_stalk ⟨y, hy⟩
  have : Algebra.FormallyEtale S A :=
    Algebra.FormallyEtale.of_isLocalization
      (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
  let bS := TauCeti.kaehlerBasisOfFormallyEtale ℂ P S
    (KaehlerDifferential.mvPolynomialBasis ℂ (Fin m))
  let bA := TauCeti.kaehlerBasisOfFormallyEtale ℂ S A bS
  refine ⟨bA.baseChange κ, ?_⟩
  intro i
  simp only [Module.Basis.baseChange_apply, bA, bS,
    TauCeti.kaehlerBasisOfFormallyEtale_apply]
  dsimp only [P]
  rw [KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.map_D, KaehlerDifferential.map_D]
  rfl

/-- A separated finite-type smooth complex scheme of pure relative dimension `m` has Hausdorff
analytic complex points. The imported HC complex-point API provides its charted-space and
holomorphic-manifold structures, local étale charts, chart transitions, and analyticity of regular
functions in those charts. Moreover, when regular functions on a scheme-open have algebraic
Kähler differentials forming a basis of the cotangent fiber at a complex point, their evaluations
give local coordinates whose chart belongs to the maximal holomorphic atlas, with analytic
coordinate expressions in both directions. If the scheme is proper over `ℂ`, its analytic
complex-point space is compact. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts"]
theorem jacobian_manifold_charts
    (Y : Over (Spec ↧ℂ)) (m : ℕ)
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [SmoothOfRelativeDimension m Y.hom] :
    (@T2Space (ComplexPoint Y) Point.analyticTopology) ∧
      (∀ y : ComplexPoint Y,
        ∃ U : Y.left.Opens, IsAffineOpen U ∧
          ∃ hy : y ∈ Point.overOpen U,
            ∃ f : Fin m → Γ(Y.left, U),
              ∃ b : Module.Basis (Fin m) (Y.left.residueField y.underlying)
                (@TensorProduct (Y.left.presheaf.stalk y.underlying) _
                  (Y.left.residueField y.underlying)
                  (@KaehlerDifferential ℂ (Y.left.presheaf.stalk y.underlying) _ _
                    ((Y.left.presheaf.germ ⊤ y.underlying trivial).hom.comp
                      (@algebraMap ℂ Γ(Y.left, ⊤) _ _ (overSpecAlgebra Y ⊤))).toAlgebra)
                  _ _ (Y.left.residue y.underlying).hom.toAlgebra.toModule _),
                ∀ i, b i =
                  @TensorProduct.tmul (Y.left.presheaf.stalk y.underlying) _
                    (Y.left.residueField y.underlying)
                    (@KaehlerDifferential ℂ (Y.left.presheaf.stalk y.underlying) _ _
                      ((Y.left.presheaf.germ ⊤ y.underlying trivial).hom.comp
                        (@algebraMap ℂ Γ(Y.left, ⊤) _ _ (overSpecAlgebra Y ⊤))).toAlgebra)
                    _ _ (Y.left.residue y.underlying).hom.toAlgebra.toModule _ 1
                    ((@KaehlerDifferential.D ℂ (Y.left.presheaf.stalk y.underlying) _ _
                      ((Y.left.presheaf.germ ⊤ y.underlying trivial).hom.comp
                        (@algebraMap ℂ Γ(Y.left, ⊤) _ _ (overSpecAlgebra Y ⊤))).toAlgebra)
                      (Y.left.presheaf.germ U y.underlying hy (f i)))) ∧
      (∀ (U : Y.left.Opens) (s : Γ(Y.left, U))
        (y : {z : ComplexPoint Y // z ∈ Point.overOpen U}),
        AnalyticAt ℂ
          (fun v ↦ Point.evaluate U s ((ComplexPoint.localChart Y m y.1).symm v))
          (ComplexPoint.localChart Y m y.1 y.1)) ∧
      (∀ (U : Y.left.Opens) (y : ComplexPoint Y)
        (hy : y ∈ Point.overOpen U) (f : Fin m → Γ(Y.left, U)),
        (let A := Y.left.presheaf.stalk y.underlying
         let κ := Y.left.residueField y.underlying
         letI : Algebra ℂ Γ(Y.left, ⊤) := overSpecAlgebra Y ⊤
         letI : Algebra ℂ A :=
           ((Y.left.presheaf.germ ⊤ y.underlying trivial).hom.comp
             (algebraMap ℂ Γ(Y.left, ⊤))).toAlgebra
         letI : Algebra A κ := (Y.left.residue y.underlying).hom.toAlgebra
         ∃ b : Module.Basis (Fin m) κ (κ ⊗[A] KaehlerDifferential ℂ A),
           ∀ i, b i =
             (1 : κ) ⊗ₜ[A] KaehlerDifferential.D ℂ A
               (Y.left.presheaf.germ U y.underlying hy (f i))) →
        ∃ V : TopologicalSpace.Opens (ComplexPoint Y),
          y ∈ V ∧ (V : Set (ComplexPoint Y)) ⊆ Point.overOpen U ∧
          ∃ W : TopologicalSpace.Opens (Fin m → ℂ),
            ∃ e : V ≃ₜ W,
              (∀ x : V, e x = fun i ↦ Point.evaluate U (f i) x) ∧
              ∃ c : OpenPartialHomeomorph (ComplexPoint Y) (Fin m → ℂ),
                c.source = (V : Set (ComplexPoint Y)) ∧
                c.target = (W : Set (Fin m → ℂ)) ∧
                (∀ x : V, c x = e x) ∧
                (∀ w : W, c.symm w = e.symm w) ∧
                c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint Y) ∧
                (∀ (z : ComplexPoint Y) {w : Fin m → ℂ}
                  (_hw : w ∈ (c.symm.trans (ComplexPoint.localChart Y m z)).source),
                  AnalyticAt ℂ
                    (fun v ↦ ComplexPoint.localChart Y m z (c.symm v)) w) ∧
                (∀ (z : ComplexPoint Y) {w : Fin m → ℂ}
                  (_hw : w ∈ ((ComplexPoint.localChart Y m z).symm.trans c).source),
                  AnalyticAt ℂ
                    (fun v ↦ c ((ComplexPoint.localChart Y m z).symm v)) w)) ∧
      (∀ [IsProper Y.hom],
        @CompactSpace (ComplexPoint Y) Point.analyticTopology) := by
  constructor
  · exact separated_analytic_points_t2 Y
  · constructor
    · intro y
      let D := ComplexPoint.localEtaleCoordinates Y m y
      let : Algebra ℂ Γ(Y.left, D.neighborhood) := overSpecAlgebra Y D.neighborhood
      refine ⟨D.neighborhood, D.isAffine, ComplexPoint.mem_localEtaleCoordinates Y m y, ?_⟩
      refine ⟨fun i => D.coordinateAlgHom.toRingHom (MvPolynomial.X i), ?_⟩
      have hC : CommRingCat.ofHom MvPolynomial.C ≫
          CommRingCat.ofHom D.coordinateAlgHom.toRingHom =
            (Scheme.ΓSpecIso ↧ℂ).inv ≫
              Y.hom.appLE ⊤ D.neighborhood (by simp) := by
        convert congrArg CommRingCat.ofHom D.coordinateAlgHom.comp_algebraMap using 1
        rfl
      exact local_etale_coordinates_cotangent_basis Y m D.neighborhood D.isAffine
        y.underlying D.mem D.coordinateAlgHom.toRingHom D.etale hC
    · constructor
      · intro U s y
        let z := y.1
        let b := ComplexPoint.localChart Y m z
        have hsource : z ∈ b.source := ComplexPoint.mem_localChart_source Y m z
        have htarget : b z ∈ b.target := b.map_source hsource
        have hdomain : b.symm (b z) ∈ Point.overOpen U := by
          rw [b.left_inv hsource]
          exact y.2
        exact ComplexPoint.analyticAt_localChart_symm_evaluate Y m z htarget U s hdomain
      · constructor
        · intro U y hy f hb
          let b := ComplexPoint.localChart Y m y
          let a := b y
          let F : (Fin m → ℂ) → (Fin m → ℂ) :=
            fun v i => Point.evaluate U (f i) (b.symm v)
          have hby : y ∈ b.source := ComplexPoint.mem_localChart_source Y m y
          have hab : a ∈ b.target := b.map_source hby
          have hUy : b.symm a ∈ Point.overOpen U := by
            change b.symm (b y) ∈ Point.overOpen U
            rw [b.left_inv hby]
            exact hy
          have hF : AnalyticAt ℂ F a := by
            apply AnalyticAt.pi
            intro i
            have hfi := ComplexPoint.analyticAt_localChart_symm_evaluate
              Y m y hab U (f i) hUy
            simpa [F, b] using hfi
          obtain ⟨L, hD⟩ := kahler_basis_gives_complex_derivative_equiv Y m U y hy f hb
          obtain ⟨g, hga, hgU, hgf, hgmem⟩ :=
            Manifold.exists_openPartialHomeomorph_mem_contDiffGroupoid
              hF.contDiffAt L hD isOpen_univ (Set.mem_univ a)
          have hgsource : ContDiffOn ℂ ω (g : (Fin m → ℂ) → (Fin m → ℂ)) g.source := by
            simpa [contDiffPregroupoid] using hgmem.1
          have hginvsource : ContDiffOn ℂ ω (g.symm : (Fin m → ℂ) → (Fin m → ℂ)) g.target := by
            simpa [contDiffPregroupoid] using hgmem.2
          have hg : ∀ x ∈ g.source, AnalyticAt ℂ g x := by
            intro x hx
            exact (hgsource x hx).contDiffAt (g.open_source.mem_nhds hx) |>.analyticAt
          have hginv : ∀ w ∈ g.target, AnalyticAt ℂ g.symm w := by
            intro w hw
            exact (hginvsource w hw).contDiffAt (g.open_target.mem_nhds hw) |>.analyticAt
          let c0 := b.trans g
          let c := c0.restrOpen (Point.overOpen U) (Point.isOpen_overOpen U)
          have hcy0 : y ∈ c0.source := by
            change y ∈ (b.trans g).source
            rw [OpenPartialHomeomorph.trans_source]
            exact ⟨hby, by simpa [a] using hga⟩
          have hcy : y ∈ c.source := by
            change y ∈ (c0.restrOpen (Point.overOpen U) (Point.isOpen_overOpen U)).source
            rw [OpenPartialHomeomorph.restrOpen_source]
            exact ⟨hcy0, hy⟩
          have hVsub : c.source ⊆ Point.overOpen U := by
            change (c0.restrOpen (Point.overOpen U) (Point.isOpen_overOpen U)).source ⊆ _
            rw [OpenPartialHomeomorph.restrOpen_source]
            exact Set.inter_subset_right
          let V : TopologicalSpace.Opens (ComplexPoint Y) := ⟨c.source, c.open_source⟩
          let W : TopologicalSpace.Opens (Fin m → ℂ) := ⟨c.target, c.open_target⟩
          let e : V ≃ₜ W := c.toHomeomorphSourceTarget
          have h₁ : ∀ (z : ComplexPoint Y) {w : Fin m → ℂ},
              w ∈ (c.symm.trans (ComplexPoint.localChart Y m z)).source →
              AnalyticAt ℂ (fun v ↦ ComplexPoint.localChart Y m z (c.symm v)) w := by
            intro z w hw
            have hR : w ∈ (c0.restrOpen (Point.overOpen U)
                (Point.isOpen_overOpen U)).target := by
              change w ∈ c.target
              exact hw.1
            change w ∈ c0.target ∩ c0.symm ⁻¹' Point.overOpen U at hR
            have h0 : w ∈ (b.trans g).target := by
              change w ∈ c0.target
              exact hR.1
            rw [OpenPartialHomeomorph.trans_target] at h0
            have hwg : w ∈ g.target := h0.1
            have hgb : g.symm w ∈ b.target := h0.2
            have hwsource : (b.symm (g.symm w)) ∈
                (ComplexPoint.localChart Y m z).source := by
              simpa [c, OpenPartialHomeomorph.coe_restrOpen_symm, c0,
                OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply] using hw.2
            have htrans : g.symm w ∈
                (b.symm.trans (ComplexPoint.localChart Y m z)).source := by
              rw [OpenPartialHomeomorph.trans_source]
              exact ⟨hgb, hwsource⟩
            have hA := ComplexPoint.analyticAt_localChart_transition Y m y z htrans
            have hB := hginv w hwg
            have hcomp := hA.comp hB
            change AnalyticAt ℂ
              ((fun v ↦ ComplexPoint.localChart Y m z (b.symm v)) ∘ (g.symm : _ → _)) w
            convert hcomp using 1
          have h₂ : ∀ (z : ComplexPoint Y) {w : Fin m → ℂ},
              w ∈ ((ComplexPoint.localChart Y m z).symm.trans c).source →
              AnalyticAt ℂ (fun v ↦ c ((ComplexPoint.localChart Y m z).symm v)) w := by
            intro z w hw
            have hwsource : w ∈ (ComplexPoint.localChart Y m z).target := hw.1
            have hsrc : (ComplexPoint.localChart Y m z).symm w ∈ c.source := hw.2
            change (ComplexPoint.localChart Y m z).symm w ∈
              (c0.restrOpen (Point.overOpen U) (Point.isOpen_overOpen U)).source at hsrc
            rw [OpenPartialHomeomorph.restrOpen_source] at hsrc
            have hsrc0 : (ComplexPoint.localChart Y m z).symm w ∈ c0.source := by
              exact hsrc.1
            change (ComplexPoint.localChart Y m z).symm w ∈ (b.trans g).source at hsrc0
            rw [OpenPartialHomeomorph.trans_source] at hsrc0
            have hlocal : (ComplexPoint.localChart Y m z).symm w ∈ b.source := hsrc0.1
            have hgsource : b ((ComplexPoint.localChart Y m z).symm w) ∈ g.source := hsrc0.2
            have htrans : w ∈
                ((ComplexPoint.localChart Y m z).symm.trans b).source := by
              rw [OpenPartialHomeomorph.trans_source]
              exact ⟨hwsource, hlocal⟩
            have hA : AnalyticAt ℂ
                (fun v : Fin m → ℂ => b ((ComplexPoint.localChart Y m z).symm v)) w := by
              simpa only [b] using
                ComplexPoint.analyticAt_localChart_transition Y m z y htrans
            have hB : AnalyticAt ℂ (g : (Fin m → ℂ) → (Fin m → ℂ))
                (b ((ComplexPoint.localChart Y m z).symm w)) := hg _ hgsource
            have hcomp : AnalyticAt ℂ
                ((g : (Fin m → ℂ) → (Fin m → ℂ)) ∘
                  (fun v ↦ b ((ComplexPoint.localChart Y m z).symm v))) w := by
              exact AnalyticAt.comp
                (g := fun v : Fin m → ℂ => (g : (Fin m → ℂ) → (Fin m → ℂ)) v)
                (f := fun v : Fin m → ℂ => b ((ComplexPoint.localChart Y m z).symm v))
                (x := w) hB hA
            change AnalyticAt ℂ
              (fun v ↦ g (b ((ComplexPoint.localChart Y m z).symm v))) w
            exact hcomp
          refine ⟨V, hcy, hVsub, W, e, ?_, ?_⟩
          · intro x
            ext i
            have hx0 : (x : ComplexPoint Y) ∈ c0.source := by
              have hx : (x : ComplexPoint Y) ∈ c.source := x.property
              change (x : ComplexPoint Y) ∈
                (c0.restrOpen (Point.overOpen U) (Point.isOpen_overOpen U)).source at hx
              rw [OpenPartialHomeomorph.restrOpen_source] at hx
              exact hx.1
            change (x : ComplexPoint Y) ∈ (b.trans g).source at hx0
            rw [OpenPartialHomeomorph.trans_source] at hx0
            have hfx := hgf (x := b x) hx0.2
            change g (b x) i = Point.evaluate U (f i) x
            rw [hfx]
            change Point.evaluate U (f i) (b.symm (b x)) = _
            rw [b.left_inv hx0.1]
          · refine ⟨c, rfl, rfl, ?_, ?_, ?_, ?_⟩
            · intro x
              rfl
            · intro w
              rfl
            · have hbmax : b ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint Y) := by
                exact IsManifold.subset_maximalAtlas (by exact ⟨y, rfl⟩)
              have hc0max : c0 ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint Y) := by
                simpa [c0] using Manifold.trans_mem_maximalAtlas hbmax hgmem
              change c0.restrOpen (Point.overOpen U) (Point.isOpen_overOpen U) ∈ _
              rw [OpenPartialHomeomorph.restrOpen_eq_restr]
              exact restr_mem_maximalAtlas _ hc0max (Point.isOpen_overOpen U)
            · exact ⟨h₁, h₂⟩
        · intro hproper
          exact proper_analytic_points_compact Y


end HodgeAtoms
