module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Flat
import StacksFrontier.RingTheory.NaiveCotangent.Henselization
import StacksFrontier.RingTheory.NaiveCotangent.TwoTermDoubleQuasiIso
import StacksFrontier.RingTheory.NaiveCotangent.TwoTermFlatBaseChange
import StacksFrontier.RingTheory.NaiveCotangent.LocalizationBaseAndTarget

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms.RelativeAffineCotangentComparison

universe u

private noncomputable def selfToExtensionHom {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (P : Algebra.Extension.{u} R B) :
    (Algebra.Generators.self R B).toExtension.Hom P := by
  let g : MvPolynomial B R →ₐ[R] P.Ring :=
    MvPolynomial.aeval (Function.surjInv P.algebraMap_surjective)
  refine ⟨g.toRingHom, fun r => ?_, fun x => ?_⟩
  · change g (MvPolynomial.C r) = algebraMap R P.Ring r
    exact MvPolynomial.aeval_C _ r
  · change (algebraMap P.Ring B) (g x) =
      (algebraMap B B) ((MvPolynomial.aeval (R := R) (S₁ := B) id) x)
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun r => ?_) fun b => ?_ :
      (algebraMap P.Ring B).comp g.toRingHom =
        (MvPolynomial.aeval (R := R) (S₁ := B) id : MvPolynomial B R →+* B)) x
    · simp [g, IsScalarTower.algebraMap_apply R P.Ring B]
    · simp [g, Function.surjInv_eq P.algebraMap_surjective]

private lemma comparison_quasiIso_core
    (R B B' : Type u) [CommRing R] [CommRing B] [CommRing B']
    [Algebra R B] [Algebra R B'] [Algebra B B'] [IsScalarTower R B B']
    [Algebra.Etale B B']
    (P : Algebra.Extension.{u} R B) (Q : Algebra.Extension.{u} R B')
    [Algebra.Smooth R P.Ring] [Algebra.Smooth R Q.Ring]
    (φ : P.Hom Q) :
    let hR : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let CP : CochainComplex (ModuleCat.{u} B') ℤ :=
      HomologicalComplex.double (ModuleCat.ofHom (P.cotangentComplex.baseChange B')) hR
    let CQ : CochainComplex (ModuleCat.{u} B') ℤ :=
      HomologicalComplex.double (ModuleCat.ofHom Q.cotangentComplex) hR
    let cφ : CP ⟶ CQ :=
      HomologicalComplex.mkHomFromDouble hR (by decide)
        (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange B') ≫
          (HomologicalComplex.doubleXIso₀ _ hR).inv)
        (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B') ≫
          (HomologicalComplex.doubleXIso₁ _ hR (by decide)).inv)
        (by
          rw [HomologicalComplex.double_d _ hR (by decide)]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
          induction x using TensorProduct.inductionOn with
          | tmul b y =>
            simp [Algebra.Extension.CotangentSpace.map_cotangentComplex]
          | add x y hx hy => simp_all)
        (fun k _hk => by
          rw [HomologicalComplex.double_d_eq_zero₀ _ hR _ _ (by decide), Limits.comp_zero])
    QuasiIso cφ := by
  intro hR CP CQ cφ
  have : Module.Flat B B' := Algebra.Smooth.flat B B'
  let T₁ : Stacks.NaiveCotangent.TwoTerm.{u, u, u} B' :=
    (Stacks.NaiveCotangent.nlOfExtension P).baseChange B'
  let T₂ : Stacks.NaiveCotangent.TwoTerm.{u, u, u} B' := Stacks.NaiveCotangent.nlOfExtension Q
  let f : Stacks.NaiveCotangent.ChainMap T₁ T₂ :=
    { f₁ := (Algebra.Extension.Cotangent.map φ).liftBaseChange B'
      f₀ := (Algebra.Extension.CotangentSpace.map φ).liftBaseChange B'
      comm := by
        apply LinearMap.ext
        intro (x : B' ⊗[B] P.Cotangent)
        change Q.cotangentComplex (((Algebra.Extension.Cotangent.map φ).liftBaseChange B') x) =
          ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B')
            ((P.cotangentComplex.baseChange B') x)
        induction x using TensorProduct.inductionOn with
        | tmul b y =>
          simp only [LinearMap.liftBaseChange_tmul, LinearMap.baseChange_tmul, map_smul,
            Algebra.Extension.CotangentSpace.map_cotangentComplex]
        | add x y hx hy =>
          simp only [map_add, hx, hy] }
  have hH₁ : Function.Bijective f.onH₁ := by
    let S_B := (Algebra.Generators.self R B).toExtension
    let S_B' := (Algebra.Generators.self R B').toExtension
    have : Algebra.FormallySmooth R S_B.Ring :=
      inferInstanceAs (Algebra.FormallySmooth R (MvPolynomial B R))
    have : Algebra.FormallySmooth R S_B'.Ring :=
      inferInstanceAs (Algebra.FormallySmooth R (MvPolynomial B' R))
    let eP : S_B.H1Cotangent ≃ₗ[B] P.H1Cotangent :=
      Algebra.Extension.H1Cotangent.equivOfFormallySmooth S_B P
    let eQ : S_B'.H1Cotangent ≃ₗ[B'] Q.H1Cotangent :=
      Algebra.Extension.H1Cotangent.equivOfFormallySmooth S_B' Q
    have hind : (CommAlgCat.etale.{u} B).ind.{u} (CommAlgCat.of B B') :=
      CategoryTheory.ObjectProperty.le_ind (CommAlgCat.etale.{u} B)
        (CommAlgCat.of B B') inferInstance
    have htop : Function.Bijective ((Algebra.H1Cotangent.map R R B B').liftBaseChange B') :=
      Stacks.Algebra.h1Cotangent_liftBaseChange_bijective_of_ind_etale R B B' hind
    have hsq : eQ.toLinearMap ∘ₗ ((Algebra.H1Cotangent.map R R B B').liftBaseChange B') =
        ((Algebra.Extension.H1Cotangent.map φ).liftBaseChange B') ∘ₗ (eP.baseChange B B').toLinearMap := by
      apply LinearMap.ext
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul b' x =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.liftBaseChange_tmul,
          LinearEquiv.baseChange_tmul, map_smul]
        congr 1
        let ψ₁ : S_B.Hom P := selfToExtensionHom P
        let ψ₂ : S_B'.Hom Q := selfToExtensionHom Q
        let ψ₀ : S_B.Hom S_B' :=
          (Algebra.Generators.defaultHom (Algebra.Generators.self R B)
            (Algebra.Generators.self R B')).toExtensionHom
        change eQ (Algebra.Extension.H1Cotangent.map ψ₀ x) =
          Algebra.Extension.H1Cotangent.map φ (eP x)
        rw [Algebra.Extension.H1Cotangent.equivOfFormallySmooth_apply ψ₂,
          Algebra.Extension.H1Cotangent.equivOfFormallySmooth_apply ψ₁,
          ← Algebra.Extension.H1Cotangent.map_comp_apply,
          ← Algebra.Extension.H1Cotangent.map_comp_apply]
        exact congrFun (congrArg DFunLike.coe
          (Algebra.Extension.H1Cotangent.map_eq (ψ₂.comp ψ₀) (φ.comp ψ₁))) x
      | add x y hx hy => simp [map_add, hx, hy]
    have hH1_bij : Function.Bijective ((Algebra.Extension.H1Cotangent.map φ).liftBaseChange B') := by
      have hcomp_bij : Function.Bijective
          (((Algebra.Extension.H1Cotangent.map φ).liftBaseChange B') ∘
            (eP.baseChange B B')) := by
        have hfun : (((Algebra.Extension.H1Cotangent.map φ).liftBaseChange B') ∘
            (eP.baseChange B B')) = eQ ∘ ((Algebra.H1Cotangent.map R R B B').liftBaseChange B') :=
          funext fun x => (congrArg (fun g : _ →ₗ[B'] _ => g x) hsq).symm
        rw [hfun]
        exact eQ.bijective.comp htop
      exact (Function.Bijective.of_comp_iff _ (eP.baseChange B B').bijective).mp hcomp_bij
    have hcomm_ι : ∀ w : B' ⊗[B] P.H1Cotangent,
        ((Algebra.Extension.Cotangent.map φ).liftBaseChange B')
          ((P.h1Cotangentι.baseChange B') w) =
          Q.h1Cotangentι (((Algebra.Extension.H1Cotangent.map φ).liftBaseChange B') w) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul b' z =>
        simp only [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, map_smul]
        rfl
      | add a b ha hb =>
        simp only [map_add, ha, hb]
    have hker : LinearMap.ker T₁.d = LinearMap.range (P.h1Cotangentι.baseChange B') :=
      Stacks.NaiveCotangent.ker_baseChange_eq_range_baseChange_subtype (T := B')
        (Stacks.NaiveCotangent.nlOfExtension P)
    refine Stacks.NaiveCotangent.bijective_onH₁_of_bijOn f ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hx ⊢
      have := congrArg (fun g : T₁.X₁ →ₗ[B'] T₂.X₀ => g x) f.comm
      simpa [hx] using this
    · intro x hx y hy hxy
      rw [SetLike.mem_coe, hker] at hx hy
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      congr 1
      apply hH1_bij.1
      apply Algebra.Extension.h1Cotangentι_injective
      rw [← hcomm_ι u, ← hcomm_ι v]
      exact hxy
    · intro y hy
      obtain ⟨u, hu⟩ := hH1_bij.2 (show Q.H1Cotangent from ⟨y, hy⟩)
      refine ⟨(P.h1Cotangentι.baseChange B') u, ?_, ?_⟩
      · change (P.h1Cotangentι.baseChange B') u ∈ T₁.d.ker
        rw [hker]
        exact ⟨u, rfl⟩
      · change ((Algebra.Extension.Cotangent.map φ).liftBaseChange B')
            ((P.h1Cotangentι.baseChange B') u) = y
        rw [hcomm_ι u, hu]
        rfl
  have hH₀ : Function.Bijective f.onH₀ := by
    let p₁ : T₁.X₀ →ₗ[B'] B' ⊗[B] Ω[B⁄R] := P.toKaehler.baseChange B'
    let p₂ : T₂.X₀ →ₗ[B'] Ω[B'⁄R] := Q.toKaehler
    let m : B' ⊗[B] Ω[B⁄R] →ₗ[B'] Ω[B'⁄R] := KaehlerDifferential.mapBaseChange R B B'
    have hp₁_surj : Function.Surjective p₁ :=
      LinearMap.lTensor_surjective B' P.toKaehler_surjective
    have hp₁_ker : LinearMap.ker p₁ = LinearMap.range T₁.d :=
      LinearMap.exact_iff.mp (Stacks.NaiveCotangent.exact_baseChange (T := B')
        P.exact_cotangentComplex_toKaehler P.toKaehler_surjective)
    have hp₂_ker : LinearMap.ker p₂ = LinearMap.range T₂.d :=
      LinearMap.exact_iff.mp Q.exact_cotangentComplex_toKaehler
    have hsq : p₂ ∘ₗ f.f₀ = m ∘ₗ p₁ := by
      apply LinearMap.ext
      intro (w : B' ⊗[B] P.CotangentSpace)
      change Q.toKaehler (((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B') w) =
        KaehlerDifferential.mapBaseChange R B B' ((P.toKaehler.baseChange B') w)
      induction w using TensorProduct.inductionOn with
      | tmul b' z =>
        simp only [LinearMap.liftBaseChange_tmul, LinearMap.baseChange_tmul, map_smul,
          KaehlerDifferential.mapBaseChange_tmul]
        congr 1
        induction z using TensorProduct.inductionOn with
        | tmul b ω =>
          have hmem : ω ∈ Submodule.span P.Ring (Set.range (KaehlerDifferential.D R P.Ring)) := by
            rw [KaehlerDifferential.span_range_derivation]; trivial
          refine Submodule.span_induction (p := fun ω _ =>
              Q.toKaehler (Algebra.Extension.CotangentSpace.map φ (b ⊗ₜ[P.Ring] ω)) =
                KaehlerDifferential.map R R B B' (P.toKaehler (b ⊗ₜ[P.Ring] ω)))
            ?_ ?_ ?_ ?_ hmem
          · rintro _ ⟨a, rfl⟩
            simp only [Algebra.Extension.CotangentSpace.map_tmul, Algebra.Extension.toKaehler,
              KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, map_smul]
            rw [algebraMap_smul]
            exact congrArg (b • KaehlerDifferential.D R B' ·) (φ.algebraMap_toRingHom a)
          · simp
          · intro x y _ _ hx hy
            simp only [TensorProduct.tmul_add, map_add, hx, hy]
          · intro r x _ hx
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
            have h0 : ((algebraMap P.Ring B r * b) ⊗ₜ[P.Ring] x : P.CotangentSpace) =
                (algebraMap P.Ring B r) • (b ⊗ₜ[P.Ring] x : P.CotangentSpace) :=
              (TensorProduct.smul_tmul' (algebraMap P.Ring B r) b x).symm
            rw [h0, map_smul, LinearMap.map_smul_of_tower, map_smul, LinearMap.map_smul_of_tower,
              hx]
        | add x y hx hy => simp only [map_add, hx, hy]
      | add x y hx hy => simp only [map_add, hx, hy]
    have hm_bij : Function.Bijective m :=
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B B').bijective
    exact Stacks.NaiveCotangent.bijective_onH₀_of_surjective_square (B' ⊗[B] Ω[B⁄R]) Ω[B'⁄R] f
      p₁ p₂ m hp₁_surj hp₁_ker hp₂_ker hsq hm_bij
  have hqi := Stacks.TwoTermDoubleQuasiIso.quasiIso_mapDouble (f := f) hR ⟨hH₁, hH₀⟩
  have heq : Stacks.TwoTermDoubleQuasiIso.mapDouble f hR = cφ := by
    apply HomologicalComplex.hom_ext
    intro n
    by_cases hn₁ : n = -1
    · subst n; rfl
    by_cases hn₀ : n = 0
    · subst n; rfl
    have h0 : Limits.IsZero (CQ.X n) := HomologicalComplex.isZero_double_X _ hR n hn₁ hn₀
    exact h0.eq_of_tgt _ _
  rwa [heq] at hqi

/-- The induced map in the affine cotangent comparison is an isomorphism on homology in degree −1. -/
@[blueprint "relative_affine_cotangent_comparison.comparison_quasi_isomorphism.homology_minus_one"]
private theorem comparisonQuasiIsomorphismHomologyMinusOne
    (R B B' : Type u) [CommRing R] [CommRing B] [CommRing B']
    [Algebra R B] [Algebra R B'] [Algebra B B'] [IsScalarTower R B B']
    [Algebra.Etale B B']
    (P : Algebra.Extension.{u} R B) (Q : Algebra.Extension.{u} R B')
    [Algebra.Smooth R P.Ring] [Algebra.Smooth R Q.Ring]
    (hP : ∀ x : PrimeSpectrum B,
      ∃ rs : List (Localization.AtPrime
        (x.asIdeal.comap (algebraMap P.Ring B))),
        RingTheory.Sequence.IsRegular
          (Localization.AtPrime (x.asIdeal.comap (algebraMap P.Ring B))) rs ∧
        Ideal.map
          (algebraMap P.Ring (Localization.AtPrime
            (x.asIdeal.comap (algebraMap P.Ring B)))) P.ker = Ideal.ofList rs)
    (hQ : ∀ x : PrimeSpectrum B',
      ∃ rs : List (Localization.AtPrime
        (x.asIdeal.comap (algebraMap Q.Ring B'))),
        RingTheory.Sequence.IsRegular
          (Localization.AtPrime (x.asIdeal.comap (algebraMap Q.Ring B'))) rs ∧
        Ideal.map
          (algebraMap Q.Ring (Localization.AtPrime
            (x.asIdeal.comap (algebraMap Q.Ring B')))) Q.ker = Ideal.ofList rs)
    (φ : P.Hom Q) :
    let hR : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let CP : CochainComplex (ModuleCat.{u} B') ℤ :=
      HomologicalComplex.double (ModuleCat.ofHom (P.cotangentComplex.baseChange B')) hR
    let CQ : CochainComplex (ModuleCat.{u} B') ℤ :=
      HomologicalComplex.double (ModuleCat.ofHom Q.cotangentComplex) hR
    let cφ : CP ⟶ CQ :=
      HomologicalComplex.mkHomFromDouble hR (by decide)
        (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange B') ≫
          (HomologicalComplex.doubleXIso₀ _ hR).inv)
        (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B') ≫
          (HomologicalComplex.doubleXIso₁ _ hR (by decide)).inv)
        (by
          rw [HomologicalComplex.double_d _ hR (by decide)]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
          induction x using TensorProduct.inductionOn with
          | tmul b y =>
            simp [Algebra.Extension.CotangentSpace.map_cotangentComplex]
          | add x y hx hy => simp_all)
        (fun k _hk => by
          rw [HomologicalComplex.double_d_eq_zero₀ _ hR _ _ (by decide), Limits.comp_zero])
    QuasiIsoAt cφ (-1) :=
  (quasiIso_iff _).mp (comparison_quasiIso_core R B B' P Q φ) (-1)


/-- The induced map in the affine cotangent comparison is an isomorphism on homology in degree 0. -/
@[blueprint "relative_affine_cotangent_comparison.comparison_quasi_isomorphism.homology_zero"]
private theorem comparisonQuasiIsomorphismHomologyZero
    (R B B' : Type u) [CommRing R] [CommRing B] [CommRing B']
    [Algebra R B] [Algebra R B'] [Algebra B B'] [IsScalarTower R B B']
    [Algebra.Etale B B']
    (P : Algebra.Extension.{u} R B) (Q : Algebra.Extension.{u} R B')
    [Algebra.Smooth R P.Ring] [Algebra.Smooth R Q.Ring]
    (hP : ∀ x : PrimeSpectrum B,
      ∃ rs : List (Localization.AtPrime
        (x.asIdeal.comap (algebraMap P.Ring B))),
        RingTheory.Sequence.IsRegular
          (Localization.AtPrime (x.asIdeal.comap (algebraMap P.Ring B))) rs ∧
        Ideal.map
          (algebraMap P.Ring (Localization.AtPrime
            (x.asIdeal.comap (algebraMap P.Ring B)))) P.ker = Ideal.ofList rs)
    (hQ : ∀ x : PrimeSpectrum B',
      ∃ rs : List (Localization.AtPrime
        (x.asIdeal.comap (algebraMap Q.Ring B'))),
        RingTheory.Sequence.IsRegular
          (Localization.AtPrime (x.asIdeal.comap (algebraMap Q.Ring B'))) rs ∧
        Ideal.map
          (algebraMap Q.Ring (Localization.AtPrime
            (x.asIdeal.comap (algebraMap Q.Ring B')))) Q.ker = Ideal.ofList rs)
    (φ : P.Hom Q) :
    let hR : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let CP : CochainComplex (ModuleCat.{u} B') ℤ :=
      HomologicalComplex.double (ModuleCat.ofHom (P.cotangentComplex.baseChange B')) hR
    let CQ : CochainComplex (ModuleCat.{u} B') ℤ :=
      HomologicalComplex.double (ModuleCat.ofHom Q.cotangentComplex) hR
    let cφ : CP ⟶ CQ :=
      HomologicalComplex.mkHomFromDouble hR (by decide)
        (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange B') ≫
          (HomologicalComplex.doubleXIso₀ _ hR).inv)
        (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B') ≫
          (HomologicalComplex.doubleXIso₁ _ hR (by decide)).inv)
        (by
          rw [HomologicalComplex.double_d _ hR (by decide)]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
          induction x using TensorProduct.inductionOn with
          | tmul b y =>
            simp [Algebra.Extension.CotangentSpace.map_cotangentComplex]
          | add x y hx hy => simp_all)
        (fun k _hk => by
          rw [HomologicalComplex.double_d_eq_zero₀ _ hR _ _ (by decide), Limits.comp_zero])
    QuasiIsoAt cφ (0) :=
  (quasiIso_iff _).mp (comparison_quasiIso_core R B B' P Q φ) 0


/-- Stacks Project, Lemma 37.13.13 (Tag 0FV4) and Lemma 10.134.2 (Tag 00S1): for an étale
map `B → B'` and smooth quotient presentations `P → B`, `Q → B'` whose kernels are locally
generated by regular sequences, the chain map `B' ⊗_B C_P → C_Q` of two-term conormal
complexes `[I/I² → B ⊗_P Ω_{P/R}]` (degrees `-1`, `0`) induced by a lift `φ : P → Q` is a
quasi-isomorphism of complexes of `B'`-modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.relative_affine_cotangent_comparison.comparison_quasi_isomorphism"]
theorem comparisonQuasiIsomorphism
    (R B B' : Type u) [CommRing R] [CommRing B] [CommRing B']
    [Algebra R B] [Algebra R B'] [Algebra B B'] [IsScalarTower R B B']
    [Algebra.Etale B B']
    (P : Algebra.Extension.{u} R B) (Q : Algebra.Extension.{u} R B')
    [Algebra.Smooth R P.Ring] [Algebra.Smooth R Q.Ring]
    (hP : ∀ x : PrimeSpectrum B,
      ∃ rs : List (Localization.AtPrime
        (x.asIdeal.comap (algebraMap P.Ring B))),
        RingTheory.Sequence.IsRegular
          (Localization.AtPrime (x.asIdeal.comap (algebraMap P.Ring B))) rs ∧
        Ideal.map
          (algebraMap P.Ring (Localization.AtPrime
            (x.asIdeal.comap (algebraMap P.Ring B)))) P.ker = Ideal.ofList rs)
    (hQ : ∀ x : PrimeSpectrum B',
      ∃ rs : List (Localization.AtPrime
        (x.asIdeal.comap (algebraMap Q.Ring B'))),
        RingTheory.Sequence.IsRegular
          (Localization.AtPrime (x.asIdeal.comap (algebraMap Q.Ring B'))) rs ∧
        Ideal.map
          (algebraMap Q.Ring (Localization.AtPrime
            (x.asIdeal.comap (algebraMap Q.Ring B')))) Q.ker = Ideal.ofList rs)
    (φ : P.Hom Q) :
    let hR : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let CP : CochainComplex (ModuleCat.{u} B') ℤ :=
      HomologicalComplex.double (ModuleCat.ofHom (P.cotangentComplex.baseChange B')) hR
    let CQ : CochainComplex (ModuleCat.{u} B') ℤ :=
      HomologicalComplex.double (ModuleCat.ofHom Q.cotangentComplex) hR
    let cφ : CP ⟶ CQ :=
      HomologicalComplex.mkHomFromDouble hR (by decide)
        (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange B') ≫
          (HomologicalComplex.doubleXIso₀ _ hR).inv)
        (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B') ≫
          (HomologicalComplex.doubleXIso₁ _ hR (by decide)).inv)
        (by
          rw [HomologicalComplex.double_d _ hR (by decide)]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
          induction x using TensorProduct.inductionOn with
          | tmul b y =>
            simp [Algebra.Extension.CotangentSpace.map_cotangentComplex]
          | add x y hx hy => simp_all)
        (fun k _hk => by
          rw [HomologicalComplex.double_d_eq_zero₀ _ hR _ _ (by decide), Limits.comp_zero])
    QuasiIso cφ := by
  let hR : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  let CP : CochainComplex (ModuleCat.{u} B') ℤ :=
    HomologicalComplex.double (ModuleCat.ofHom (P.cotangentComplex.baseChange B')) hR
  let CQ : CochainComplex (ModuleCat.{u} B') ℤ :=
    HomologicalComplex.double (ModuleCat.ofHom Q.cotangentComplex) hR
  let cφ : CP ⟶ CQ :=
    HomologicalComplex.mkHomFromDouble hR (by decide)
      (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange B') ≫
        (HomologicalComplex.doubleXIso₀ _ hR).inv)
      (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B') ≫
        (HomologicalComplex.doubleXIso₁ _ hR (by decide)).inv)
      (by
        rw [HomologicalComplex.double_d _ hR (by decide)]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        induction x using TensorProduct.inductionOn with
        | tmul b y => simp [Algebra.Extension.CotangentSpace.map_cotangentComplex]
        | add x y hx hy => simp_all)
      (fun k _ => by
        rw [HomologicalComplex.double_d_eq_zero₀ _ hR _ _ (by decide), Limits.comp_zero])
  change QuasiIso cφ
  have hMinus : QuasiIsoAt cφ (-1) :=
    comparisonQuasiIsomorphismHomologyMinusOne R B B' P Q hP hQ φ
  have hZero : QuasiIsoAt cφ 0 :=
    comparisonQuasiIsomorphismHomologyZero R B B' P Q hP hQ φ
  rw [quasiIso_iff]
  intro i
  by_cases hiMinus : i = -1
  · subst i
    exact hMinus
  by_cases hiZero : i = 0
  · subst i
    exact hZero
  have hCP : Limits.IsZero (CP.X i) := by
    dsimp [CP]
    exact HomologicalComplex.isZero_double_X _ hR i hiMinus hiZero
  have hCQ : Limits.IsZero (CQ.X i) := by
    dsimp [CQ]
    exact HomologicalComplex.isZero_double_X _ hR i hiMinus hiZero
  have hExactP : CP.ExactAt i := HomologicalComplex.ExactAt.of_isZero hCP
  have hExactQ : CQ.ExactAt i := HomologicalComplex.ExactAt.of_isZero hCQ
  exact (quasiIsoAt_iff_exactAt cφ i hExactP).2 hExactQ

end HodgeAtoms.RelativeAffineCotangentComparison
