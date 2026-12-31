module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.galois_orbit_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.generic_orbit
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.inertia_test_evaluation

public import Mathlib.RingTheory.Valuation.Algebraic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.orbit_valuation

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Solve a powered chart cocycle and match the valuation by an invariant denominator. -/
@[blueprint "generic_cocycle_solution"]
theorem genericCocycleSolution
    {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X)
    (_hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      hX.W.objects.prop T x)
    {U : Scheme.{u}} [IsAffine U] [AlgebraicGeometry.IsIntegral U] [Nonempty U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    [IsIso (toSheafify (etaleTopology X.X.toSchPseudofunctor)
      (structurePresheaf X.X.toSchPseudofunctor))] :
    let J := etaleTopology X.X.toSchPseudofunctor
    let F := structurePresheaf X.X.toSchPseudofunctor
    let R : Sheaf J CommRingCat.{u + 1} := (presheafToSheaf J CommRingCat.{u + 1}).obj F
    let N := IntegralSubstack.genericStabilizerOrder X hX
    ∀ (d : ∀ {T : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
        (_p _q : T ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)),
        (↑(R.obj.obj (op T)))ˣ),
      (∀ {S T : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
        (φ : S ⟶ T)
        (p q : T ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)),
        Units.map (R.obj.map φ.op).hom (d p q) = d (φ ≫ p) (φ ≫ q)) →
      (∀ {T : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
        (p q r : T ⟶ (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)),
        d p q * d q r = d p r) →
      ∃ h : U.functionField, h ≠ 0 ∧
        (∀ {D : Scheme.{u}} [AlgebraicGeometry.IsIntegral D] [IsAffine D] [Nonempty D]
          (tD : StackInGroupoids.Hom (schemeStack D) X.X)
          (htD : IsRepresentableWith (HoldsViaSome @Etale) tD)
          (p q : (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
            AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶
            (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
              AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))
          (f g : D ⟶ U) [IsDominant f] [IsDominant g],
          EtaleSiteHom.φ p = AlgSpace.ofScheme.map f →
          EtaleSiteHom.φ q = AlgSpace.ofScheme.map g →
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) h =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) h *
              D.germToFunctionField ⊤
                (representedGlobalSectionsEvaluation D
                  (((inv (toSheafify J F)).app
                    (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
                      AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom
                    (↑(d p q) ^ N)))) ∧
        ∀ (Γ : Type u) [LinearOrderedCommGroupWithZero Γ] (v : Valuation U.functionField Γ),
          ∃ (m : ℕ) (y : U.functionField), 0 < m ∧ v h ^ m = v y ∧
        ∀ {D : Scheme.{u}} [AlgebraicGeometry.IsIntegral D] [IsAffine D] [Nonempty D]
          (tD : StackInGroupoids.Hom (schemeStack D) X.X)
          (htD : IsRepresentableWith (HoldsViaSome @Etale) tD)
          (p q : (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
            AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶
            (⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
              AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))
          (f g : D ⟶ U) [IsDominant f] [IsDominant g],
          EtaleSiteHom.φ p = AlgSpace.ofScheme.map f →
          EtaleSiteHom.φ q = AlgSpace.ofScheme.map g →
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) y =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) y := by
  intro J F R N d hnatd hcocd
  let Uobj : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj U, t, ht⟩
  have hW : IsAlgebraicSpace (chartFibrePresheaf Uobj Uobj) :=
    chartFibrePresheaf_isAlgebraicSpace X.X hX.isDeligneMumford Uobj Uobj
  have hv : IsRepresentableWith (HoldsViaSome @Etale)
      (show (ofAlgSpace ⟨chartFibrePresheaf Uobj Uobj, hW⟩).toSchPseudofunctor ⟶
          X.X.toSchPseudofunctor from
        HodgeAtoms.Stack.ofPresheafHom (chartFibreFst Uobj Uobj) ≫ Uobj.v) :=
    compositionRepresentableEtale _ _
      ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale Uobj Uobj hW)) ht
  let Robj : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
    chartFibreObject hW hv
  let π1 : Robj ⟶ Uobj := chartFibreProj₁ hW hv
  let π2 : Robj ⟶ Uobj := chartFibreProj₂ hW hv
  let D0 : (↑(R.obj.obj (op Robj)))ˣ := d π1 π2
  have hpull : ∀ {T : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
      (p q : T ⟶ Uobj),
      d p q = Units.map (R.obj.map (chartFibreLift hW hv p q).op).hom D0 := by
    intro T p q
    have h1 := hnatd (chartFibreLift hW hv p q) π1 π2
    rw [chartFibreLift_fst, chartFibreLift_snd] at h1
    exact h1.symm
  -- The remaining geometric data: split the generic source fibre over a finite
  -- Galois extension, index the distinct target embeddings, and identify the
  -- powered transport coefficients with the field-lemma cocycle.
  have hdata : ∃ (K : Type u) (Ω : Type u) (I : Type u)
      (instK : Field K) (instΩ : Field Ω)
      (instAlg : Algebra U.functionField K)
      (instFin : FiniteDimensional U.functionField K)
      (instGal : IsGalois U.functionField K) (instI : Finite I),
      letI := instK
      letI := instΩ
      letI := instAlg
      letI := instFin
      letI := instGal
      letI := instI
      ∃ (τ : K →+* Ω) (i0 : I)
      (e : I → (U.functionField →+* K)) (_ : Function.Injective e)
      (_ : e i0 = algebraMap U.functionField K)
      (c : I → I → Kˣ) (_ : ∀ i j k : I, c i j * c j k = c i k)
      (_ : ∀ i : I, ∃ σ : K →+* Ω,
        ∀ a : U.functionField, σ (e i0 a) = τ (e i a))
      (_ : ∀ (i : I) (σ : K →+* Ω),
        (∀ a : U.functionField, σ (e i0 a) = τ (e i a)) →
        ∃ p : Equiv.Perm I, p i0 = i ∧
          (∀ j a, σ (e j a) = τ (e (p j) a)) ∧
          (∀ j, σ ((c j i0 : Kˣ) : K) = τ ((c (p j) i : Kˣ) : K))),
      ∀ {D : Scheme.{u}} [AlgebraicGeometry.IsIntegral D] [IsAffine D] [Nonempty D]
        (tD : StackInGroupoids.Hom (schemeStack D) X.X)
        (htD : IsRepresentableWith (HoldsViaSome @Etale) tD)
        (p q : (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶ Uobj)
        (f g : D ⟶ U) [IsDominant f] [IsDominant g],
        EtaleSiteHom.φ p = AlgSpace.ofScheme.map f →
        EtaleSiteHom.φ q = AlgSpace.ofScheme.map g →
        ∃ (Ω' : Type u) (instΩ' : Field Ω'),
          letI := instΩ'
          ∃ (φD : D.functionField →+* Ω') (ψ : K →+* Ω'),
          (∀ a : U.functionField,
            φD ((AlgebraicGeometry.Scheme.Hom.functionFieldMap f) a) =
              ψ (e i0 a)) ∧
          ∃ i : I,
            (∀ a : U.functionField,
              φD ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g) a) =
                ψ (e i a)) ∧
            φD (D.germToFunctionField ⊤
              (representedGlobalSectionsEvaluation D
                (((inv (toSheafify J F)).app
                  (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
                    AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom
                  (↑(d p q) ^ N)))) = ψ ((c i0 i : Kˣ) : K) := by
    obtain ⟨K, Ω, I, instK, instΩ, instAlg, instFin, instGal, instI, τ, i0, e,
      heinj, he0, hexists, hpermGeom, hpoints, hcompΩ, hexhaust⟩ :=
      exists_genericOrbit X hX _hall t ht
    let := instK
    let := instΩ
    let := instAlg
    let := instFin
    let := instGal
    let := instI
    obtain ⟨eval, diag, _hformula, hbc, hsrcbc, htgtbc, hdiagsrc, hdiagttgt,
      hdiageval, hcompPt, hinertia, htest⟩ :=
      poweredValue_inertia_testEvaluation X hX _hall t ht d hnatd hcocd
    choose r hsrc htgt using hpoints
    have hgencomp : ∀ {L M : Type u} [Field L] [Field M] (ψ : L →+* M)
        (φ : U.functionField →+* L),
        Spec.map (CommRingCat.ofHom ψ) ≫
            (Spec.map (CommRingCat.ofHom φ) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) =
          Spec.map (CommRingCat.ofHom (ψ.comp φ)) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
      intro L M _ _ ψ φ
      rw [← Category.assoc, ← Spec.map_comp]
      rfl
    have hgenext : ∀ {L : Type u} [Field L] {φ ψ : U.functionField →+* L},
        (∀ a : U.functionField, φ a = ψ a) →
        Spec.map (CommRingCat.ofHom φ) ≫ TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U =
          Spec.map (CommRingCat.ofHom ψ) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
      intro L _ φ ψ h
      have hφψ : φ = ψ := RingHom.ext h
      rw [hφψ]
    let u : I → Kˣ := fun i => (eval (r i)) ^ N
    have hu0 : u i0 = 1 := by
      have h := hinertia (e i0) (r i0)
        (diag (Spec.map (CommRingCat.ofHom (e i0)) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U))
        (hsrc i0) (hdiagsrc _) ((htgt i0).trans (hdiagttgt _).symm)
      rw [hdiageval] at h
      simpa [u] using h
    let c : I → I → Kˣ := fun i j => (u i)⁻¹ * u j
    have hc : ∀ i j k : I, c i j * c j k = c i k := by
      intro i j k
      show (u i)⁻¹ * u j * ((u j)⁻¹ * u k) = (u i)⁻¹ * u k
      group
    have hperm : ∀ (i : I) (σ : K →+* Ω),
        (∀ a : U.functionField, σ (e i0 a) = τ (e i a)) →
        ∃ p : Equiv.Perm I, p i0 = i ∧
          (∀ j a, σ (e j a) = τ (e (p j) a)) ∧
          ∀ j, σ ((c j i0 : Kˣ) : K) = τ ((c (p j) i : Kˣ) : K) := by
      intro i σ hσ
      obtain ⟨p, hp0, hpemb⟩ := hpermGeom i σ hσ
      refine ⟨p, hp0, hpemb, ?_⟩
      intro j
      obtain ⟨γ, hγsrc, hγtgt⟩ := hcompΩ i σ hσ j
      have hcompEq : yoneda.preimage
            ((AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom τ)) ≫ r i).hom ≫
              (EtaleSiteHom.φ π2).hom) =
          yoneda.preimage
            ((AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom σ)) ≫ r j).hom ≫
              (EtaleSiteHom.φ π1).hom) := by
        rw [htgtbc, hsrcbc, htgt i, hsrc j, hgencomp, hgencomp]
        exact hgenext (fun a => (hσ a).symm)
      obtain ⟨γ', hγ'src, hγ'tgt, hγ'eval⟩ := hcompPt _ _ hcompEq
      have hpathbc := (hsrcbc τ (r (p j))).trans
        ((congrArg (Spec.map (CommRingCat.ofHom τ) ≫ ·) (hsrc (p j))).trans
          (hgencomp τ (e i0)))
      have htgtγ := hγtgt.trans
        ((hgenext (hpemb j)).trans
          ((htgtbc τ (r (p j))).trans
            ((congrArg (Spec.map (CommRingCat.ofHom τ) ≫ ·) (htgt (p j))).trans
              (hgencomp τ (e (p j))))).symm)
      have e1 := hinertia (τ.comp (e i0)) γ _ hγsrc hpathbc htgtγ
      have hpathα1 := (hsrcbc τ (r i)).trans
        ((congrArg (Spec.map (CommRingCat.ofHom τ) ≫ ·) (hsrc i)).trans
          (hgencomp τ (e i0)))
      have hpathα2 := (htgtbc σ (r j)).trans
        ((congrArg (Spec.map (CommRingCat.ofHom σ) ≫ ·) (htgt j)).trans
          (hgencomp σ (e j)))
      have e2 := hinertia (τ.comp (e i0)) γ γ' hγsrc
        (hγ'src.trans hpathα1)
        (hγtgt.trans (hpathα2.symm.trans hγ'tgt.symm))
      have hkey : τ ((u (p j) : Kˣ) : K) =
          τ ((u i : Kˣ) : K) * σ ((u j : Kˣ) : K) := by
        have v1 : ((eval (AlgSpace.ofScheme.map
              (Spec.map (CommRingCat.ofHom τ)) ≫ r (p j)) : Ωˣ) : Ω) ^ N =
            τ ((u (p j) : Kˣ) : K) := by
          rw [hbc]
          simp [u, map_pow]
        have v2 : ((eval γ' : Ωˣ) : Ω) ^ N =
            τ ((u i : Kˣ) : K) * σ ((u j : Kˣ) : K) := by
          rw [hγ'eval, hbc, hbc]
          simp [u, map_pow, mul_pow]
        have w1 := congrArg Units.val e1
        have w2 := congrArg Units.val e2
        simp only [Units.val_pow_eq_pow_val] at w1 w2
        rw [← v1, ← w1, w2, v2]
      have hc1 : c j i0 = (u j)⁻¹ := by simp [c, hu0]
      have hc2 : c (p j) i = (u (p j))⁻¹ * u i := rfl
      have hτne : τ ((u i : Kˣ) : K) ≠ 0 :=
        (map_ne_zero_iff τ τ.injective).2 (Units.ne_zero _)
      rw [hc1, hc2]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hkey]
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hτne, mul_one]
    have hdataTest : ∀ {D : Scheme.{u}} [AlgebraicGeometry.IsIntegral D] [IsAffine D] [Nonempty D]
        (tD : StackInGroupoids.Hom (schemeStack D) X.X)
        (htD : IsRepresentableWith (HoldsViaSome @Etale) tD)
        (p q : (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶ Uobj)
        (f g : D ⟶ U) [IsDominant f] [IsDominant g],
        EtaleSiteHom.φ p = AlgSpace.ofScheme.map f →
        EtaleSiteHom.φ q = AlgSpace.ofScheme.map g →
        ∃ (Ω' : Type u) (instΩ' : Field Ω'),
          letI := instΩ'
          ∃ (φD : D.functionField →+* Ω') (ψ : K →+* Ω'),
          (∀ a : U.functionField,
            φD ((AlgebraicGeometry.Scheme.Hom.functionFieldMap f) a) =
              ψ (e i0 a)) ∧
          ∃ i : I,
            (∀ a : U.functionField,
              φD ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g) a) =
                ψ (e i a)) ∧
            φD (D.germToFunctionField ⊤
              (representedGlobalSectionsEvaluation D
                (((inv (toSheafify J F)).app
                  (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
                    AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom
                  (↑(d p q) ^ N)))) = ψ ((c i0 i : Kˣ) : K) := by
      intro D _ _ _ tD htD p q f g _ _ hφp hφq
      obtain ⟨Ω', instΩ', φD, ψ, hψf, i, hψg⟩ := hexhaust tD htD p q f g hφp hφq
      let := instΩ'
      refine ⟨Ω', instΩ', φD, ψ, hψf, i, hψg, ?_⟩
      obtain ⟨α, -, hαsrc, hαtgt, hαeval⟩ := htest tD htD p q f g hφp hφq φD
      have hpathsrc := (hsrcbc ψ (r i)).trans
        ((congrArg (Spec.map (CommRingCat.ofHom ψ) ≫ ·) (hsrc i)).trans
          (hgencomp ψ (e i0)))
      have hpathtgt := (htgtbc ψ (r i)).trans
        ((congrArg (Spec.map (CommRingCat.ofHom ψ) ≫ ·) (htgt i)).trans
          (hgencomp ψ (e i)))
      have e1 := hinertia
        (φD.comp (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom) α _
        hαsrc (hpathsrc.trans (hgenext (φ := φD.comp (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom) (ψ := ψ.comp (e i0)) hψf).symm)
        (by rw [hαtgt,
          hgenext (φ := φD.comp (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom)
            (ψ := ψ.comp (e i)) hψg, ← hpathtgt])
      have hβval : ((eval (AlgSpace.ofScheme.map
            (Spec.map (CommRingCat.ofHom ψ)) ≫ r i) : Ω'ˣ) : Ω') ^ N =
          ψ ((u i : Kˣ) : K) := by
        rw [hbc]
        simp [u, map_pow]
      have hαval : ((eval α : Ω'ˣ) : Ω') ^ N =
          φD (D.germToFunctionField ⊤
            (representedGlobalSectionsEvaluation D
              (((inv (toSheafify J F)).app
                (op (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
                  AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom
                (↑(d p q) ^ N)))) := by
        rw [hαeval]
        simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
          RingHom.comp_apply, ← map_pow]
        rfl
      have w1 := congrArg Units.val e1
      simp only [Units.val_pow_eq_pow_val] at w1
      rw [← hαval, w1, hβval]
      simp [c, hu0]
    exact ⟨K, Ω, I, instK, instΩ, instAlg, instFin, instGal, instI, τ, i0, e,
      heinj, he0, c, hc, hexists, hperm, hdataTest⟩
  obtain ⟨K, Ω, I, instK, instΩ, instAlg, instFin, instGal, instI, τ, i0, e,
    heinj, he0, c, hc, hexists, hperm, hfin⟩ := hdata
  let := instK
  let := instΩ
  let := instAlg
  let := instFin
  let := instGal
  let := instI
  have hmain : ∃ h : U.functionField, h ≠ 0 ∧
      ∀ i, e i h = ((c i0 i : Kˣ) : K) * (e i0 h) :=
    HodgeAtoms.exists_nonzero_of_galois_orbit_descent τ i0 e heinj he0 c hc
      hexists hperm
  obtain ⟨h, hhne, hhK⟩ := hmain
  refine ⟨h, hhne, ?_, ?_⟩
  · intro D _ _ _ tD htD p q f g _ _ hφp hφq
    obtain ⟨Ω', instΩ', φD, ψ, hψf, i, hψg, hψc⟩ := hfin tD htD p q f g hφp hφq
    let := instΩ'
    apply RingHom.injective φD
    rw [map_mul, hψg h, hhK i, map_mul, ← hψf h, ← hψc]
    exact mul_comm _ _
  · intro Γ _ v
    obtain ⟨m, y, hm, hv, hy⟩ := HodgeAtoms.exists_invariant_same_value τ i0 e he0 hexists
      (fun i σ hσ => by
        obtain ⟨p, -, hp, -⟩ := hperm i σ hσ
        exact ⟨p, hp⟩) v h
    refine ⟨m, y, hm, hv, ?_⟩
    intro D _ _ _ tD htD p q f g _ _ hφp hφq
    obtain ⟨Ω', instΩ', φD, ψ, hψf, i, hψg, -⟩ := hfin tD htD p q f g hφp hφq
    apply RingHom.injective φD
    rw [hψg y, hy i, hψf y]

end HodgeAtoms.Stack
