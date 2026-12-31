module

public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.projective_space_of_forms
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator.local_trivialization
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.residueCubicFiberSpan
public import Mathlib.LinearAlgebra.Dual.Basis
import TauCeti.AlgebraicGeometry.ResidueField

attribute [local instance] MvPolynomial.gradedAlgebra

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open scoped BigOperators ChangeOfRings TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- From the chart ratio hypothesis for `F_y` over `K = κ(y)`, `F_y` is a `K`-scalar multiple
of the dual-basis evaluation of `residueCubicCoefficientMap y`. -/
theorem fiberSectionChartFormula_range_from_ratios
    (y : («def.parameter_space_of_cubics.projective_space_of_forms»).left)
    (F_y : ↥((ModuleCat.extendScalars
      (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        (((«def.parameter_space_of_cubics.projective_space_of_forms»).left.fromSpecResidueField y) ≫
          («def.parameter_space_of_cubics.projective_space_of_forms»).hom).appTop ≫
        (Scheme.ΓSpecIso
          ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)).hom).hom)).obj
      (ModuleCat.of ℂ ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3))))
    (e : Module.Basis Unit
        ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)
        ((moduleSpecΓFunctor (R :=
          («def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)).obj
          ((Scheme.Modules.pullback
            ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.fromSpecResidueField y)).obj
            (@Proj.twistingSheaf _ _ _ _ _
              (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
                ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ))
              (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ
                ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1)))) :
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»;
    let K := PV.left.residueField y;
    let r_y := PV.left.fromSpecResidueField y;
    let a : ℂ →+* K :=
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        (r_y ≫ PV.hom).appTop ≫
        (Scheme.ΓSpecIso K).hom).hom;
    letI : Module ℂ K := Module.compHom K a;
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3);
    let Vdual := V →ₗ[ℂ] ℂ;
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual;
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual;
    let O1 := @Proj.twistingSheaf _ _ _ _ _ 𝒜 (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual) 1;
    let memS1 (ψ : Vdual) : SymmetricAlgebra.ι ℂ Vdual ψ ∈ 𝒜 1 :=
      TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ;
    let eval_form (ψ : Vdual) := ((ModuleCat.extendScalars a).map (ModuleCat.ofHom ψ)) F_y;
    let E := {d : Fin 6 →₀ ℕ // d.degree = 3};
    letI : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype;
    (∀ (ψ ψ₀ : Vdual)
        (hy : y ∈ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι ℂ Vdual ψ₀)),
        eval_form ψ =
          ((PV.left.evaluation (Proj.basicOpen 𝒜 (SymmetricAlgebra.ι ℂ Vdual ψ₀)) y hy).hom
            ((Proj.awayToSection 𝒜 (SymmetricAlgebra.ι ℂ Vdual ψ₀)).hom
              (HomogeneousLocalization.Away.mk 𝒜 (memS1 ψ₀) 1
                (SymmetricAlgebra.ι ℂ Vdual ψ) (memS1 ψ)))) •
          eval_form ψ₀) →
      ∃ c₀ : K,
        F_y = c₀ • ∑ d : E,
          (e.dualBasis ()
            ((((Scheme.Modules.pullbackPushforwardAdjunction r_y).unit.app O1).app ⊤)
              (@AlgebraicGeometry.Proj.toTwistingSheaf _ _ _ _ _ 𝒜
                (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual) _ 1 rfl ⊤
                ⟨SymmetricAlgebra.ι ℂ Vdual ((MvPolynomial.lcoeff ℂ d.1).comp (Submodule.subtype _)),
                  memS1 ((MvPolynomial.lcoeff ℂ d.1).comp (Submodule.subtype _))⟩))) ⊗ₜ[ℂ, a]
            (⟨MvPolynomial.monomial d.1 1, MvPolynomial.isHomogeneous_monomial 1 d.2⟩ : V) := by
  classical
  intro PV K r_y a V Vdual 𝒜 O1 memS1 eval_form E hratio
  let O1_y := (Scheme.Modules.pullback r_y).obj O1
  let _ : Algebra ℂ K := a.toAlgebra
  let _ : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
  -- Step 1: find ψ₀ : Vdual with y ∈ D_+(ι ψ₀).
  have hψ₀ : ∃ ψ₀ : Vdual, y ∈ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι ℂ Vdual ψ₀) := by
    by_contra hnone
    push Not at hnone
    apply y.not_irrelevant_le
    rw [HomogeneousIdeal.irrelevant_le]
    intro n hn f hf
    have hrange_le : LinearMap.range (SymmetricAlgebra.ι ℂ Vdual) ≤
        y.asHomogeneousIdeal.toIdeal.restrictScalars ℂ := by
      rintro _ ⟨ψ, rfl⟩
      specialize hnone ψ
      change ¬ (SymmetricAlgebra.ι ℂ Vdual ψ ∉ y.asHomogeneousIdeal.toIdeal) at hnone
      exact not_not.mp hnone
    have hpow_le : ∀ k : ℕ, 0 < k →
        LinearMap.range (SymmetricAlgebra.ι ℂ Vdual) ^ k ≤
          y.asHomogeneousIdeal.toIdeal.restrictScalars ℂ := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simpa using hrange_le
        | succ k =>
          rw [pow_succ, Submodule.mul_le]
          intro a' ha' b' hb'
          exact Ideal.mul_mem_right b' y.asHomogeneousIdeal.toIdeal (ih (by omega) ha')
    exact hpow_le n hn hf
  obtain ⟨ψ₀, hy₀⟩ := hψ₀
  let U₀ := Proj.basicOpen 𝒜 (SymmetricAlgebra.ι ℂ Vdual ψ₀)
  let sO1 (ψ : Vdual) : Γ(O1, ⊤) :=
    @AlgebraicGeometry.Proj.toTwistingSheaf _ _ _ _ _ 𝒜
      (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual) _ 1 rfl ⊤
      ⟨SymmetricAlgebra.ι ℂ Vdual ψ, memS1 ψ⟩
  let η := (Scheme.Modules.pullbackPushforwardAdjunction r_y).unit.app O1
  let sy (ψ : Vdual) : (moduleSpecΓFunctor (R := K)).obj O1_y := η.app ⊤ (sO1 ψ)
  let q (ψ : Vdual) : K :=
    (PV.left.evaluation U₀ y hy₀).hom
      ((Proj.awayToSection 𝒜 (SymmetricAlgebra.ι ℂ Vdual ψ₀)).hom
        (HomogeneousLocalization.Away.mk 𝒜 (memS1 ψ₀) 1
          (SymmetricAlgebra.ι ℂ Vdual ψ) (memS1 ψ)))
  -- Step 2: pull back local_trivialization on D_+(ι ψ₀) to Spec K.
  have htop_le : (⊤ : (Spec K).Opens) ≤ r_y ⁻¹ᵁ U₀ := by
    intro x _
    change r_y x ∈ U₀
    rw [Scheme.fromSpecResidueField_apply]
    exact hy₀
  have hsy_ratio : ∀ ψ : Vdual, sy ψ = q ψ • sy ψ₀ := by
    intro ψ
    have hloc :=
      («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator.local_trivialization»
        𝒜 (memS1 ψ₀) 1
        (fr := sO1 ψ₀) (hfr := fun x => by
          change (sO1 ψ₀).1 x = _
          simp [sO1, pow_one])
        (_hm := le_rfl)).2
        (SymmetricAlgebra.ι ℂ Vdual ψ) (by simpa only [one_smul] using memS1 ψ)
        (sO1 ψ) (fun _ => rfl)
    change O1.presheaf.map (homOfLE (le_top : U₀ ≤ ⊤)).op (sO1 ψ) =
      ((Proj.awayToSection 𝒜 (SymmetricAlgebra.ι ℂ Vdual ψ₀)).hom
        (HomogeneousLocalization.Away.mk 𝒜 (memS1 ψ₀) 1
          (SymmetricAlgebra.ι ℂ Vdual ψ) (memS1 ψ))) •
        O1.presheaf.map (homOfLE (le_top : U₀ ≤ ⊤)).op (sO1 ψ₀) at hloc
    have hnat : ∀ (t : Γ(O1, ⊤)),
        O1_y.presheaf.map (homOfLE (Set.preimage_mono (le_top : U₀ ≤ ⊤)) : r_y ⁻¹ᵁ U₀ ⟶ r_y ⁻¹ᵁ ⊤).op
            (η.app ⊤ t) =
          η.app U₀ (O1.presheaf.map (homOfLE (le_top : U₀ ≤ ⊤)).op t) := fun t =>
      (ConcreteCategory.congr_hom (η.mapPresheaf.naturality (homOfLE (le_top : U₀ ≤ ⊤)).op) t).symm
    have hres_id : ∀ (z : Γ(O1_y, r_y ⁻¹ᵁ ⊤)),
        O1_y.presheaf.map (homOfLE htop_le : ⊤ ⟶ r_y ⁻¹ᵁ U₀).op
          (O1_y.presheaf.map (homOfLE (Set.preimage_mono (le_top : U₀ ≤ ⊤)) : r_y ⁻¹ᵁ U₀ ⟶ r_y ⁻¹ᵁ ⊤).op z) =
          z := by
      intro z
      have hcomp := congrArg (fun f => f z)
        (O1_y.presheaf.map_comp
          (homOfLE (Set.preimage_mono (le_top : U₀ ≤ ⊤)) : r_y ⁻¹ᵁ U₀ ⟶ r_y ⁻¹ᵁ ⊤).op
          (homOfLE htop_le : ⊤ ⟶ r_y ⁻¹ᵁ U₀).op).symm
      refine hcomp.trans ?_
      have heq : (homOfLE (Set.preimage_mono (le_top : U₀ ≤ ⊤)) : r_y ⁻¹ᵁ U₀ ⟶ r_y ⁻¹ᵁ ⊤).op ≫
          (homOfLE htop_le : ⊤ ⟶ r_y ⁻¹ᵁ U₀).op = 𝟙 (Opposite.op (⊤ : (Spec K).Opens)) := by
        apply Quiver.Hom.unop_inj
        exact Subsingleton.elim _ _
      rw [heq]
      exact congrArg (fun f => f z) (O1_y.presheaf.map_id (Opposite.op (⊤ : (Spec K).Opens)))
    let sec (ψ' : Vdual) : Γ(O1_y, ⊤) := η.app ⊤ (sO1 ψ')
    let secU (ψ' : Vdual) : Γ(O1_y, r_y ⁻¹ᵁ U₀) :=
      η.app U₀ (O1.presheaf.map (homOfLE (le_top : U₀ ≤ ⊤)).op (sO1 ψ'))
    let rat : Γ(PV.left, U₀) :=
      (Proj.awayToSection 𝒜 (SymmetricAlgebra.ι ℂ Vdual ψ₀)).hom
        (HomogeneousLocalization.Away.mk 𝒜 (memS1 ψ₀) 1
          (SymmetricAlgebra.ι ℂ Vdual ψ) (memS1 ψ))
    have hsmulU : secU ψ = r_y.app U₀ rat • secU ψ₀ := by
      change η.app U₀ (O1.presheaf.map (homOfLE (le_top : U₀ ≤ ⊤)).op (sO1 ψ)) = _
      rw [hloc]
      exact Scheme.Modules.Hom.app_smul η rat (O1.presheaf.map (homOfLE (le_top : U₀ ≤ ⊤)).op (sO1 ψ₀))
    have hpull : sec ψ = r_y.appLE U₀ ⊤ htop_le rat • sec ψ₀ := by
      calc sec ψ
          = O1_y.presheaf.map (homOfLE htop_le : ⊤ ⟶ r_y ⁻¹ᵁ U₀).op
              (O1_y.presheaf.map (homOfLE (Set.preimage_mono (le_top : U₀ ≤ ⊤)) : r_y ⁻¹ᵁ U₀ ⟶ r_y ⁻¹ᵁ ⊤).op
                (sec ψ)) := (hres_id (sec ψ)).symm
        _ = O1_y.presheaf.map (homOfLE htop_le : ⊤ ⟶ r_y ⁻¹ᵁ U₀).op (secU ψ) := by
            rw [hnat (sO1 ψ)]
        _ = O1_y.presheaf.map (homOfLE htop_le : ⊤ ⟶ r_y ⁻¹ᵁ U₀).op (r_y.app U₀ rat • secU ψ₀) := by
            rw [hsmulU]
        _ = r_y.appLE U₀ ⊤ htop_le rat •
              O1_y.presheaf.map (homOfLE htop_le : ⊤ ⟶ r_y ⁻¹ᵁ U₀).op (secU ψ₀) := by
            exact Scheme.Modules.map_smul O1_y (homOfLE htop_le : ⊤ ⟶ r_y ⁻¹ᵁ U₀) (r_y.app U₀ rat) (secU ψ₀)
        _ = r_y.appLE U₀ ⊤ htop_le rat • sec ψ₀ := by
            dsimp only [secU]
            rw [← hnat (sO1 ψ₀), hres_id (sec ψ₀)]
    rw [Scheme.fromSpecResidueField_appLE y hy₀ htop_le] at hpull
    exact hpull
  -- Step 3: e.dualBasis () does not vanish on sy ψ₀ by residueCubicFiberSpan.
  let g₀ : Module.Dual K ((moduleSpecΓFunctor (R := K)).obj O1_y) := e.dualBasis ()
  have hμ₀ : g₀ (sy ψ₀) ≠ 0 := by
    intro hz
    have hvan : ∀ d : E,
        g₀ (sy ((MvPolynomial.lcoeff ℂ d.1).comp (Submodule.subtype _))) = 0 := by
      intro d
      rw [hsy_ratio, map_smul, hz, smul_zero]
    have hg0 : g₀ = 0 := residueCubicFiberSpan y g₀ hvan
    have h10 : (1 : K) = 0 := by
      have h := congrArg (fun f : Module.Dual K _ => f (e ())) hg0
      have hself : g₀ (e ()) = 1 := by
        change (e.dualBasis ()) (e ()) = 1
        rw [e.dualBasis_apply_self () ()]
        simp
      exact hself.symm.trans h
    exact one_ne_zero h10
  -- Step 4: canonical K-linear isomorphism ε : (extendScalars a).obj ℂ ⟶ K.
  let aLin : ModuleCat.of ℂ ℂ ⟶ (ModuleCat.restrictScalars a).obj (ModuleCat.of K K) :=
    ModuleCat.ofHom
      { toFun := a
        map_add' := map_add a
        map_smul' := fun r x => by
          change a (r * x) = a r * a x
          exact map_mul a r x }
  let ε : (ModuleCat.extendScalars a).obj (ModuleCat.of ℂ ℂ) ⟶ ModuleCat.of K K :=
    ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars a aLin
  have hε_tmul : ∀ (k : K) (z : ℂ), ε (k ⊗ₜ[ℂ, a] z) = k * a z := fun k z => by
    erw [ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply,
      TensorProduct.lift.tmul, ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.evalAt_apply]
    rfl
  -- Step 5: monomial basis expansion for any w in (extendScalars a).obj V.
  have hF_expand : ∀ (w : ↥((ModuleCat.extendScalars a).obj (ModuleCat.of ℂ V))),
      w = ∑ d : E,
        ε (((ModuleCat.extendScalars a).map
          (ModuleCat.ofHom ((MvPolynomial.lcoeff ℂ d.1).comp (Submodule.subtype _)))) w) ⊗ₜ[ℂ, a]
          (⟨MvPolynomial.monomial d.1 1, MvPolynomial.isHomogeneous_monomial 1 d.2⟩ : V) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul k x =>
      let k' : K := k
      have hx : x = ∑ d : E,
          ((MvPolynomial.lcoeff ℂ d.1) x.1) •
            (⟨MvPolynomial.monomial d.1 1, MvPolynomial.isHomogeneous_monomial 1 d.2⟩ : V) := by
        apply Subtype.ext
        let D := Finset.univ.map (Function.Embedding.subtype (fun d : Fin 6 →₀ ℕ => d.degree = 3))
        have hD (d : Fin 6 →₀ ℕ) : d ∈ D ↔ d.degree = 3 := by simp [D]
        calc x.1
            = ∑ d ∈ x.1.support, MvPolynomial.monomial d (x.1.coeff d) := x.1.as_sum
          _ = ∑ d ∈ D, MvPolynomial.monomial d (x.1.coeff d) := by
              refine Finset.sum_subset (fun d hd => (hD d).2 ?_) (fun d _ hd => ?_)
              · simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using
                  x.2 (MvPolynomial.mem_support_iff.mp hd)
              · have hz : x.1.coeff d = 0 := by
                  simpa only [MvPolynomial.mem_support_iff, not_not] using hd
                simp [hz]
          _ = ∑ d : E, MvPolynomial.monomial d.1 (x.1.coeff d.1) := Finset.sum_subtype D hD _
          _ = _ := by
              rw [Submodule.coe_sum]
              refine Finset.sum_congr rfl fun d _ => ?_
              simp [MvPolynomial.lcoeff_apply, MvPolynomial.smul_monomial]
      conv_lhs => rw [hx]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [ModuleCat.ExtendScalars.map_tmul]
      change (k' ⊗ₜ[ℂ, a] (((MvPolynomial.lcoeff ℂ d.1) x.1) •
        (⟨MvPolynomial.monomial d.1 1, MvPolynomial.isHomogeneous_monomial 1 d.2⟩ : V))) =
        (ε (k' ⊗ₜ[ℂ, a] ((MvPolynomial.lcoeff ℂ d.1) x.1))) ⊗ₜ[ℂ, a] _
      rw [hε_tmul, ← TensorProduct.smul_tmul]
      change (a ((MvPolynomial.lcoeff ℂ d.1) x.1) * k') ⊗ₜ[ℂ, a] _ =
        (k' * a ((MvPolynomial.lcoeff ℂ d.1) x.1)) ⊗ₜ[ℂ, a] _
      rw [mul_comm]
    | add w₁ w₂ ih₁ ih₂ =>
      conv_lhs => rw [ih₁, ih₂]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_add, map_add, TensorProduct.add_tmul]
  -- Step 6: combine hF_expand, hratio, and hsy_ratio.
  let c₀ : K := ε (eval_form ψ₀) * (g₀ (sy ψ₀))⁻¹
  refine ⟨c₀, ?_⟩
  rw [Finset.smul_sum]
  conv_lhs => rw [hF_expand F_y]
  refine Finset.sum_congr rfl fun d _ => ?_
  change ε (eval_form ((MvPolynomial.lcoeff ℂ d.1).comp (Submodule.subtype _))) ⊗ₜ[ℂ, a] _ =
    (c₀ * g₀ (sy ((MvPolynomial.lcoeff ℂ d.1).comp (Submodule.subtype _)))) ⊗ₜ[ℂ, a] _
  congr 1
  let ψd : Vdual := (MvPolynomial.lcoeff ℂ d.1).comp (Submodule.subtype _)
  have h1 : eval_form ψd = q ψd • eval_form ψ₀ := hratio ψd ψ₀ hy₀
  have h2 : ε (eval_form ψd) = q ψd * ε (eval_form ψ₀) := by
    rw [h1, map_smul, smul_eq_mul]
  have h3 : g₀ (sy ψd) = q ψd * g₀ (sy ψ₀) := by
    rw [hsy_ratio ψd, map_smul, smul_eq_mul]
  rw [h2, h3]
  dsimp only [c₀]
  field_simp [hμ₀]

end HodgeAtoms
