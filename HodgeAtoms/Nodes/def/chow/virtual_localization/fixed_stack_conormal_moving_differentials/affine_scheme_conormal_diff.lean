module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_conormal_bridge
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_conormal_bridge.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_conormal_differential
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Conormal
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

section AffineSchemeConormalDiff

variable {R : Type u} [CommRing R] {U P : Scheme.{u}}
  [IsAffine P] [P.Over (Spec (CommRingCat.of R))]
  (i : U ⟶ P) [IsClosedImmersion i]

/-- On an affine closed immersion `i : U ⟶ P` over `Spec R`, the ordinary conormal differential
`d := (existsOrdinaryConormalDifferential (R := R) i).exists.choose` sends the image of a global
section `s ∈ Γ(i.ker.sheaf, ⊤)` to `i.pullbackSections Ω_P ⊤ (d (sheafι s))`. -/
theorem ordinaryConormalDifferential_app_top_pullbackSections
    (s : Γ(i.ker.sheaf, ⊤)) :
    let d := (HodgeAtoms.Stack.existsOrdinaryConormalDifferential (R := R) i).exists.choose
    let Ω := P.relativeDifferentials R
    Scheme.Modules.Hom.app (i.conormalObjIsoPullbackKer.inv ≫ d) ⊤ (i.pullbackSections i.ker.sheaf ⊤ s) =
      i.pullbackSections Ω ⊤ ((P.universalDerivation R).d (X := op ⊤) (Scheme.Modules.Hom.app i.ker.sheafι ⊤ s)) := by
  intro d Ω
  have hspec := (HodgeAtoms.Stack.existsOrdinaryConormalDifferential (R := R) i).exists.choose_spec ⊤ s
  have h1 : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
      (i.conormalObjIsoPullbackKer.inv ≫ d)) ⊤ s =
      Scheme.Modules.Hom.app (i.conormalObjIsoPullbackKer.inv ≫ d) ⊤ (i.pullbackSections i.ker.sheaf ⊤ s) := by
    rw [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.pushforward_map_app, Scheme.Hom.pullbackSections_apply]
    rfl
  rw [← h1, hspec]
  exact (Scheme.Hom.pullbackSections_apply i Ω ⊤ _).symm

/-- Surjectivity of `i.app ⊤ : Γ(P, ⊤) ⟶ Γ(U, ⊤)` for a closed immersion into an affine scheme. -/
theorem closedImmersion_app_top_surjective :
    Function.Surjective (i.app ⊤).hom := by
  haveI : IsAffine U := isAffine_of_isAffineHom i
  exact (AlgebraicGeometry.isClosedImmersion_iff_isAffineHom.mp (inferInstance : IsClosedImmersion i)).2 ⊤ (isAffineOpen_top P)

/-- The kernel of `(i.app ⊤).hom` is `i.ker.ideal ⊤`. -/
theorem closedImmersion_ker_app_top :
    RingHom.ker (i.app ⊤).hom = i.ker.ideal ⟨⊤, isAffineOpen_top P⟩ := by
  ext x
  simp [RingHom.mem_ker, Scheme.Hom.ker_apply]

/-- For an affine closed immersion `i : U ⟶ P` over `Spec R`, if `Γ(P, ⊤) ⧸ (i.ker.ideal ⊤) ^ 2`
carries a `ComoduleAlgebra` structure for a split torus whose fixed-point ideal equals
`firstOrderIdeal (i.ker.ideal ⊤)`, then:
(1) `Scheme.Modules.Hom.app d ⊤ : Γ(i.conormal.obj, ⊤) → Γ((pullback i).obj Ω_{P/R}, ⊤)` is injective, and
(2) for every `b, b₀ ∈ Γ(P, ⊤)` with `mk (I²) b₀ = weightProj 1 (mk (I²) b)`, the difference
`i.pullbackSections Ω_{P/R} ⊤ (d b - d b₀)` lies in the range of `Scheme.Modules.Hom.app d ⊤`. -/
theorem ordinaryConormalDifferential_app_top_of_comodule
    {Λ : Type u} [AddCommGroup Λ] [DecidableEq Λ]
    (hAlg : Algebra R Γ(P, ⊤))
    (hAlg_eq : ∀ r : R, algebraMap R Γ(P, ⊤) r =
      ((P ↘ Spec (CommRingCat.of R)).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)))
    [TauCeti.ComoduleAlgebra R (MonoidAlgebra R (Multiplicative Λ))
      (Γ(P, ⊤) ⧸ (i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2)]
    (hI : TauCeti.Comodule.fixedPointIdeal R (Multiplicative Λ)
      (Γ(P, ⊤) ⧸ (i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) = firstOrderIdeal (i.ker.ideal ⟨⊤, isAffineOpen_top P⟩)) :
    let d := (HodgeAtoms.Stack.existsOrdinaryConormalDifferential (R := R) i).exists.choose
    let Ω := P.relativeDifferentials R
    Function.Injective (Scheme.Modules.Hom.app d ⊤) ∧
      ∀ (b b₀ : Γ(P, ⊤)),
        Ideal.Quotient.mk ((i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) b₀ =
          TauCeti.Comodule.weightProj R (Multiplicative Λ)
            (Γ(P, ⊤) ⧸ (i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) 1
            (Ideal.Quotient.mk ((i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) b) →
        ∃ x : Γ(i.conormal.obj, ⊤),
          Scheme.Modules.Hom.app d ⊤ x = i.pullbackSections Ω ⊤
            ((P.universalDerivation R).d (X := op ⊤) b -
              (P.universalDerivation R).d (X := op ⊤) b₀) := by
  intro d Ω
  obtain rfl : hAlg = ((P.baseRingToStructurePresheaf R).app (op (⊤ : P.Opens))).hom.toAlgebra := by
    apply Algebra.algebra_ext
    intro r
    rw [RingHom.algebraMap_toAlgebra, hAlg_eq r,
      AlgebraicGeometry.Scheme.baseRingToStructurePresheaf_app_top]
    exact (AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_apply R P r).symm
  letI : IsAffine U := isAffine_of_isAffineHom i
  let B := Γ(P, ⊤)
  let A := Γ(U, ⊤)
  let I : Ideal B := i.ker.ideal ⟨⊤, isAffineOpen_top P⟩
  letI : Algebra R B := ((P.baseRingToStructurePresheaf R).app (op (⊤ : P.Opens))).hom.toAlgebra
  letI : Algebra B A := (i.appLE (⊤ : P.Opens) (⊤ : U.Opens) le_rfl).hom.toAlgebra
  have hsurj : Function.Surjective (algebraMap B A) := by
    have halg : (algebraMap B A : B →+* A) = (i.app ⊤).hom := by
      rw [RingHom.algebraMap_toAlgebra]
      simpa [Scheme.Hom.preimage_top] using
        congrArg CommRingCat.Hom.hom
          (Scheme.Hom.appLE_eq_app (f := i) (U := (⊤ : P.Opens)))
    rw [halg]
    exact closedImmersion_app_top_surjective i
  have hker : RingHom.ker (algebraMap B A) = I := by
    have halg : (algebraMap B A : B →+* A) = (i.app ⊤).hom := by
      rw [RingHom.algebraMap_toAlgebra]
      simpa [Scheme.Hom.preimage_top] using
        congrArg CommRingCat.Hom.hom
          (Scheme.Hom.appLE_eq_app (f := i) (U := (⊤ : P.Opens)))
    rw [halg]
    exact closedImmersion_ker_app_top i
  let eBA : (B ⧸ I) ≃ₐ[B] A :=
    (Ideal.quotientEquivAlgOfEq B hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId B A) hsurj)
  -- Identify `Γ((pullback i).obj i.ker.sheaf, ⊤)` with `I.Cotangent` via base change.
  letI : Module B Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, ⊤) :=
    Module.compHom _ (algebraMap B A)
  haveI : IsScalarTower B A Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, ⊤) :=
    IsScalarTower.of_compHom _ _ _
  letI : Module B Γ(i.conormal.obj, ⊤) :=
    Module.compHom _ (algebraMap B A)
  haveI : IsScalarTower B A Γ(i.conormal.obj, ⊤) :=
    IsScalarTower.of_compHom _ _ _
  let pbIdeal : Γ(i.ker.sheaf, ⊤) →ₗ[B] Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, ⊤) :=
    { toFun := i.pullbackSectionsLE i.ker.sheaf ⊤ ⊤ le_rfl
      map_add' := map_add _
      map_smul' := fun r s => by
        change i.pullbackSectionsLE i.ker.sheaf ⊤ ⊤ le_rfl (r • s) =
          algebraMap B A r • i.pullbackSectionsLE i.ker.sheaf ⊤ ⊤ le_rfl s
        rw [map_smulₛₗ, RingHom.algebraMap_toAlgebra] }
  have hBC : IsBaseChange A pbIdeal :=
    i.isBaseChange_pullbackSectionsLE i.ker.sheaf (isAffineOpen_top P) (isAffineOpen_top U)
      (by rw [Scheme.Hom.preimage_top])
      (fun _ => rfl)
      pbIdeal (fun _ => rfl)
  let eI : Γ(i.ker.sheaf, ⊤) ≃ₗ[B] I :=
    (i.ker.sheafSectionsEquiv ⊤).trans
      (LinearEquiv.ofEq _ _ (Scheme.IdealSheafData.sections_eq_ideal i.ker ⟨⊤, isAffineOpen_top P⟩))
  have hpullKer : ∀ y : Γ(i.ker.sheaf, ⊤),
      i.pullbackSectionsLE i.ker.sheaf ⊤ ⊤ le_rfl y =
        i.pullbackSections i.ker.sheaf ⊤ y := by
    intro y
    simpa using (Scheme.Hom.pullbackSectionsLE_self (g := i) (M := i.ker.sheaf)
      (U := (⊤ : P.Opens)) y)
  have hpullΩ : ∀ y : Γ(Ω, ⊤),
      i.pullbackSectionsLE Ω ⊤ ⊤ le_rfl y = i.pullbackSections Ω ⊤ y := by
    intro y
    simpa using (Scheme.Hom.pullbackSectionsLE_self (g := i) (M := Ω)
      (U := (⊤ : P.Opens)) y)
  let eConv : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, ⊤) ≃ₗ[A] Γ(i.conormal.obj, ⊤) :=
    LinearEquiv.ofLinear
      (Scheme.Modules.Hom.appₗ i.conormalObjIsoPullbackKer.inv ⊤)
      (Scheme.Modules.Hom.appₗ i.conormalObjIsoPullbackKer.hom ⊤)
      (by
        rw [← Scheme.Modules.Hom.appₗ_comp, Iso.hom_inv_id, Scheme.Modules.Hom.appₗ_id])
      (by
        rw [← Scheme.Modules.Hom.appₗ_comp, Iso.inv_hom_id, Scheme.Modules.Hom.appₗ_id])
  let eCot : I.Cotangent ≃ₗ[B] Γ(i.conormal.obj, ⊤) :=
    (TensorProduct.quotTensorEquivQuotSMul I I).symm.trans
      ((TensorProduct.congr eBA.toLinearEquiv eI.symm).trans
        ((hBC.equiv.restrictScalars B).trans
          (eConv.restrictScalars B)))
  -- Identify `Γ((pullback i).obj Ω, ⊤)` with `(B ⧸ I) ⊗[B] Ω[B⁄R]`.
  let Utop : P.affineOpens := ⟨⊤, isAffineOpen_top P⟩
  let Vtop : U.affineOpens := ⟨⊤, isAffineOpen_top U⟩
  letI : Module B Γ((Scheme.Modules.pullback i).obj Ω, ⊤) :=
    Module.compHom _ (algebraMap B A)
  haveI : IsScalarTower B A (A ⊗[B] Ω[B⁄R]) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower B A Γ((Scheme.Modules.pullback i).obj Ω, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let eΩ_A : A ⊗[B] Ω[B⁄R] ≃ₗ[A] Γ((Scheme.Modules.pullback i).obj Ω, ⊤) :=
    pullbackRelativeDifferentialsSectionsEquiv R i Utop Vtop le_rfl
  let eΩ : (B ⧸ I) ⊗[B] Ω[B⁄R] ≃ₗ[B] Γ((Scheme.Modules.pullback i).obj Ω, ⊤) :=
    (TensorProduct.congr eBA.toLinearEquiv (LinearEquiv.refl B Ω[B⁄R])).trans
      (eΩ_A.restrictScalars B)
  -- Commutativity of `Scheme.Modules.Hom.app d ⊤` with `eCot` and `eΩ` on generators `I.toCotangent y`.
  have hcomm : ∀ y : I,
      Scheme.Modules.Hom.app d ⊤ (eCot (I.toCotangent y)) =
        eΩ ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D R B y.1) := by
    intro y
    obtain ⟨s, hs⟩ := eI.surjective y
    subst hs
    have hCot : eCot (I.toCotangent (eI s)) =
        Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤ (i.pullbackSections i.ker.sheaf ⊤ s) := by
      have h1 : (TensorProduct.quotTensorEquivQuotSMul (M := I) I).symm (I.toCotangent (eI s)) =
          (1 : B ⧸ I) ⊗ₜ[B] (eI s) := by
        rw [Ideal.toCotangent_apply]
        exact TensorProduct.quotTensorEquivQuotSMul_symm_mk (M := I) I (eI s)
      have h2 : TensorProduct.congr eBA.toLinearEquiv eI.symm
          ((1 : B ⧸ I) ⊗ₜ[B] (eI s)) = (1 : A) ⊗ₜ[B] s := by
        rw [TensorProduct.congr_tmul]
        simp [AlgEquiv.coe_toLinearEquiv]
      have h3 : hBC.equiv ((1 : A) ⊗ₜ[B] s) =
          i.pullbackSections i.ker.sheaf ⊤ s := by
        rw [IsBaseChange.equiv_tmul]
        simp [pbIdeal, Scheme.Hom.pullbackSectionsLE_self]
      calc eCot (I.toCotangent (eI s))
          = eConv (hBC.equiv (TensorProduct.congr eBA.toLinearEquiv eI.symm
              ((TensorProduct.quotTensorEquivQuotSMul (M := I) I).symm
                (I.toCotangent (eI s))))) := by
              rfl
          _ = eConv (hBC.equiv ((1 : A) ⊗ₜ[B] s)) := by rw [h1, h2]
          _ = eConv (i.pullbackSections i.ker.sheaf ⊤ s) := by rw [h3]
          _ = Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
                (i.pullbackSections i.ker.sheaf ⊤ s) := by
              simp [eConv, Scheme.Modules.Hom.appₗ_apply]
    have h1 := ordinaryConormalDifferential_app_top_pullbackSections (R := R) i s
    rw [hCot]
    change Scheme.Modules.Hom.app (i.conormalObjIsoPullbackKer.inv ≫ d) ⊤ (i.pullbackSections i.ker.sheaf ⊤ s) = _
    rw [h1]
    simp only [B, A, I, eΩ, eΩ_A, eI, LinearEquiv.trans_apply,
      LinearEquiv.restrictScalars_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, AlgEquiv.coe_toLinearEquiv, map_one,
      Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply,
      LinearEquiv.coe_ofEq_apply]
    rw [pullbackRelativeDifferentialsSectionsEquiv_tmul_D R i Utop Vtop le_rfl
      (1 : A) (Scheme.Modules.Hom.app i.ker.sheafι ⊤ s)]
    rw [one_smul, hpullΩ]
  constructor
  · -- Injectivity of `Scheme.Modules.Hom.app d ⊤` from `firstOrder_conormalDiff_injective_of_comodule`.
    have hinj := firstOrder_conormalDiff_injective_of_comodule (k := R) (B := B) (I := I) (Λ := Λ) hI
    intro x₁ x₂ hx
    obtain ⟨c₁, rfl⟩ := eCot.surjective x₁
    obtain ⟨c₂, rfl⟩ := eCot.surjective x₂
    obtain ⟨y₁, rfl⟩ := Ideal.toCotangent_surjective I c₁
    obtain ⟨y₂, rfl⟩ := Ideal.toCotangent_surjective I c₂
    have hImg : (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D R B y₁.1 =
        (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D R B y₂.1 := by
      apply eΩ.injective
      rw [hcomm y₁, hcomm y₂] at hx
      exact hx
    have hcot : I.toCotangent y₁ = I.toCotangent y₂ := by
      apply hinj
      change firstOrderConormalDiffLinear (k := R) I (I.toCotangent y₁) =
        firstOrderConormalDiffLinear (k := R) I (I.toCotangent y₂)
      rw [firstOrderConormalDiffLinear_toCotangent, firstOrderConormalDiffLinear_toCotangent]
      exact hImg
    rw [hcot]
  · -- Range membership from `firstOrder_tmul_D_sub_weightProj_one_mem_range_of_comodule`.
    intro b b₀ hb₀
    obtain ⟨y, hy⟩ := firstOrder_tmul_D_sub_weightProj_one_mem_range_of_comodule
      (k := R) (B := B) (I := I) (Λ := Λ) hI b b₀ hb₀
    refine ⟨eCot (I.toCotangent y), ?_⟩
    rw [hcomm y, hy]
    simp only [B, A, Ω, I, eΩ, eΩ_A, LinearEquiv.trans_apply,
      LinearEquiv.restrictScalars_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, AlgEquiv.coe_toLinearEquiv, map_one,
      TensorProduct.tmul_sub, map_sub]
    rw [pullbackRelativeDifferentialsSectionsEquiv_tmul_D R i Utop Vtop le_rfl
          (1 : A) b,
        pullbackRelativeDifferentialsSectionsEquiv_tmul_D R i Utop Vtop le_rfl
          (1 : A) b₀,
        one_smul, one_smul, hpullΩ, hpullΩ]


/-- Complete chart-level exactness on an affine closed immersion `i : U ⟶ P` over `Spec R`:
if `Γ(P, ⊤) ⧸ (i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2` carries a `ComoduleAlgebra` structure for a split torus whose
fixed-point ideal equals `firstOrderIdeal (i.ker.ideal ⟨⊤, isAffineOpen_top P⟩)`, and `P_C`, `P_M` are `Γ(U, ⊤)`-linear
endomorphisms of `Γ(i.conormal.obj, ⊤)` and `Γ((pullback i).obj Ω_{P/R}, ⊤)` compatible with
`weightProj 1`, then:
(1) `P_C = 0`,
(2) `Scheme.Modules.Hom.app d ⊤` is injective, and
(3) every `u` with `P_M u = 0` lies in the range of `Scheme.Modules.Hom.app d ⊤`. -/
theorem ordinaryConormalDifferential_app_top_exact_of_comodule
    {Λ : Type u} [AddCommGroup Λ] [DecidableEq Λ]
    (hAlg : Algebra R Γ(P, ⊤))
    (hAlg_eq : ∀ r : R, algebraMap R Γ(P, ⊤) r =
      ((P ↘ Spec (CommRingCat.of R)).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)))
    [TauCeti.ComoduleAlgebra R (MonoidAlgebra R (Multiplicative Λ))
      (Γ(P, ⊤) ⧸ (i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2)]
    (hI : TauCeti.Comodule.fixedPointIdeal R (Multiplicative Λ)
      (Γ(P, ⊤) ⧸ (i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) = firstOrderIdeal (i.ker.ideal ⟨⊤, isAffineOpen_top P⟩))
    (P_C : Γ(i.conormal.obj, ⊤) →ₗ[Γ(U, ⊤)] Γ(i.conormal.obj, ⊤))
    (hPC : ∀ (s : Γ(i.ker.sheaf, ⊤)) (s₀ : Γ(i.ker.sheaf, ⊤)),
      Ideal.Quotient.mk ((i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) (i.ker.sheafSectionsEquiv ⊤ s₀ : Γ(P, ⊤)) =
        TauCeti.Comodule.weightProj R (Multiplicative Λ)
          (Γ(P, ⊤) ⧸ (i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) 1
          (Ideal.Quotient.mk ((i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) (i.ker.sheafSectionsEquiv ⊤ s : Γ(P, ⊤))) →
      P_C (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤ (i.pullbackSections i.ker.sheaf ⊤ s)) =
        Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤ (i.pullbackSections i.ker.sheaf ⊤ s₀))
    (P_M : Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤) →ₗ[Γ(U, ⊤)]
      Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤))
    (hPM : ∀ (b b₀ : Γ(P, ⊤)),
      Ideal.Quotient.mk ((i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) b₀ =
        TauCeti.Comodule.weightProj R (Multiplicative Λ)
          (Γ(P, ⊤) ⧸ (i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) 1
          (Ideal.Quotient.mk ((i.ker.ideal ⟨⊤, isAffineOpen_top P⟩) ^ 2) b) →
      P_M (i.pullbackSections (P.relativeDifferentials R) ⊤
          ((P.universalDerivation R).d (X := op ⊤) b)) =
        i.pullbackSections (P.relativeDifferentials R) ⊤
          ((P.universalDerivation R).d (X := op ⊤) b₀)) :
    let d := (HodgeAtoms.Stack.existsOrdinaryConormalDifferential (R := R) i).exists.choose
    P_C = 0 ∧
      Function.Injective (Scheme.Modules.Hom.app d ⊤) ∧
      ∀ u : Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤),
        P_M u = 0 → ∃ x : Γ(i.conormal.obj, ⊤), Scheme.Modules.Hom.app d ⊤ x = u := by
  intro d
  obtain rfl : hAlg = ((P.baseRingToStructurePresheaf R).app (op (⊤ : P.Opens))).hom.toAlgebra := by
    apply Algebra.algebra_ext
    intro r
    rw [RingHom.algebraMap_toAlgebra, hAlg_eq r,
      AlgebraicGeometry.Scheme.baseRingToStructurePresheaf_app_top]
    exact (AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_apply R P r).symm
  have hBasic := ordinaryConormalDifferential_app_top_of_comodule (R := R) i
    (((P.baseRingToStructurePresheaf R).app (op (⊤ : P.Opens))).hom.toAlgebra) hAlg_eq hI
  refine ⟨?_, hBasic.1, ?_⟩
  · -- Vanishing of `P_C` from `firstOrder_weightZero_eq_zero_of_comodule`.
    letI : IsAffine U := isAffine_of_isAffineHom i
    let B := Γ(P, ⊤)
    let A := Γ(U, ⊤)
    let I : Ideal B := i.ker.ideal ⟨⊤, isAffineOpen_top P⟩
    letI : Algebra R B := ((P.baseRingToStructurePresheaf R).app (op (⊤ : P.Opens))).hom.toAlgebra
    letI : Algebra B A := (i.appLE (⊤ : P.Opens) (⊤ : U.Opens) le_rfl).hom.toAlgebra
    letI : Module B Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, ⊤) :=
      Module.compHom _ (algebraMap B A)
    haveI : IsScalarTower B A Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, ⊤) :=
      IsScalarTower.of_compHom _ _ _
    let pbIdeal : Γ(i.ker.sheaf, ⊤) →ₗ[B] Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, ⊤) :=
      { toFun := i.pullbackSectionsLE i.ker.sheaf ⊤ ⊤ le_rfl
        map_add' := map_add _
        map_smul' := fun r s => by
          change i.pullbackSectionsLE i.ker.sheaf ⊤ ⊤ le_rfl (r • s) =
            algebraMap B A r • i.pullbackSectionsLE i.ker.sheaf ⊤ ⊤ le_rfl s
          rw [map_smulₛₗ, RingHom.algebraMap_toAlgebra] }
    have hBC : IsBaseChange A pbIdeal :=
      i.isBaseChange_pullbackSectionsLE i.ker.sheaf (isAffineOpen_top P) (isAffineOpen_top U)
        (by rw [Scheme.Hom.preimage_top])
        (fun _ => rfl)
        pbIdeal (fun _ => rfl)
    let eConv : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, ⊤) ≃ₗ[A] Γ(i.conormal.obj, ⊤) :=
      LinearEquiv.ofLinear
        (Scheme.Modules.Hom.appₗ i.conormalObjIsoPullbackKer.inv ⊤)
        (Scheme.Modules.Hom.appₗ i.conormalObjIsoPullbackKer.hom ⊤)
        (by
          rw [← Scheme.Modules.Hom.appₗ_comp, Iso.hom_inv_id, Scheme.Modules.Hom.appₗ_id])
        (by
          rw [← Scheme.Modules.Hom.appₗ_comp, Iso.inv_hom_id, Scheme.Modules.Hom.appₗ_id])
    have hpullKer : ∀ y : Γ(i.ker.sheaf, ⊤),
        i.pullbackSectionsLE i.ker.sheaf ⊤ ⊤ le_rfl y =
          i.pullbackSections i.ker.sheaf ⊤ y := by
      intro y
      simpa using (Scheme.Hom.pullbackSectionsLE_self (g := i) (M := i.ker.sheaf)
        (U := (⊤ : P.Opens)) y)
    apply LinearMap.ext
    intro x
    change P_C x = 0
    obtain ⟨y, rfl⟩ := eConv.surjective x
    obtain ⟨t, rfl⟩ := hBC.equiv.surjective y
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
    | tmul a s =>
      let v : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, ⊤) :=
        i.pullbackSectionsLE i.ker.sheaf ⊤ ⊤ le_rfl s
      have htmul : hBC.equiv (a ⊗ₜ[B] s) = a • v := by
        have h := IsBaseChange.equiv_tmul hBC a s
        simpa [pbIdeal, v] using h
      rw [htmul, map_smul, map_smul]
      have hxI : (i.ker.sheafSectionsEquiv ⊤ s : Γ(P, ⊤)) ∈ I := by
        have hs := i.ker.sheafι_app_mem ⊤ s
        rw [Scheme.IdealSheafData.sections_eq_ideal i.ker ⟨⊤, isAffineOpen_top P⟩] at hs
        simpa only [Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply] using hs
      have hw0 := firstOrder_weightZero_eq_zero_of_comodule (k := R) (B := B) (I := I) (Λ := Λ) hI hxI
      have hcond := hPC s 0 (by simpa using hw0.symm)
      have hzeroApp : Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
          (i.pullbackSections i.ker.sheaf ⊤ (0 : Γ(i.ker.sheaf, ⊤))) = 0 := by
        rw [map_zero]
        exact map_zero _
      have hcond0 : P_C (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
          (i.pullbackSections i.ker.sheaf ⊤ s)) = 0 := by
        simpa only [hzeroApp] using hcond
      have heConv_apply : ∀ y : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, ⊤),
          eConv y = Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤ y := by
        intro y
        simp [eConv]
      have h0 : P_C (eConv v) = 0 := by
        rw [heConv_apply v]
        dsimp only [v]
        rw [hpullKer]
        exact hcond0
      rw [h0, smul_zero]
  · -- Surjectivity onto `ker P_M` from `firstOrder_ker_weightProj_one_le_range_of_comodule`.
    letI : IsAffine U := isAffine_of_isAffineHom i
    let B := Γ(P, ⊤)
    let A := Γ(U, ⊤)
    let I : Ideal B := i.ker.ideal ⟨⊤, isAffineOpen_top P⟩
    letI : Algebra R B := ((P.baseRingToStructurePresheaf R).app (op (⊤ : P.Opens))).hom.toAlgebra
    letI : Algebra B A := (i.appLE (⊤ : P.Opens) (⊤ : U.Opens) le_rfl).hom.toAlgebra
    have hsurj : Function.Surjective (algebraMap B A) := by
      have halg : (algebraMap B A : B →+* A) = (i.app ⊤).hom := by
        rw [RingHom.algebraMap_toAlgebra]
        simpa [Scheme.Hom.preimage_top] using
          congrArg CommRingCat.Hom.hom
            (Scheme.Hom.appLE_eq_app (f := i) (U := (⊤ : P.Opens)))
      rw [halg]
      exact closedImmersion_app_top_surjective i
    have hker : RingHom.ker (algebraMap B A) = I := by
      have halg : (algebraMap B A : B →+* A) = (i.app ⊤).hom := by
        rw [RingHom.algebraMap_toAlgebra]
        simpa [Scheme.Hom.preimage_top] using
          congrArg CommRingCat.Hom.hom
            (Scheme.Hom.appLE_eq_app (f := i) (U := (⊤ : P.Opens)))
      rw [halg]
      exact closedImmersion_ker_app_top i
    let eBA : (B ⧸ I) ≃ₐ[B] A :=
      (Ideal.quotientEquivAlgOfEq B hker.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId B A) hsurj)
    let Utop : P.affineOpens := ⟨⊤, isAffineOpen_top P⟩
    let Vtop : U.affineOpens := ⟨⊤, isAffineOpen_top U⟩
    letI : Module B Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤) :=
      Module.compHom _ (algebraMap B A)
    letI : Module (B ⧸ I) Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤) :=
      Module.compHom _ eBA.toRingEquiv.toRingHom
    haveI : IsScalarTower B A (A ⊗[B] Ω[B⁄R]) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    haveI : IsScalarTower B A Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let eΩ_A : A ⊗[B] Ω[B⁄R] ≃ₗ[A] Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤) :=
      pullbackRelativeDifferentialsSectionsEquiv R i Utop Vtop le_rfl
    have h_eBA_mk : ∀ b : B, eBA (Ideal.Quotient.mk I b) = algebraMap B A b := by
      intro b
      have h := eBA.commutes b
      simpa only [Ideal.Quotient.algebraMap_eq] using h
    have hsrc : ∀ (b : B) (z : (B ⧸ I) ⊗[B] Ω[B⁄R]),
        (Ideal.Quotient.mk I b : B ⧸ I) • z = b • z := by
      intro b z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [smul_add, hx, hy]
      | tmul x ω =>
          calc (Ideal.Quotient.mk I b : B ⧸ I) • (x ⊗ₜ[B] ω)
              = ((Ideal.Quotient.mk I b : B ⧸ I) • x) ⊗ₜ[B] ω :=
                TensorProduct.smul_tmul' (Ideal.Quotient.mk I b) x ω
            _ = (b • x) ⊗ₜ[B] ω := rfl
            _ = x ⊗ₜ[B] (b • ω) := TensorProduct.smul_tmul b x ω
            _ = b • (x ⊗ₜ[B] ω) :=
                (TensorProduct.smul_tmul b x ω).symm.trans
                  (TensorProduct.smul_tmul' b x ω).symm
    let eΩ_B : (B ⧸ I) ⊗[B] Ω[B⁄R] ≃ₗ[B]
        Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤) :=
      (TensorProduct.congr eBA.toLinearEquiv (LinearEquiv.refl B Ω[B⁄R])).trans
        (eΩ_A.restrictScalars B)
    let eΩ_lin : (B ⧸ I) ⊗[B] Ω[B⁄R] →ₗ[B ⧸ I]
        Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤) :=
      { toFun := eΩ_B
        map_add' := eΩ_B.map_add
        map_smul' := fun a z => by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
          rw [hsrc b z, eΩ_B.map_smul b z]
          change algebraMap B A b • eΩ_B z =
            eBA (Ideal.Quotient.mk I b) • eΩ_B z
          rw [h_eBA_mk b] }
    let eΩ : (B ⧸ I) ⊗[B] Ω[B⁄R] ≃ₗ[B ⧸ I]
        Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤) :=
      LinearEquiv.ofBijective eΩ_lin eΩ_B.bijective
    let P' : (B ⧸ I) ⊗[B] Ω[B⁄R] →ₗ[B ⧸ I] (B ⧸ I) ⊗[B] Ω[B⁄R] :=
      { toFun := fun z => eΩ.symm (P_M (eΩ z))
        map_add' := fun z₁ z₂ => by simp
        map_smul' := fun a z => by
          apply eΩ.injective
          simp only [RingHom.id_apply]
          rw [map_smul eΩ a z, LinearEquiv.apply_symm_apply]
          rw [map_smul eΩ a (eΩ.symm (P_M (eΩ z))), LinearEquiv.apply_symm_apply]
          change P_M (eBA a • eΩ z) = eBA a • P_M (eΩ z)
          exact map_smul P_M (eBA a) (eΩ z) }
    have hΩ_apply : ∀ b : B,
        eΩ ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D R B b) =
          i.pullbackSections (P.relativeDifferentials R) ⊤
            ((P.universalDerivation R).d (X := op ⊤) b) := by
      intro b
      have hpullΩ : ∀ y : Γ(P.relativeDifferentials R, ⊤),
          i.pullbackSectionsLE (P.relativeDifferentials R) ⊤ ⊤ le_rfl y =
            i.pullbackSections (P.relativeDifferentials R) ⊤ y := by
        intro y
        simpa using (Scheme.Hom.pullbackSectionsLE_self (g := i)
          (M := P.relativeDifferentials R) (U := (⊤ : P.Opens)) y)
      simp only [B, A, I, eΩ, eΩ_lin, eΩ_B, eΩ_A,
        LinearEquiv.ofBijective_apply, LinearEquiv.trans_apply,
        LinearEquiv.restrictScalars_apply, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, AlgEquiv.coe_toLinearEquiv, map_one,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [pullbackRelativeDifferentialsSectionsEquiv_tmul_D R i Utop Vtop le_rfl
        (1 : A) b, one_smul, hpullΩ]
    have hP' : ∀ b b₀ : B,
        Ideal.Quotient.mk (I ^ 2) b₀ =
          TauCeti.Comodule.weightProj R (Multiplicative Λ) (B ⧸ I ^ 2) 1
            (Ideal.Quotient.mk (I ^ 2) b) →
        P' ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D R B b) =
          (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D R B b₀ := by
      intro b b₀ hb₀
      apply eΩ.injective
      simp only [P', LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
      rw [hΩ_apply b, hΩ_apply b₀]
      exact hPM b b₀ hb₀
    intro u hu
    have hmem := firstOrder_ker_weightProj_one_le_range_of_comodule
      (k := R) (B := B) (I := I) (Λ := Λ) hI P' hP' (u := eΩ.symm u) (by
        simp [P', hu, map_zero])
    obtain ⟨c, hc⟩ := hmem
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective I c
    let eI : Γ(i.ker.sheaf, ⊤) ≃ₗ[B] I :=
      (i.ker.sheafSectionsEquiv ⊤).trans
        (LinearEquiv.ofEq _ _ (Scheme.IdealSheafData.sections_eq_ideal i.ker ⟨⊤, isAffineOpen_top P⟩))
    obtain ⟨s, hs⟩ := eI.surjective y
    have hsI : ((eI s : Γ(P, ⊤))) = Scheme.Modules.Hom.app i.ker.sheafι ⊤ s := by
      have h1 : ((eI s : Γ(P, ⊤))) = ((i.ker.sheafSectionsEquiv ⊤ s : Γ(P, ⊤))) := by
        dsimp only [eI]
        simp only [LinearEquiv.trans_apply]
        exact LinearEquiv.coe_ofEq_apply (p := i.ker.sections ⊤) (q := I)
          (Scheme.IdealSheafData.sections_eq_ideal i.ker ⟨⊤, isAffineOpen_top P⟩)
          (i.ker.sheafSectionsEquiv ⊤ s)
      rw [h1]
      exact Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply i.ker ⊤ s
    refine ⟨Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤ (i.pullbackSections i.ker.sheaf ⊤ s), ?_⟩
    have h1 := ordinaryConormalDifferential_app_top_pullbackSections (R := R) i s
    have h2 : eΩ (firstOrderConormalDiffLinear (k := R) I (I.toCotangent y)) = u := by
      rw [hc, LinearEquiv.apply_symm_apply]
    rw [← h2, ← hs]
    change Scheme.Modules.Hom.app (i.conormalObjIsoPullbackKer.inv ≫ d) ⊤ (i.pullbackSections i.ker.sheaf ⊤ s) = _
    rw [h1]
    rw [firstOrderConormalDiffLinear_toCotangent, hΩ_apply]
    rw [hsI]

end AffineSchemeConormalDiff

end HodgeAtoms
