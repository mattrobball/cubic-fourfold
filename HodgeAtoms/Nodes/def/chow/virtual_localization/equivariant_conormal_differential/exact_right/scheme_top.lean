module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_conormal_differential
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_scheme_conormal_diff
import TauCeti.AlgebraicGeometry.Modules.Differentials.Conormal
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- On an affine closed immersion `i : U ⟶ P` over `Spec R`, the global sections of the
ordinary conormal sequence are exact and the cotangent map is surjective on global sections. -/
theorem ordinaryConormal_exact_app_top {R : Type u} [CommRing R]
    {U P : Scheme.{u}} [IsAffine P] [P.Over (Spec (CommRingCat.of R))]
    [U.Over (Spec (CommRingCat.of R))] (i : U ⟶ P) [IsClosedImmersion i]
    [i.IsOver (Spec (CommRingCat.of R))] :
    let d := (HodgeAtoms.Stack.existsOrdinaryConormalDifferential (R := R) i).exists.choose
    Function.Exact (Scheme.Modules.Hom.app d ⊤)
        (Scheme.Modules.Hom.app (TauCeti.AlgebraicGeometry.cotangentMap R i) ⊤) ∧
      Function.Surjective
        (Scheme.Modules.Hom.app (TauCeti.AlgebraicGeometry.cotangentMap R i) ⊤) := by
  intro d
  have : IsAffine U := isAffine_of_isAffineHom i
  let B := Γ(P, ⊤)
  let A := Γ(U, ⊤)
  let I : Ideal B := i.ker.ideal ⟨⊤, isAffineOpen_top P⟩
  let _ : Algebra R B := ((P.baseRingToStructurePresheaf R).app (op (⊤ : P.Opens))).hom.toAlgebra
  let _ : Algebra B A := (i.appLE (⊤ : P.Opens) (⊤ : U.Opens) le_rfl).hom.toAlgebra
  let _ : Algebra R A := ((U.baseRingToStructurePresheaf R).app (op (⊤ : U.Opens))).hom.toAlgebra
  have : IsScalarTower R B A :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R i ⊤ ⊤ le_rfl
  have halg : (algebraMap B A : B →+* A) = (i.app ⊤).hom := by
    rw [RingHom.algebraMap_toAlgebra]
    simpa only [Scheme.Hom.preimage_top] using
      congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_eq_app (f := i) (U := (⊤ : P.Opens)))
  have hsurj : Function.Surjective (algebraMap B A) := by
    rw [halg]
    exact closedImmersion_app_top_surjective i
  have hker : RingHom.ker (algebraMap B A) = I := by
    rw [halg]
    exact closedImmersion_ker_app_top i
  let eBA : (B ⧸ I) ≃ₐ[B] A :=
    (Ideal.quotientEquivAlgOfEq B hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId B A) hsurj)
  let _ : Module B Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, ⊤) :=
    Module.compHom _ (algebraMap B A)
  have : IsScalarTower B A Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, ⊤) :=
    IsScalarTower.of_compHom _ _ _
  let _ : Module B Γ(i.conormal.obj, ⊤) :=
    Module.compHom _ (algebraMap B A)
  have : IsScalarTower B A Γ(i.conormal.obj, ⊤) :=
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
      (by rw [Scheme.Hom.preimage_top]) (fun _ => rfl) pbIdeal (fun _ => rfl)
  let eI : Γ(i.ker.sheaf, ⊤) ≃ₗ[B] I :=
    (i.ker.sheafSectionsEquiv ⊤).trans
      (LinearEquiv.ofEq _ _ (Scheme.IdealSheafData.sections_eq_ideal i.ker ⟨⊤, isAffineOpen_top P⟩))
  have hpullΩ : ∀ y : Γ(P.relativeDifferentials R, ⊤),
      i.pullbackSectionsLE (P.relativeDifferentials R) ⊤ ⊤ le_rfl y =
        i.pullbackSections (P.relativeDifferentials R) ⊤ y := by
    intro y
    simpa using (Scheme.Hom.pullbackSectionsLE_self (g := i) (M := P.relativeDifferentials R)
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
  let Utop : P.affineOpens := ⟨⊤, isAffineOpen_top P⟩
  let Vtop : U.affineOpens := ⟨⊤, isAffineOpen_top U⟩
  let _ : Module B Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤) :=
    Module.compHom _ (algebraMap B A)
  have : IsScalarTower B A (A ⊗[B] Ω[B⁄R]) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower B A Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let eΩ_A : A ⊗[B] Ω[B⁄R] ≃ₗ[A] Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤) :=
    pullbackRelativeDifferentialsSectionsEquiv R i Utop Vtop le_rfl
  let eΩ : (B ⧸ I) ⊗[B] Ω[B⁄R] ≃ₗ[B]
      Γ((Scheme.Modules.pullback i).obj (P.relativeDifferentials R), ⊤) :=
    (TensorProduct.congr eBA.toLinearEquiv (LinearEquiv.refl B Ω[B⁄R])).trans
      (eΩ_A.restrictScalars B)
  let eSource : Ω[A⁄R] ≃ₗ[A] Γ(U.relativeDifferentials R, ⊤) :=
    relativeDifferentialsSectionsEquiv R U Vtop
  have hcomm_d : ∀ y : I,
      Scheme.Modules.Hom.app d ⊤ (eCot (I.toCotangent y)) =
        eΩ ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D R B y.1) := by
    intro y
    obtain ⟨s, hs⟩ := eI.surjective y
    subst hs
    have hCot : eCot (I.toCotangent (eI s)) =
        Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
          (i.pullbackSections i.ker.sheaf ⊤ s) := by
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
                (I.toCotangent (eI s))))) := by rfl
        _ = eConv (hBC.equiv ((1 : A) ⊗ₜ[B] s)) := by rw [h1, h2]
        _ = eConv (i.pullbackSections i.ker.sheaf ⊤ s) := by rw [h3]
        _ = Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
              (i.pullbackSections i.ker.sheaf ⊤ s) := by
            simp [eConv, Scheme.Modules.Hom.appₗ_apply]
    have h1 := ordinaryConormalDifferential_app_top_pullbackSections (R := R) i s
    rw [hCot]
    change Scheme.Modules.Hom.app (i.conormalObjIsoPullbackKer.inv ≫ d) ⊤
      (i.pullbackSections i.ker.sheaf ⊤ s) = _
    rw [h1]
    simp only [B, A, I, eΩ, eΩ_A, eI, LinearEquiv.trans_apply,
      LinearEquiv.restrictScalars_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, AlgEquiv.coe_toLinearEquiv, map_one,
      Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply,
      LinearEquiv.coe_ofEq_apply]
    rw [pullbackRelativeDifferentialsSectionsEquiv_tmul_D R i Utop Vtop le_rfl
          (1 : A) (Scheme.Modules.Hom.app i.ker.sheafι ⊤ s)]
    rw [one_smul, hpullΩ]
  have hcomm_cot : ∀ z : (B ⧸ I) ⊗[B] Ω[B⁄R],
      (TauCeti.AlgebraicGeometry.cotangentMap R i).app ⊤ (eΩ z) =
        eSource (KaehlerDifferential.mapBaseChange R B A
          (TensorProduct.congr eBA.toLinearEquiv (LinearEquiv.refl B Ω[B⁄R]) z)) := by
    intro z
    exact cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv R i Utop Vtop le_rfl
      (TensorProduct.congr eBA.toLinearEquiv (LinearEquiv.refl B Ω[B⁄R]) z)
  have hcongr_symm : ∀ w : A ⊗[B] Ω[B⁄R],
      TensorProduct.congr eBA.toLinearEquiv (LinearEquiv.refl B Ω[B⁄R])
        (TensorProduct.congr eBA.symm.toLinearEquiv (LinearEquiv.refl B Ω[B⁄R]) w) = w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a ω => simp [TensorProduct.congr_tmul]
  have hcongr_symm' : ∀ w : (B ⧸ I) ⊗[B] Ω[B⁄R],
      TensorProduct.congr eBA.symm.toLinearEquiv (LinearEquiv.refl B Ω[B⁄R])
        (TensorProduct.congr eBA.toLinearEquiv (LinearEquiv.refl B Ω[B⁄R]) w) = w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a ω => simp [TensorProduct.congr_tmul]
  constructor
  · intro u
    constructor
    · intro hu
      obtain ⟨z, rfl⟩ := eΩ.surjective u
      rw [hcomm_cot] at hu
      have hz : KaehlerDifferential.mapBaseChange R B A
          (TensorProduct.congr eBA.toLinearEquiv (LinearEquiv.refl B Ω[B⁄R]) z) = 0 :=
        eSource.injective (hu.trans (map_zero _).symm)
      obtain ⟨x, hx⟩ := (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange
        R B A hsurj _).mp hz
      obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ x
      have hz2 : (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D R B y.1 = z := by
        have hcc := congrArg
          (TensorProduct.congr eBA.symm.toLinearEquiv (LinearEquiv.refl B Ω[B⁄R])) hx
        rw [KaehlerDifferential.kerCotangentToTensor_toCotangent] at hcc
        rw [hcongr_symm'] at hcc
        simpa only [TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          AlgEquiv.coe_toLinearEquiv, map_one] using hcc
      refine ⟨eCot (I.toCotangent ⟨y.1, hker ▸ y.2⟩), ?_⟩
      rw [hcomm_d, hz2]
    · rintro ⟨s, rfl⟩
      obtain ⟨x, rfl⟩ := eCot.surjective s
      obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective I x
      rw [hcomm_d, hcomm_cot]
      have h0 : KaehlerDifferential.mapBaseChange R B A
          (TensorProduct.congr eBA.toLinearEquiv (LinearEquiv.refl B Ω[B⁄R])
            ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D R B y.1)) = 0 := by
        rw [TensorProduct.congr_tmul]
        simp only [LinearEquiv.refl_apply, AlgEquiv.coe_toLinearEquiv, map_one]
        exact (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange R B A hsurj _).mpr
          ⟨(RingHom.ker (algebraMap B A)).toCotangent ⟨y.1, hker.symm ▸ y.2⟩,
            KaehlerDifferential.kerCotangentToTensor_toCotangent R B A ⟨y.1, hker.symm ▸ y.2⟩⟩
      rw [h0, map_zero]
  · intro z'
    obtain ⟨w, rfl⟩ := eSource.surjective z'
    obtain ⟨v, hv⟩ := KaehlerDifferential.mapBaseChange_surjective R B A hsurj w
    refine ⟨eΩ (TensorProduct.congr eBA.symm.toLinearEquiv
      (LinearEquiv.refl B Ω[B⁄R]) v), ?_⟩
    rw [hcomm_cot]
    congr 1
    rw [← hv]
    congr 1
    rw [hcongr_symm]

end HodgeAtoms
