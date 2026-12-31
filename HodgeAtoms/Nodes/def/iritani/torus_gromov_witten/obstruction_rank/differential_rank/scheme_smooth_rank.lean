module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_vanishing
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_affine_decomp
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import Oka.Algebra.Category.ModuleCat.Sheaf.Free

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Abstract dual-basis criterion for a free sheaf of modules of rank `n`: `n` sections and `n`
functionals with Kronecker-delta pairing and partition of unity yield an isomorphism from the
free module on `ULift (Fin n)`. -/
private theorem free_iso_of_dual_basis {C : Type*} [Category C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J RingCat.{u + 1}} (M : SheafOfModules.{u + 1} R) (n : ℕ)
    (Φ_k : Fin n → (M ⟶ SheafOfModules.unit R))
    (s_sec : Fin n → M.sections)
    (hδ : ∀ (k j : Fin n) (T : Cᵒᵖ),
      ((Φ_k k).val.app T).hom ((s_sec j).val T) = if k = j then (1 : R.obj.obj T) else 0)
    (hId : (∑ k : Fin n, Φ_k k ≫ M.unitHomEquiv.symm (s_sec k)) = 𝟙 M) :
    ∃ σ : ULift.{u + 1} (Fin n) → M.sections, IsIso (M.freeHomEquiv.symm σ) := by
  let I := ULift.{u + 1} (Fin n)
  let s_u : I → M.sections := fun k => s_sec k.down
  let Ψ : SheafOfModules.free (R := R) I ⟶ M := M.freeHomEquiv.symm s_u
  let Φ : M ⟶ SheafOfModules.free (R := R) I :=
    ∑ k : I, Φ_k k.down ≫ SheafOfModules.ιFree k
  have hΨΦ : Ψ ≫ Φ = 𝟙 (SheafOfModules.free (R := R) I) := by
    refine Limits.Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (R := R) I) _ _
      fun j => ?_
    change SheafOfModules.ιFree (R := R) j ≫ (Ψ ≫ Φ) =
      SheafOfModules.ιFree (R := R) j ≫ 𝟙 (SheafOfModules.free (R := R) I)
    rw [Category.comp_id, ← Category.assoc, ← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
    simp only [Ψ, Equiv.apply_symm_apply, Φ, Preadditive.comp_sum, ← Category.assoc]
    rw [Finset.sum_eq_single j]
    · have hid : M.unitHomEquiv.symm (s_u j) ≫ Φ_k j.down = 𝟙 (SheafOfModules.unit R) := by
        apply (SheafOfModules.unit R).unitHomEquiv.injective
        rw [SheafOfModules.unitHomEquiv_comp_apply, Equiv.apply_symm_apply]
        ext T
        change ((Φ_k j.down).val.app T).hom ((s_sec j.down).val T) = (1 : R.obj.obj T)
        simpa using hδ j.down j.down T
      rw [hid, Category.id_comp]
    · intro k _ hkj
      have hne : k.down ≠ j.down := fun h => hkj (ULift.ext h)
      have hzero : M.unitHomEquiv.symm (s_u j) ≫ Φ_k k.down = 0 := by
        apply (SheafOfModules.unit R).unitHomEquiv.injective
        rw [SheafOfModules.unitHomEquiv_comp_apply, Equiv.apply_symm_apply]
        ext T
        change ((Φ_k k.down).val.app T).hom ((s_sec j.down).val T) = (0 : R.obj.obj T)
        simpa [hne] using hδ k.down j.down T
      rw [hzero, Limits.zero_comp]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hΦΨ : Φ ≫ Ψ = 𝟙 M := by
    have hcomp_sum : Φ ≫ Ψ = ∑ k : I, Φ_k k.down ≫ M.unitHomEquiv.symm (s_u k) := by
      dsimp only [Φ]
      rw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Category.assoc, ← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply,
        Equiv.apply_symm_apply]
    rw [hcomp_sum]
    exact (Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl).trans hId
  exact ⟨s_u, ⟨⟨Φ, hΨΦ, hΦΨ⟩⟩⟩

/-- At any point `y` of a smooth morphism of schemes `p : Y ⟶ B` of relative dimension `r`, there
are affine open neighborhoods `V ⊆ p ⁻¹ᵁ U` around `y` with `Ω[Γ(Y, V) ⁄ Γ(B, U)]` free of rank
`r`. -/
private theorem exists_affine_free_kaehler_of_smoothOfRelativeDimension
    {Y B : Scheme.{u}} (p : Y ⟶ B) (r : ℕ) [hp : SmoothOfRelativeDimension r p] (y : Y) :
    ∃ (U : B.Opens) (_ : IsAffineOpen U) (V : Y.Opens) (_ : IsAffineOpen V)
      (_ : y ∈ V) (eVU : V ≤ p ⁻¹ᵁ U),
      letI : Algebra Γ(B, U) Γ(Y, V) := (p.appLE U V eVU).hom.toAlgebra
      Nonempty (Ω[Γ(Y, V) ⁄ Γ(B, U)] ≃ₗ[Γ(Y, V)] (Fin r → Γ(Y, V))) := by
  obtain ⟨U, hUaff, V, hVaff, hyV, eVU, hStd⟩ :=
    hp.exists_isStandardSmoothOfRelativeDimension y
  let _ : Algebra Γ(B, U) Γ(Y, V) := (p.appLE U V eVU).hom.toAlgebra
  have _ : Algebra.IsStandardSmoothOfRelativeDimension r Γ(B, U) Γ(Y, V) := hStd.toAlgebra
  obtain ⟨ι, σ_pres, hfinσ, hfinι, ⟨P, hPdim⟩⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := r) (R := Γ(B, U)) (S := Γ(Y, V))
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have _ : Fintype σ_pres := Fintype.ofFinite σ_pres
  have hcard : Fintype.card ((Set.range P.map)ᶜ : Set ι) = r := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective P.map_inj]
    simpa [Algebra.Presentation.dimension, Nat.card_eq_fintype_card] using hPdim
  let eFin : ((Set.range P.map)ᶜ : Set ι) ≃ Fin r := Fintype.equivFinOfCardEq hcard
  exact ⟨U, hUaff, V, hVaff, hyV, eVU, ⟨(P.basisKaehler.reindex eFin).equivFun⟩⟩

/-- Given affine opens `V ⊆ p ⁻¹ᵁ U` where `Ω[Γ(Y, V) ⁄ Γ(B, U)]` is free of rank `r`, the
restriction of the small étale relative differentials of `p` to the slice over `V` is free of
rank `r`. -/
private theorem free_rank_etale_differentials_over_affine
    {Y B : Scheme.{u}} (p : Y ⟶ B)
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    {U : B.Opens} (hUaff : IsAffineOpen U) {V : Y.Opens} (hVaff : IsAffineOpen V)
    (eVU : V ≤ p ⁻¹ᵁ U) (r : ℕ)
    (eK : @LinearEquiv Γ(Y, V) Γ(Y, V) _ _ (RingHom.id _) (RingHom.id _) _ _
      (@KaehlerDifferential Γ(B, U) Γ(Y, V) _ _ (p.appLE U V eVU).hom.toAlgebra)
      (Fin r → Γ(Y, V)) _ _ _ _) :
    let φ := inducedEtaleRingedToposMorphism (EtaleDiffLF.schemeStackHom p) hB hY
    let Ω := (sheafDifferentialPair φ.structureMap).1
    ∃ σ : ULift.{u + 1} (Fin r) → (Ω.over (EtaleDiffLF.affineOpenEtaleObj hVaff)).sections,
      IsIso ((Ω.over (EtaleDiffLF.affineOpenEtaleObj hVaff)).freeHomEquiv.symm σ) := by
  intro φ Ω
  let V_et := EtaleDiffLF.affineOpenEtaleObj hVaff
  let R_Y := structureSheafCommRing (schemeStack Y).toSchPseudofunctor
  let JY := etaleTopology (schemeStack Y).toSchPseudofunctor
  let ρV := EtaleDiffLF.etaleOpenSectionsEquiv hY hVaff
  let R_V := ringCatSheaf ((JY.overPullback CommRingCat.{u + 1} V_et).obj R_Y)
  let ΩV : SheafOfModules.{u + 1} R_V := Ω.over V_et
  let _ : Algebra Γ(B, U) Γ(Y, V) := (p.appLE U V eVU).hom.toAlgebra
  let _ : Algebra Γ(B, U) (R_Y.obj.obj (op V_et)) :=
    (ρV.toRingHom.comp (p.appLE U V eVU).hom).toAlgebra
  let _ : Algebra Γ(Y, V) (R_Y.obj.obj (op V_et)) := ρV.toRingHom.toAlgebra
  have _ : IsScalarTower Γ(B, U) Γ(Y, V) (R_Y.obj.obj (op V_et)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hV_et_aff : IsAffineEtaleObject V_et := ⟨Spec Γ(Y, V), inferInstance, ⟨Iso.refl _⟩⟩
  let d0 (k : Fin r) := EtaleDiffLF.coordDerivation p hY hVaff eVU r eK k
  have hD_ex (k : Fin r) :=
    EtaleDiffLF.exists_unique_slice_derivation (schemeStack Y) hY V_et hV_et_aff (d0 k)
  let D (k : Fin r) := (hD_ex k).choose
  have hD_spec (k : Fin r) := (hD_ex k).choose_spec
  have hD_van (k : Fin r) : ∀ (T : Over V_et)
      (s : ((Sheaf.ringedInverseImage φ.geometric).obj
        (structureSheafCommRing (schemeStack B).toSchPseudofunctor)).obj.obj (op T.left)),
      D k T (φ.structureMap.hom.app (op T.left) s) = 0 :=
    EtaleDiffLF.slice_derivation_vanishes_on_structureMap p hY hB hUaff hVaff eVU (D k)
      (hD_spec k).1 (hD_spec k).2.1 (hD_spec k).2.2.2
  let αV := (JY.overPullback CommRingCat.{u + 1} V_et).map φ.structureMap
  let derOver (k : Fin r) :
      PresheafOfModulesOfCommRing.Derivation'
        (M := (SheafOfModules.unit R_V).val) αV.hom :=
    { d := fun {T} => D k T.unop
      d_mul := fun {T} a b => (hD_spec k).1 T.unop a b
      d_map := fun {T₁ T₂} f a => (hD_spec k).2.1 f.unop a
      d_app := fun {T} s => hD_van k T.unop s }
  have hUniv (k : Fin r) :=
    (sheafDifferentialPair_universal αV (SheafOfModules.unit R_V)).2 (derOver k)
  let ψ_k (k : Fin r) : (sheafDifferentialPair αV).1 ⟶ SheafOfModules.unit R_V :=
    (hUniv k).choose
  have hψ_k (k : Fin r) : (sheafDifferentialPair αV).2.postcomp (ψ_k k).val = derOver k :=
    (hUniv k).choose_spec
  let eOver : ΩV ≅ (sheafDifferentialPair αV).1 := sheafDifferentialPairOverIso φ.structureMap V_et
  let Φ_k (k : Fin r) : ΩV ⟶ SheafOfModules.unit R_V := eOver.hom ≫ ψ_k k
  have hΦ_d (k : Fin r) (T : Over V_et) (a : R_Y.obj.obj (op T.left)) :
      ((Φ_k k).val.app (op T)).hom ((sheafDifferentialPair φ.structureMap).2.d (X := op T.left) a) =
        D k T a := by
    have hinv := sheafDifferentialPairOverIso_inv_d φ.structureMap V_et (op T) a
    rw [← hinv]
    have hcomp : ((Φ_k k).val.app (op T)).hom
        ((eOver.inv.val.app (op T)).hom ((sheafDifferentialPair αV).2.d (X := op T) a)) =
        (((eOver.inv ≫ eOver.hom ≫ ψ_k k).val.app (op T)).hom)
          ((sheafDifferentialPair αV).2.d (X := op T) a) := rfl
    change ((Φ_k k).val.app (op T)).hom
        ((eOver.inv.val.app (op T)).hom ((sheafDifferentialPair αV).2.d (X := op T) a)) = _
    rw [hcomp, ← Category.assoc, eOver.inv_hom_id, Category.id_comp]
    exact congrArg (fun δ : PresheafOfModulesOfCommRing.Derivation'
        (M := (SheafOfModules.unit R_V).val) αV.hom =>
      δ.d (X := op T) a) (hψ_k k)
  let _ : Module Γ(Y, V) (Ω.val.obj (op V_et)) :=
    Module.compHom (Ω.val.obj (op V_et)) ρV.toRingHom
  let _ : Module Γ(B, U) (Ω.val.obj (op V_et)) :=
    Module.compHom (Ω.val.obj (op V_et)) (ρV.toRingHom.comp (p.appLE U V eVU).hom)
  have _ : IsScalarTower Γ(B, U) Γ(Y, V) (Ω.val.obj (op V_et)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let d_V := EtaleDiffLF.openEtaleDerivation p hY hB hUaff hVaff eVU
  let ω (k : Fin r) : Ω.val.obj (op V_et) := d_V.liftKaehlerDifferential (eK.symm (Pi.single k 1))
  let s_sec (k : Fin r) : ΩV.sections :=
    PresheafOfModules.sectionsMk
      (fun T => Ω.val.map T.unop.hom.op (ω k))
      (fun {T₁ T₂} f => by
        change Ω.val.map f.unop.left.op (Ω.val.map T₁.unop.hom.op (ω k)) =
          Ω.val.map T₂.unop.hom.op (ω k)
        rw [← PresheafOfModules.map_comp_apply, ← op_comp, Over.w f.unop])
  let Φ_app (k : Fin r) (T : Over V_et) :
      Ω.val.obj (op T.left) →ₗ[R_Y.obj.obj (op T.left)] R_Y.obj.obj (op T.left) :=
    ((Φ_k k).val.app (op T)).hom
  let Φ_V (k : Fin r) :
      Ω.val.obj (op V_et) →ₗ[R_Y.obj.obj (op V_et)] R_Y.obj.obj (op V_et) :=
    Φ_app k (Over.mk (𝟙 V_et))
  have hΦ_ω (k j : Fin r) :
      Φ_V k (ω j) = if k = j then 1 else 0 := by
    let f_lin : KaehlerDifferential Γ(B, U) Γ(Y, V) →ₗ[Γ(Y, V)] R_Y.obj.obj (op V_et) :=
      { toFun := fun x => Φ_V k (d_V.liftKaehlerDifferential x)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun a x => by
          change Φ_V k (d_V.liftKaehlerDifferential (a • x)) =
            ρV a * Φ_V k (d_V.liftKaehlerDifferential x)
          rw [map_smul]
          change Φ_V k (ρV a • d_V.liftKaehlerDifferential x) = _
          rw [map_smul]; rfl }
    let g_lin : KaehlerDifferential Γ(B, U) Γ(Y, V) →ₗ[Γ(Y, V)] R_Y.obj.obj (op V_et) :=
      { toFun := fun x => ρV (eK x k)
        map_add' := fun x y => by simp
        map_smul' := fun a x => by
          change ρV (eK (a • x) k) = ρV a * ρV (eK x k)
          rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul] }
    have hfg : f_lin = g_lin := by
      ext a
      change Φ_V k (d_V.liftKaehlerDifferential (KaehlerDifferential.D Γ(B, U) Γ(Y, V) a)) =
        ρV (eK (KaehlerDifferential.D Γ(B, U) Γ(Y, V) a) k)
      rw [Derivation.liftKaehlerDifferential_comp_D]
      rw [show d_V a = (sheafDifferentialPair φ.structureMap).2.d (X := op V_et) (ρV a) from
        EtaleDiffLF.openEtaleDerivation_apply p hY hB hUaff hVaff eVU a]
      rw [show Φ_V k ((sheafDifferentialPair φ.structureMap).2.d (X := op V_et) (ρV a)) =
          D k (Over.mk (𝟙 V_et)) (ρV a) from hΦ_d k (Over.mk (𝟙 V_et)) (ρV a),
        (hD_spec k).2.2.1 (ρV a)]
      rw [show d0 k (ρV a) =
          ρV (eK (KaehlerDifferential.D Γ(B, U) Γ(Y, V) (ρV.symm (ρV a))) k) from
        EtaleDiffLF.coordDerivation_apply p hY hVaff eVU r eK k (ρV a)]
      rw [ρV.symm_apply_apply]
    have hval := congrArg (fun l : KaehlerDifferential Γ(B, U) Γ(Y, V) →ₗ[Γ(Y, V)]
        R_Y.obj.obj (op V_et) => l (eK.symm (Pi.single j 1))) hfg
    change Φ_V k (ω j) = ρV (eK (eK.symm (Pi.single j 1)) k) at hval
    rw [hval, LinearEquiv.apply_symm_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  have hΦ_sec (k j : Fin r) (T : (Over V_et)ᵒᵖ) :
      ((Φ_k k).val.app T).hom ((s_sec j).val T) = if k = j then (1 : R_V.obj.obj T) else 0 := by
    let fT : T.unop ⟶ Over.mk (𝟙 V_et) := Over.homMk T.unop.hom (Category.comp_id T.unop.hom)
    have hnat := PresheafOfModules.naturality_apply (Φ_k k).val fT.op (ω j)
    change Φ_app k T.unop (Ω.val.map T.unop.hom.op (ω j)) =
      R_Y.obj.map T.unop.hom.op (Φ_V k (ω j)) at hnat
    change Φ_app k T.unop (Ω.val.map T.unop.hom.op (ω j)) = _
    rw [hnat, hΦ_ω k j]
    split_ifs <;> simp <;> rfl
  have hId : (∑ k : Fin r, Φ_k k ≫ ΩV.unitHomEquiv.symm (s_sec k)) = 𝟙 ΩV := by
    have hpost : eOver.inv ≫ (∑ k : Fin r, Φ_k k ≫ ΩV.unitHomEquiv.symm (s_sec k)) =
        eOver.inv ≫ 𝟙 ΩV := by
      apply (sheafDifferentialPair_universal αV ΩV).1
      ext T a
      have hLHS : ((eOver.inv ≫ (∑ k : Fin r, Φ_k k ≫ ΩV.unitHomEquiv.symm (s_sec k))).val.app T).hom
            ((sheafDifferentialPair αV).2.d a) =
          ∑ k : Fin r, (D k T.unop a) • (Ω.val.map T.unop.hom.op (ω k)) := by
        have hinv : (eOver.inv.val.app T) ((sheafDifferentialPair αV).2.d a) =
            (sheafDifferentialPair φ.structureMap).2.d (X := op T.unop.left) a :=
          sheafDifferentialPairOverIso_inv_d φ.structureMap V_et T a
        change ((∑ k : Fin r, Φ_k k ≫ ΩV.unitHomEquiv.symm (s_sec k)).val.app T)
            ((eOver.inv.val.app T) ((sheafDifferentialPair αV).2.d a)) = _
        rw [hinv]
        refine (SheafOfModules.val_app_sum Finset.univ
          (fun k => Φ_k k ≫ ΩV.unitHomEquiv.symm (s_sec k)) T _).trans ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        change ((ΩV.unitHomEquiv.symm (s_sec k)).val.app T)
            (((Φ_k k).val.app T).hom ((sheafDifferentialPair φ.structureMap).2.d (X := op T.unop.left) a)) = _
        rw [hΦ_d k T.unop a]
        rfl
      have hRHS : ((eOver.inv ≫ 𝟙 ΩV).val.app T).hom ((sheafDifferentialPair αV).2.d a) =
          (sheafDifferentialPair φ.structureMap).2.d (X := op T.unop.left) a := by
        rw [Category.comp_id]
        exact sheafDifferentialPairOverIso_inv_d φ.structureMap V_et T a
      change ((eOver.inv ≫ (∑ k : Fin r, Φ_k k ≫ ΩV.unitHomEquiv.symm (s_sec k))).val.app T).hom
          ((sheafDifferentialPair αV).2.d a) =
        ((eOver.inv ≫ 𝟙 ΩV).val.app T).hom ((sheafDifferentialPair αV).2.d a)
      rw [hLHS, hRHS]
      have hΩsheaf : Presieve.IsSheaf (JY.over V_et) (ΩV.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}) :=
        (isSheaf_iff_isSheaf_of_type _ _).mp
          ((sheafCompose (JY.over V_et) (forget AddCommGrpCat.{u + 1})).obj ⟨ΩV.val.presheaf, ΩV.isSheaf⟩).property
      have hcovAff := EtaleDiffLF.affineOver_generate_mem (schemeStack Y).toSchPseudofunctor V_et T.unop
      refine (hΩsheaf.isSheafFor (fun W' (_ : W' ⟶ T.unop) => IsAffineEtaleObject W'.left)
        hcovAff).isSeparatedFor.ext fun W h hWaff => ?_
      have hms : (Ω.val.map h.left.op).hom (∑ k : Fin r, D k T.unop a • Ω.val.map T.unop.hom.op (ω k)) =
          ∑ k : Fin r, (Ω.val.map h.left.op).hom (D k T.unop a • Ω.val.map T.unop.hom.op (ω k)) :=
        map_sum (Ω.val.map h.left.op).hom _ _
      change (Ω.val.map h.left.op).hom (∑ k : Fin r, D k T.unop a • Ω.val.map T.unop.hom.op (ω k)) =
        (Ω.val.map h.left.op).hom ((sheafDifferentialPair φ.structureMap).2.d (X := op T.unop.left) a)
      rw [hms, ← (sheafDifferentialPair φ.structureMap).2.d_map h.left.op a]
      have hsum_map : ∑ k : Fin r, Ω.val.map h.left.op (D k T.unop a • Ω.val.map T.unop.hom.op (ω k)) =
          ∑ k : Fin r, D k W (R_Y.obj.map h.left.op a) • Ω.val.map W.hom.op (ω k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsm := Ω.val.map_smul h.left.op (D k T.unop a) (Ω.val.map T.unop.hom.op (ω k))
        have hD := (hD_spec k).2.1 h a
        have hm : Ω.val.map h.left.op (Ω.val.map T.unop.hom.op (ω k)) = Ω.val.map W.hom.op (ω k) := by
          rw [← PresheafOfModules.map_comp_apply, ← op_comp, Over.w h]
        exact hsm.trans (congrArg₂ (· • ·) hD.symm hm)
      rw [hsum_map]
      exact EtaleDiffLF.derivation_decomp_on_affine_over p hY hB hUaff hVaff eVU r eK D
        (fun k => (hD_spec k).1) (fun k => (hD_spec k).2.1) (fun k => (hD_spec k).2.2.1)
        (fun k => (hD_spec k).2.2.2) W hWaff (R_Y.obj.map h.left.op a)
    exact (eOver.inv_comp_eq.mp (by simpa using hpost)).trans eOver.hom_inv_id
  exact free_iso_of_dual_basis ΩV r Φ_k s_sec hΦ_sec hId

/-- For a morphism of schemes `p : Y ⟶ B` that is smooth of relative dimension `r`, at any point
`y : Y` there is an affine open neighborhood `V` of `y` on whose small étale slice the sheaf of
relative differentials of `p` is free of rank `r`. -/
theorem exists_affine_free_rank_etale_differentials
    {Y B : Scheme.{u}} (p : Y ⟶ B) (r : ℕ) [hp : SmoothOfRelativeDimension r p] (y : Y) :
    let hY := schemeStack_isDeligneMumford Y
    let hB := schemeStack_isDeligneMumford B
    let φ := inducedEtaleRingedToposMorphism (EtaleDiffLF.schemeStackHom p) hB hY
    let Ω := (sheafDifferentialPair φ.structureMap).1
    ∃ (V : Y.Opens) (hVaff : IsAffineOpen V), y ∈ V ∧
      ∃ σ : ULift.{u + 1} (Fin r) → (Ω.over (EtaleDiffLF.affineOpenEtaleObj hVaff)).sections,
        IsIso ((Ω.over (EtaleDiffLF.affineOpenEtaleObj hVaff)).freeHomEquiv.symm σ) := by
  intro hY hB φ Ω
  obtain ⟨U, hUaff, V, hVaff, hyV, eVU, ⟨eK⟩⟩ :=
    exists_affine_free_kaehler_of_smoothOfRelativeDimension p r y
  exact ⟨V, hVaff, hyV, free_rank_etale_differentials_over_affine p hY hB hUaff hVaff eVU r eK⟩

end HodgeAtoms.Stack
