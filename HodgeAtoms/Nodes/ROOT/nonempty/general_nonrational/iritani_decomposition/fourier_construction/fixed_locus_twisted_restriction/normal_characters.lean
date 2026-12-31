module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Isogeny
import TauCeti.RingTheory.RegularLocalRing.Basic

public section

open CategoryTheory
open scoped MonObj
namespace HodgeAtoms
universe u


/-- A torus isogeny acts injectively on the integral character lattice. -/
theorem bigJFixed_isogeny_nonzero {k : Type u} [Field k] {r s : ℕ}
    (b : TauCeti.SplitTorus.groupScheme k (ULift (Fin s)) ⟶
      TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
    (hb : TauCeti.GroupScheme.IsIsogeny b)
    {a : ULift.{u} (Fin r) →₀ ℤ} {χ : ULift.{u} (Fin s) →₀ ℤ}
    (ha : a ≠ 0)
    (h : b ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := k) a =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := k) χ) :
    χ ≠ 0 := by
  classical
  let F := TauCeti.DiagonalizableGroup.schemeFunctor k
  have hFF : F.FullyFaithful :=
    TauCeti.DiagonalizableGroup.fullyFaithfulSchemeFunctor (R := k)
  let hs : F.obj (Opposite.op (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin s)))) =
      TauCeti.SplitTorus.groupScheme k (ULift (Fin s)) := TauCeti.DiagonalizableGroup.schemeFunctor_obj k _
  let hr : F.obj (Opposite.op (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) =
      TauCeti.SplitTorus.groupScheme k (ULift (Fin r)) := TauCeti.DiagonalizableGroup.schemeFunctor_obj k _
  let φop : Opposite.op (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin s))) ⟶
      Opposite.op (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))) :=
    F.preimage (eqToHom hs ≫ b ≫ eqToHom hr.symm)
  let φ : TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)) ⟶
      TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin s)) := φop.unop
  have hbeq : b = TauCeti.DiagonalizableGroup.groupSchemeMap k φ := by
    have h := F.map_preimage (eqToHom hs ≫ b ≫ eqToHom hr.symm)
    rw [TauCeti.DiagonalizableGroup.schemeFunctor_map] at h
    have h3 := (cancel_epi (eqToHom hs)).mp h
    exact ((cancel_mono (eqToHom hr.symm)).mp h3).symm
  let L : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] (ULift.{u} (Fin s) →₀ ℤ) :=
    (MonoidHom.toAdditive φ.hom.hom).toIntLinearMap
  let charHom {t : ℕ} (m : TauCeti.SplitTorus.characterGroup (ULift (Fin t))) :
      TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup ⟶
        TauCeti.SplitTorus.characterGroup (ULift (Fin t)) :=
    TauCeti.FGCommGrpCat.ofHom (TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv _ m)
  have charHom_comp (m : TauCeti.SplitTorus.characterGroup (ULift (Fin r))) :
      charHom m ≫ φ = charHom (φ.hom.hom m) := by
    change TauCeti.FGCommGrpCat.ofHom (TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv _ m) ≫ φ =
      TauCeti.FGCommGrpCat.ofHom (TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv _ (φ.hom.hom m))
    apply TauCeti.FGCommGrpCat.hom_ext
    simp only [TauCeti.FGCommGrpCat.hom_hom_comp, TauCeti.FGCommGrpCat.hom_hom_ofHom]
    apply (TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv
      (TauCeti.SplitTorus.characterGroup (ULift (Fin s)))).symm.injective
    simp only [TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv_symm_apply, MonoidHom.comp_apply,
      TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv_apply, toAdd_ofAdd, zpow_one]
  have hchar (χ : ULift.{u} (Fin r) →₀ ℤ) :
      b ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := k) χ =
        TauCeti.SplitTorus.characterGroupSchemeMap (R := k) (L.toFun χ) := by
    let m : TauCeti.SplitTorus.characterGroup (ULift (Fin r)) := Multiplicative.ofAdd χ
    have hχ : TauCeti.SplitTorus.characterGroupSchemeMap (R := k) χ =
        TauCeti.DiagonalizableGroup.groupSchemeMap k (charHom m) :=
      (TauCeti.SplitTorus.characterGroupSchemeMap_def χ).trans
        (TauCeti.DiagonalizableGroup.characterGroupSchemeMap_def _ m)
    have hstep : TauCeti.DiagonalizableGroup.groupSchemeMap k φ ≫
        TauCeti.SplitTorus.characterGroupSchemeMap (R := k) χ =
        TauCeti.DiagonalizableGroup.characterGroupSchemeMap (R := k)
          (TauCeti.SplitTorus.characterGroup (ULift (Fin s))) (φ.hom.hom m) := by
      calc
        _ = TauCeti.DiagonalizableGroup.groupSchemeMap k φ ≫
            TauCeti.DiagonalizableGroup.groupSchemeMap k (charHom m) := by rw [hχ]
        _ = TauCeti.DiagonalizableGroup.groupSchemeMap k (charHom m ≫ φ) :=
          (TauCeti.DiagonalizableGroup.groupSchemeMap_comp k (charHom m) φ).symm
        _ = TauCeti.DiagonalizableGroup.groupSchemeMap k (charHom (φ.hom.hom m)) :=
          congrArg (TauCeti.DiagonalizableGroup.groupSchemeMap k) (charHom_comp m)
        _ = _ := (TauCeti.DiagonalizableGroup.characterGroupSchemeMap_def (R := k) _ _).symm
    rw [hbeq, hstep]
    have hL : φ.hom.hom (Multiplicative.ofAdd χ) = Multiplicative.ofAdd (L.toFun χ) := by
      show φ.hom.hom (Multiplicative.ofAdd χ) =
        Multiplicative.ofAdd ((MonoidHom.toAdditive φ.hom.hom).toIntLinearMap χ)
      rfl
    rw [hL]
    exact (TauCeti.SplitTorus.characterGroupSchemeMap_def (R := k) (L.toFun χ)).symm
  have hφ : Function.Injective φ.hom.hom :=
    ((TauCeti.DiagonalizableGroup.isCentralIsogeny_groupSchemeMap_iff k φ).mp
      (by rw [← hbeq]; exact hb.isCentral_of_isCommMonObj)).1
  have ht := (hchar a).symm.trans h
  rw [TauCeti.SplitTorus.characterGroupSchemeMap_def,
      TauCeti.SplitTorus.characterGroupSchemeMap_def] at ht
  have hχ : φ.hom.hom (Multiplicative.ofAdd a) = Multiplicative.ofAdd χ :=
    TauCeti.DiagonalizableGroup.characterGroupSchemeMap_injective _ ht
  intro hz
  apply ha
  apply Multiplicative.ofAdd.injective
  apply hφ
  exact hχ.trans ((congrArg Multiplicative.ofAdd hz).trans (map_one φ.hom.hom).symm)

/-- The opposite characters of distinct nonzero integer weights remain
distinct and nonzero after reparametrization by a nonzero character. -/
theorem bigJFixed_normal_characters {Wt : Finset ℤ} (hw : 0 ∉ Wt)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0) :
    ∃ a : Wt → Fin 1 →₀ ℤ, Function.Injective a ∧ (∀ j, a j ≠ 0) ∧
      ∀ j, Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
        (-(a j)) = (j : ℤ) • χ := by
  let t := ULift.up (0 : Fin 1)
  have ht : χ t ≠ 0 := fun h => hχ (Finsupp.ext fun i => by
    rw [Subsingleton.elim i t, h, Finsupp.zero_apply])
  let a (j : Wt) := Finsupp.single (0 : Fin 1) (-((j : ℤ) * χ t))
  refine ⟨a, ?_, ?_, ?_⟩
  · intro j k h
    apply Subtype.ext
    apply mul_right_cancel₀ ht
    simpa [a] using congrArg (fun z : Fin 1 →₀ ℤ => z 0) h
  · intro j h
    have hj : (j : ℤ) ≠ 0 := fun he => hw (he ▸ j.property)
    exact (neg_ne_zero.mpr (mul_ne_zero hj ht)) (by
      simpa [a] using congrArg (fun z : Fin 1 →₀ ℤ => z 0) h)
  · intro j
    apply Finsupp.ext
    intro i
    rw [Subsingleton.elim i t]
    change Finsupp.embDomain Equiv.ulift.symm.toEmbedding (-(a j))
      (Equiv.ulift.symm.toEmbedding 0) = _
    rw [Finsupp.embDomain_apply_self]
    simp [a, t]

end HodgeAtoms
