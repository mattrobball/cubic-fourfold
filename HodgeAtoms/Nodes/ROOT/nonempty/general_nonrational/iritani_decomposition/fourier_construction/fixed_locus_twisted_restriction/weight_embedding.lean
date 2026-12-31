module
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Exact

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti
namespace HodgeAtoms
local notation "T" => SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false
local notation "Characters" n:max => SplitTorus.characterGroup (ULift.{0} (Fin n))

/-- Pullback by a torus isogeny embeds the signed weight labels and fixes zero. -/
theorem bigJFixed_weight_embedding (ρ : T ⟶ T) (hρ : GroupScheme.IsIsogeny ρ) :
    let χ := fun i : Fin 1 →₀ ℤ => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    ∃ e : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ), e 0 = 0 ∧
      ∀ i, ρ ≫ SplitTorus.characterGroupSchemeMap (R := ℂ) (χ i) =
        SplitTorus.characterGroupSchemeMap (R := ℂ) (χ (e i)) := by
  intro χ
  classical
  -- Recover the lattice map contravariantly from the given scheme morphism.
  let sourceComparison := DiagonalizableGroup.schemeFunctor_obj ℂ (op (Characters 1))
  let targetComparison := DiagonalizableGroup.schemeFunctor_obj ℂ (op (Characters 1))
  let full := DiagonalizableGroup.fullyFaithfulSchemeFunctor ℂ
  let arrow := eqToHom sourceComparison ≫ ρ ≫ eqToHom targetComparison.symm
  let f : Characters 1 ⟶ Characters 1 := (full.preimage arrow).unop
  have hf : DiagonalizableGroup.groupSchemeMap ℂ f = ρ := by
    have h := full.map_preimage arrow
    rw [DiagonalizableGroup.schemeFunctor_map] at h
    exact (cancel_epi (eqToHom sourceComparison)).mp
      ((cancel_mono (eqToHom targetComparison.symm)).mp (by
        simpa only [Category.assoc, arrow, f] using h))
  have hρf : TauCeti.GroupScheme.IsIsogeny (DiagonalizableGroup.groupSchemeMap ℂ f) := by
    rw [hf]; exact hρ
  let p : Characters 1 →* Characters 1 := f.hom.hom
  let charHom {t : ℕ} (m : Characters t) :
      DiagonalizableGroup.multiplicativeCharacterGroup ⟶ Characters t :=
    FGCommGrpCat.ofHom (DiagonalizableGroup.uliftZPowersMulEquiv _ m)
  have charHom_comp (m : Characters 1) : charHom m ≫ f = charHom (p m) := by
    change FGCommGrpCat.ofHom (DiagonalizableGroup.uliftZPowersMulEquiv _ m) ≫ f =
      FGCommGrpCat.ofHom (DiagonalizableGroup.uliftZPowersMulEquiv _ (p m))
    apply FGCommGrpCat.hom_ext
    simp only [FGCommGrpCat.hom_hom_comp, FGCommGrpCat.hom_hom_ofHom]
    apply (DiagonalizableGroup.uliftZPowersMulEquiv (Characters 1)).symm.injective
    simp only [DiagonalizableGroup.uliftZPowersMulEquiv_symm_apply, MonoidHom.comp_apply,
      DiagonalizableGroup.uliftZPowersMulEquiv_apply, toAdd_ofAdd, zpow_one]
    rfl
  have hcharacter (χ : ULift.{0} (Fin 1) →₀ ℤ) :
      ρ ≫ SplitTorus.characterGroupSchemeMap (R := ℂ) χ =
        DiagonalizableGroup.characterGroupSchemeMap (R := ℂ) (Characters 1)
          (p (Multiplicative.ofAdd χ)) := by
    let m : Characters 1 := Multiplicative.ofAdd χ
    have hχ : SplitTorus.characterGroupSchemeMap (R := ℂ) χ =
        DiagonalizableGroup.groupSchemeMap ℂ (charHom m) :=
      (SplitTorus.characterGroupSchemeMap_def χ).trans
        (DiagonalizableGroup.characterGroupSchemeMap_def (Characters 1) m)
    calc
      _ = DiagonalizableGroup.groupSchemeMap ℂ f ≫
          DiagonalizableGroup.groupSchemeMap ℂ (charHom m) :=
        congrArg₂ (fun f g => f ≫ g) hf.symm hχ
      _ = DiagonalizableGroup.groupSchemeMap ℂ (charHom m ≫ f) :=
        (DiagonalizableGroup.groupSchemeMap_comp ℂ (charHom m) f).symm
      _ = DiagonalizableGroup.groupSchemeMap ℂ (charHom (p m)) :=
        congrArg (DiagonalizableGroup.groupSchemeMap ℂ) (charHom_comp m)
      _ = _ := (DiagonalizableGroup.characterGroupSchemeMap_def (R := ℂ) _ _).symm
  have hp : Function.Injective p :=
    (DiagonalizableGroup.flat_and_surjective_groupSchemeMap_iff ℂ f).mp
      ((GroupScheme.isIsogeny_iff _).mp hρf).2
  let back := fun a : Characters 1 => Finsupp.embDomain
    (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(Multiplicative.toAdd a : ULift.{0} (Fin 1) →₀ ℤ))
  have rev (a : Characters 1) : χ (back a) = (Multiplicative.toAdd a : ULift.{0} (Fin 1) →₀ ℤ) := by
    apply Finsupp.ext
    rintro ⟨i⟩
    change Finsupp.embDomain _ _ (Equiv.ulift.symm.toEmbedding i) = _
    rw [Finsupp.embDomain_apply_self, Finsupp.neg_apply]
    change -Finsupp.embDomain _ _ (Equiv.ulift.toEmbedding (ULift.up i)) = _
    rw [Finsupp.embDomain_apply_self, Finsupp.neg_apply, neg_neg]
  have inj : Function.Injective χ := fun i j h =>
    neg_injective (Finsupp.embDomain_injective _ h)
  let a := fun i => p (Multiplicative.ofAdd (χ i))
  refine ⟨⟨fun i => back (a i), fun i j h => ?_⟩, ?_, ?_⟩
  · apply inj
    have he := congrArg χ h
    rw [rev, rev] at he
    exact congrArg (fun x : Characters 1 => (Multiplicative.toAdd x : ULift.{0} (Fin 1) →₀ ℤ)) (hp (congrArg Multiplicative.ofAdd he))
  · change back (a 0) = 0
    apply inj
    rw [rev]
    simp [a,χ]
    exact map_one p
  · intro i
    change _ = SplitTorus.characterGroupSchemeMap (R := ℂ) (χ (back (a i)))
    rw [rev]
    exact (hcharacter (χ i)).trans (SplitTorus.characterGroupSchemeMap_def _).symm

end HodgeAtoms
