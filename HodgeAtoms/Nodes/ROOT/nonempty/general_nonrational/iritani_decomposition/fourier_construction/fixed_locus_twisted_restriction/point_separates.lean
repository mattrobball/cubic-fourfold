module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_separating_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_monomial

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
open MonoidalCategory Opposite

namespace HodgeAtoms.Stack

set_option quotPrecheck false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
  (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
local notation "cochr" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
  (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)


/-- The point at coordinate two separates all characters even after changing
the group by an arbitrary isogeny. -/
theorem bigJFixed_point_separates
    (z : Over.mk (𝟙 SpecC) ⟶ (splitTorusOver SpecC (ULift.{0} (Fin 1))).X)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial SpecC v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0)) :
    let test := fun t : Over.mk (𝟙 SpecC) ⟶ (splitTorusOver SpecC (ULift.{0} (Fin 1))).X =>
      ∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
        IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial SpecC χ) - 1)
    test z ∧ ∀ σ : Torus ⟶ Torus, TauCeti.GroupScheme.IsIsogeny σ →
      test (((z ≫ (Iso₀).hom.hom.hom) ≫ σ.hom.hom) ≫ (Iso₀).inv.hom.hom) := by
  intro test
  have hs : test z := by
    intro χ hχ
    have h0 : (Multiplicative.toAdd χ) 0 ≠ 0 := by
      intro eq
      apply hχ
      refine Multiplicative.toAdd.injective (Finsupp.ext fun j => ?_)
      rw [Subsingleton.elim j 0]
      exact eq
    have hne := bigJFixed_two_zpow_zpow_ne_one _ 1 h0 one_ne_zero
    rw [zpow_one] at hne
    have h := (IsUnit.mk0 _ (sub_ne_zero.mpr hne)).map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    rw [map_sub, map_one] at h
    rw [hz]
    exact h
  refine ⟨hs,?_⟩
  intro σ hσ χ hχ
  obtain ⟨e,he,hmap⟩ := bigJFixed_weight_embedding σ hσ
  let up := fun v : Fin 1 →₀ ℤ => Finsupp.embDomain
    (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-v)
  have hu : ∀ v, (fun i => up v ⟨i⟩) = fun i => -(v i) := by
    intro v
    funext i
    change Finsupp.embDomain _ _ (Equiv.ulift.symm.toEmbedding i) = _
    rw [Finsupp.embDomain_apply_self, Finsupp.neg_apply]
  let v : Fin 1 →₀ ℤ := -(show Fin 1 →₀ ℤ from Multiplicative.toAdd χ)
  have hv : -e v ≠ 0 := by
    intro eq
    have heq : v = 0 := e.injective ((neg_eq_zero.mp eq).trans he.symm)
    exact hχ (Multiplicative.toAdd.injective (neg_eq_zero.mp heq))
  have ht := hs (Multiplicative.ofAdd (-e v)) (fun hh => hv (congrArg Multiplicative.toAdd hh))
  have hh := bigJFixed_isogeny_monomial z σ (up v) (up (e v)) (hmap v)
  rw [hu,hu] at hh
  have hi : (fun i => -(v i)) = fun i => (Multiplicative.toAdd χ) i := by
    funext i
    simp only [v,Finsupp.neg_apply,neg_neg]
    rfl
  rw [hi] at hh
  rw [← show (fun i => (-e v) i) = (fun i => -(e v i)) from by funext i; rw [Finsupp.neg_apply]] at hh
  erw [hh]
  exact ht

end HodgeAtoms.Stack
