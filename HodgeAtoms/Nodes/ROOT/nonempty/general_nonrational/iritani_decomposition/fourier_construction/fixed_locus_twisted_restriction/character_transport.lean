module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
import HodgeAtoms.Nodes.«def».chow.virtual_localization.generic_cocharacter_coefficient_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_base_change
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

/-- The coordinate is a rational multiple of the normalized character. -/
theorem bigJFixed_character_scale
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (u : ℂˣ) :
    let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
    let h := equivariantChowCharacterGenerator (r := 1) χ
    coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) h) = LaurentPolynomial.T 1 →
    coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) g) =
      (u : ℂ) • LaurentPolynomial.T 1 →
    ∃ a : ℚ, (a : ℂ) = u ∧ g = a • h := by
  intro g h hc hu
  let j : ULift.{0} (Fin 1) := ⟨0⟩
  let d := (χ j : ℚ)
  have he : h = d • g := by
    have hx : χ = Finsupp.single j (χ j) := by
      apply Finsupp.ext
      intro i
      rw [Subsingleton.elim i j, Finsupp.single_eq_same]
    unfold h g
    conv_lhs => rw [hx]
    refine (characterGenerator_eq_sum (r := 1) (Finsupp.single j (χ j))).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => d • z)
      (characterGenerator_eq_sum (r := 1) (Finsupp.single j 1))).symm
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Int.cast_one, one_smul]
  have ht := (LaurentPolynomial.isUnit_T (R := ℂ) 1).ne_zero
  have hd : d ≠ 0 := by
    intro hz
    rw [he, hz, zero_smul, map_zero, map_zero] at hc
    exact ht hc.symm
  have hg : g = d⁻¹ • h := by rw [he, inv_smul_smul₀ hd]
  refine ⟨d⁻¹, ?_, hg⟩
  apply smul_left_injective ℂ ht
  rw [hg, map_rat_smul, map_rat_smul, hc] at hu
  exact (Rat.cast_smul_eq_qsmul ℂ _ _).trans hu

/-- Transport a power through an additive equivalence when the endomorphisms
correspond after multiplication by a rational factor. -/
theorem bigJFixed_transport_power {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℚ V] [Module ℚ W] (E : V ≃+ W) (f : Module.End ℚ V) (g h : Module.End ℚ W)
    (a : ℚ) (hs : ∀ x, E (f x) = h (E x)) (hg : g = a • h) (m : ℕ) (x : W) :
    E.symm ((g ^ m) x) = a ^ m • ((f ^ m) (E.symm x)) := by
  have ht : Function.Semiconj E f h := hs
  apply E.injective
  rw [E.apply_symm_apply, map_rat_smul, hg, smul_pow, LinearMap.smul_apply,
    Module.End.pow_apply, Module.End.pow_apply, ht.iterate_right m (E.symm x), E.apply_symm_apply]

/-- Change the torus on a coordinate cap before applying any stage test. -/
theorem bigJFixed_character_transport
    (b : T ⟶ T) (hb : TauCeti.GroupScheme.IsIsogeny b)
    (X₀ X : AffineEquivariantDMStack ℂ 1) (hres : X₀.restrictGroup b = X)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (u : ℂˣ) (m : ℕ) :
    let E := (bigJFixed_total_restriction b hb X₀ X hres).choose
    let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
    b ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
      (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ)) =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
    coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
      (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 →
    coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) g) =
      (u : ℂ) • LaurentPolynomial.T 1 →
    ∃ a : ℚ, (a : ℂ) = u ∧ ∀ x : equivariantChowTotalModule X,
      E.symm ((equivariantOpCap X (equivariantChowCoefficientMap X g) ^ m) x) =
        a ^ m • ((equivariantOpCap X₀ (equivariantChowCoefficientMap X₀ g) ^ m) (E.symm x)) := by
  subst X
  intro E g hχ hc hu
  obtain ⟨a,ha,hg⟩ := bigJFixed_character_scale coeff χ u hc hu
  refine ⟨a,ha,bigJFixed_transport_power E _ _ _ a
    (bigJFixed_character_base_change b hb X₀ χ hχ) ?_ m⟩
  change g = a • equivariantChowCharacterGenerator (r := 1) χ at hg
  rw [hg, map_smul, map_smul]

end HodgeAtoms
