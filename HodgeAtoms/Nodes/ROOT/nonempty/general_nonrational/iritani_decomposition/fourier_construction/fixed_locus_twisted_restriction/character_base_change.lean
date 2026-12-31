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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_torsor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chern_base_change.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.coefficient_map.chern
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

/-- On total homological Chow, rank-one isogeny restriction intertwines capping
with the coordinate character and capping with the precomposed character. -/
theorem bigJFixed_character_base_change
    (b : T ⟶ T) (hb : TauCeti.GroupScheme.IsIsogeny b)
    (X₀ : AffineEquivariantDMStack ℂ 1) (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (hχ : b ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
      (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ)) =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ) :
    let X := X₀.restrictGroup b
    let E := (bigJFixed_total_restriction b hb X₀ X rfl).choose
    let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
    ∀ x, E (equivariantOpCap X₀ (equivariantChowCoefficientMap X₀ g) x) =
      equivariantOpCap X (equivariantChowCoefficientMap X
        (equivariantChowCharacterGenerator (r := 1) χ)) (E x) := by
  intro X E g x
  let u := Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ)
  obtain ⟨c, hc, hmap⟩ := bigJFixed_character_torsor b X₀.stack X₀.action
  have hB := bigJFixed_character_bundle b X₀.stack X₀.action c u χ hχ hmap
  exact bigJFixed_chern_base_change b X₀ c hc _ _ hB _ _
    (congrArg Subtype.val (equivariantChowCoefficientMap_characterGenerator_eq_chernClass X₀ u))
    (congrArg Subtype.val (equivariantChowCoefficientMap_characterGenerator_eq_chernClass
      (X₀.restrictGroup b) χ)) E
    (bigJFixed_total_restriction b hb X₀ (X₀.restrictGroup b) rfl).choose_spec x

end HodgeAtoms
