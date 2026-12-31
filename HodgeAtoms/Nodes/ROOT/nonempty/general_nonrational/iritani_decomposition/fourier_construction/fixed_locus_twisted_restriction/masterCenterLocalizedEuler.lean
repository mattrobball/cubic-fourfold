module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterCenterLocalizedEuler_proof

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- For a smooth integral centre Z of codimension r at least two in a smooth projective complex variety X, the equivariant Euler class of N(Z/X) of weight −1 plus the trivial line of weight 1 localizes to the product of the negative and positive master centre Chern factors at zero. -/
theorem masterCenterLocalizedEuler :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
      [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
      (r : ℕ) (hr : 2 ≤ r)
      (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
        (m : ℕ∞) = Order.coheight z ∧
        ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)),
      let centre := masterCenterNormalData X I r hr hcodim
      let Z : SmoothProjectiveComplexVariety := centre.1
      let VZ : ({-1, 1} : Finset ℤ) → FiniteLocallyFreeSheaf Z.scheme := fun α =>
        if α.1 = -1 then centre.2.2.2.2.2.2.1.1 else FiniteLocallyFreeSheaf.free Z.scheme PUnit
      IsLocalizedLaurentClass (ComplexPoint Z[X.over, I])
          (equivariantEulerClass Z (by decide) VZ)
          (masterNormalFactorZNeg (ComplexPoint Z[X.over, I]) r
            (centerNormalChernClass X I r hcodim) 0 * masterNormalFactorZPos X.over I 0) := by
  exact masterCenterLocalizedEuler_proof

end HodgeAtoms
