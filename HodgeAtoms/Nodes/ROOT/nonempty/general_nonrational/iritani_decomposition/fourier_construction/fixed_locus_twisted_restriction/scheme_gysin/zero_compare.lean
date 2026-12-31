module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DimensionClassCodimension
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinFunctoriality
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.principalCartierChowIntersection_existsUnique

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_gysin.principal_cap
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.ExteriorProductIntersection
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.IteratedCap
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.chow_retraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.flat_pullback_tauCeti
public section

open CategoryTheory AlgebraicGeometry
open Stacks.WeilCohomology
open HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ

open Stack TauCeti.AlgebraicGeometry

open Stacks.Chow

/-- On the scheme zero fibre, the degree-adjusted flat pullback of the centre cap
and the Cartier intersection of the total cap correspond under the Chow comparison. -/
theorem bigJFixed_zero_compare (X X' : Over S)
    [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ S)]
    [AlgebraicGeometry.IsIntegral X'.left] [IsLocallyNoetherian X'.left] [IsProjective X'.hom]
    [LocallyOfFiniteType (X'.left ↘ S)]
    (m m' : ℕ) [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension m' X'.hom]
    [Smooth X.hom] [Smooth X'.hom] (f : X ⟶ X') [LocallyOfFiniteType f.left]
    (c k k' : ℕ) (h : 2 * c + 2 * k = 2 * m) (h' : 2 * c + 2 * k' = 2 * m')
    (d : ℕ) (hd : m + d = m')
    (α : chowCohomologyComponent C₀ G₀ X'.hom c)
    (T : Over S) [IsLocallyNoetherian T.left] [LocallyOfFiniteType T.hom]
    (u : T ⟶ X') [LocallyOfFiniteType u.left]
    (hdim : schemeDeltaDimension C₀ T.hom ≤ (((m' : ℤ) + 1 : ℤ) : EInt))
    (g : Γ(T.left, ⊤)) :
    let L := Stacks.AlgebraicGeometry.Scheme.unitModule T.left
    let I := Stacks.Divisors.zeroScheme T.left L g
    letI : IsLocallyNoetherian I.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ T.hom)
    letI : I.subscheme.Over S := ⟨I.subschemeι ≫ T.hom⟩
    letI : LocallyOfFiniteType (I.subscheme ↘ S) :=
      inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ T.hom))
    let a := (tauCeti_chowEquiv X.hom k).symm
            (Stacks.Chow.chowGroupDegreeEquiv C₀ X.hom
        (show (m : ℤ) - c = k by omega)
        (Stacks.Chow.chowCohomologyCapFundamentalClass C₀ G₀ X.hom m c
          (Stacks.Chow.chowCohomologyRestrictionOfEq C₀ X.hom X'.hom (Over.w f) G₀
            (Stacks.Chow.gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) c α)))
    let b := (tauCeti_chowEquiv T.hom (k' + 1)).symm
      (Stacks.Chow.chowGroupDegreeEquiv C₀ T.hom (show (m' : ℤ) + 1 - c = k' + 1 by omega)
        (Stacks.Chow.chowCohomologyCapFundamentalClass C₀ G₀ T.hom ((m' : ℤ) + 1) c
          (Stacks.Chow.chowCohomologyRestrictionOfEq C₀ T.hom X'.hom (Over.w u) G₀
            (Stacks.Chow.gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) c α)))
    ∀ (_ : Stacks.Divisors.IsEffectiveCartierDivisor I)
      (v : I.subscheme ⟶ X.left) [LocallyOfFiniteType v] [Flat v]
      [PureRelativeDimension (0 + d + 0) v] (hw : v ≫ X.hom = I.subschemeι ≫ T.hom)
      (_ : v ≫ f.left = I.subschemeι ≫ u.left),
    letI : v.IsOver S := ⟨hw⟩
    tauCeti_chowEquiv (I.subschemeι ≫ T.hom) k'
      ((show (k : ℤ) + ((0 + d + 0 : ℕ) : ℤ) = k' by omega) ▸
        HodgeAtoms.Chow.ChowGroup.flatPullback ℂ v (0 + d + 0) a) =
      gysinChowOfInvertible C₀ T.hom k' L g (tauCeti_chowEquiv T.hom (k' + 1) b) := by
  intro L I
  let _ : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ T.hom)
  let _ : I.subscheme.Over S := ⟨I.subschemeι ≫ T.hom⟩
  let _ : LocallyOfFiniteType (I.subscheme ↘ S) :=
    inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ T.hom))
  intro a b hreg v hft hflat hr hw hv
  let _ : v.IsOver S := ⟨hw⟩
  have htc := tauCeti_chowEquiv_flatPullback (k := ℂ) v (0+d+0) k a
  have hdimX := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension m X.hom
  have hdimV := stacksRelativeDimension_of_pureRelativeDimension v (0+d+0)
  have hcap := flatPullbackChow_chowCohomologyCapFundamentalClass' (k := ℂ)
    X.hom (I.subschemeι ≫ T.hom) v hw hdimV hdimX c
    (chowCohomologyRestrictionOfEq C₀ X.hom X'.hom (Over.w f) G₀
      (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) c α)
  have hc := bigJFixed_principal_cap T.hom X'.hom u.left (Over.w u) m' c k'
    (by omega) α g hdim hreg
  dsimp only [b]
  rw [AddEquiv.apply_symm_apply, HodgeAtoms.Chow.tauCeti_chowEquiv_cast]
  apply eq_of_heq
  refine (chowGroupCast_heq C₀ _ _ _).trans ((heq_of_eq htc).trans ?_)
  have hx := (tauCeti_chowEquiv X.hom k).apply_symm_apply
    (chowGroupDegreeEquiv C₀ X.hom (show (m : ℤ) - c = k by omega)
      (chowCohomologyCapFundamentalClass C₀ G₀ X.hom m c
        (chowCohomologyRestrictionOfEq C₀ X.hom X'.hom (Over.w f) G₀
          (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) c α)))
  refine (flatPullbackChow_heq_of_heq (C := C₀) (I.subschemeι ≫ T.hom) X.hom v hw _
    hdimV (show (k : ℤ) = m - (c : ℤ) by omega) _ (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
    ((heq_of_eq hx).trans (chowGroupDegreeEquiv_heq C₀ _ _ _))).trans (hcap.trans ?_)
  refine (chowCohomologyCapFundamentalClass_heq_of_eq _ (show ((0+d+0+m : ℕ) : ℤ) = m' by omega) _ _).trans ?_
  refine HEq.trans ?_ hc
  apply heq_of_eq
  congr 1
  rw [chowCohomologyRestrictionOfEq_restrictionOfEq (C := C₀) X'.hom X.hom _
    f.left v (Over.w f) hw (by rw [Category.assoc, Over.w, hw])]
  exact chowCohomologyRestrictionOfEq_congr _ _ hv _ _ _ _

end HodgeAtoms
