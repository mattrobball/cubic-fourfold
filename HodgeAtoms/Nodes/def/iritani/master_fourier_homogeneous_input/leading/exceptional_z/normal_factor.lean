module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactors_central_and_isUnit
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterNormalChernClasses_exists_unique
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.chern
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_exponent
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_normal_chern_identification.complex_classes

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry BigOperators TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- The weight factor of the centre with shift one is `λ + z`. -/
@[blueprint "master_center_weight_factor_one"]
theorem masterNormalFactors_zPos_one
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ G : Grp (Over S), ModObj G.X Pline}
    (g : degenerationGeometry X I model) :
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    ((masterNormalFactors_central_and_isUnit X I r hr hcodim g 1).2.2.1.choose_spec.unit :
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ)).1 =
      localizedLambda (ComplexPoint Z[X,I]) + localizedZ (ComplexPoint Z[X,I]) := by
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  refine (congrArg Subtype.val
    (masterNormalFactors_central_and_isUnit X I r hr hcodim g 1).2.2.1.choose_spec.unit_spec).trans ?_
  refine (masterNormalFactorZPos_def X I 1).trans ?_
  rw [Int.cast_one, one_smul]

/-- The normal factor of the centre with shift zero is `∑ c_a (-λ)^(r - a)`, where the `c_a` are the
classes given by the projective bundle relation on the exceptional divisor. -/
@[blueprint "master_center_normal_factor_zero"]
theorem masterNormalFactors_zNeg_zero
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ G : Grp (Over S), ModObj G.X Pline}
    (g : degenerationGeometry X I model) :
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    ((masterNormalFactors_central_and_isUnit X I r hr hcodim g 0).2.1.choose_spec.unit :
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ)).1 =
      ∑ a : Fin (r + 1), trivialActionLocalizedHom (ComplexPoint Z[X,I]) (fun _ _ => rfl)
          (1 ⊗ₜ[ℂ] (masterNormalChernClasses_exists_unique X I r hr hcodim g).exists.choose a) *
        (-(localizedLambda (ComplexPoint Z[X,I]))) ^ (r - a.val) := by
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  let V : SmoothProjectiveComplexVariety := {
    scheme := X.left
    structureMap := X.hom
    isIntegral := inferInstance
    smooth := inferInstance
    projective := inferInstance }
  haveI : Smooth (I.subschemeι ≫ V.over.hom) := inferInstanceAs (Smooth (I.subschemeι ≫ X.hom))
  have hdim : TopologicalSpace.dim X.left = TopologicalSpace.dim I.subscheme + r :=
    dimSubAdd V I r hr hcodim
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.hom
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.left - r) (I.subschemeι ≫ X.hom) := by
    have h := SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
    rwa [show TopologicalSpace.dim I.subscheme = TopologicalSpace.dim X.left - r by omega] at h
  obtain ⟨E, ⟨e⟩, hE⟩ := masterNormalChernClasses_eq_algebraic X I r hr hcodim
    (TopologicalSpace.dim X.left) (by omega) g
  obtain ⟨a⟩ := exists_topologicalVectorBundleOnPointsAtlas Z[X,I] r E
  have h := masterNormalChernClass_normalSpace_eq_algebraic X I r hr hcodim E e a ℂ
  refine (congrArg Subtype.val
    (masterNormalFactors_central_and_isUnit X I r hr hcodim g 0).2.1.choose_spec.unit_spec).trans ?_
  refine (congrArg (fun ch : Fin (Module.finrank ℂ (Fin r → ℂ) + 1) →
      OrdinaryCohomologyRing (ComplexPoint Z[X,I]) ℂ =>
    masterNormalFactorZNeg (ComplexPoint Z[X,I]) r
      (fun i => ch (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) 0) h).trans ?_
  refine (embedOrdinaryToLocalized_spec.2.1 (ComplexPoint Z[X,I]) r _ 0).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_zero, zero_smul, add_zero]
  refine congrArg (fun y => y * (-(localizedLambda (ComplexPoint Z[X,I]))) ^ (r - i.val)) ?_
  refine (embedOrdinaryToLocalized_spec.1 (ComplexPoint Z[X,I]) _).trans ?_
  exact congrArg (fun y => trivialActionLocalizedHom (ComplexPoint Z[X,I]) (fun _ _ => rfl)
    (1 ⊗ₜ[ℂ] y)) (hE i).symm

end HodgeAtoms
