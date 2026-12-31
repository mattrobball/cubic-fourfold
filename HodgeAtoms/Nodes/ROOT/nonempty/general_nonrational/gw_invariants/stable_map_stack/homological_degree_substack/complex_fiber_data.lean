module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.polynomial_basechange_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data_public.complexFiberComponents
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
import TauCeti.CategoryTheory.Sites.Preadditive

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)



end HodgeAtoms

end

/-! The fiber curve, its normalization along generic points, and existence of explicit
projective-line parametrizations of its components. Definition bodies below are not exposed:
other files use the stated lemmas. -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)








/-- Explicit projective-line parametrizations of the fiber components exist. -/
theorem complexFiberParametrization_nonempty (Y : Over B) {S : Over B} (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom S.hom n) (s : ComplexPoint S) :
    Nonempty (ComplexFiberParametrization Y n ξ s) := by
  let π := ξ.of.obj.curve.toBase
  let s₀ : B ⟶ S.left := s.left
  let D := pullback π s₀
  let ρ : D ⟶ B := pullback.snd π s₀
  have : PrestableFamily π := ξ.of.obj.curve.prestableFamily
  have : PrestableFamily ρ := inferInstanceAs (PrestableFamily (pullback.snd π s₀))
  have : IsProper ρ := inferInstance
  letI : D.Over B := ⟨ρ⟩
  have : IsProper (D ↘ B) := by
    change IsProper ρ
    infer_instance
  have : Subsingleton B := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have : Nonempty B := inferInstanceAs (Nonempty (PrimeSpectrum ℂ))
  have : ConnectedSpace D := GeometricallyConnected.connectedSpace_of_subsingleton (f := ρ)
  have : Nonempty D := inferInstance
  have hn := prestableFamily_geometricFiber_nodal π ℂ s₀
  have : IsReduced D := hn.1
  have hPure : TauCeti.IsPureDimensional 1 D := TauCeti.isPureDimensional_iff.mpr hn.2.1
  have hpa : arithmeticGenus ℂ D (pure_dimension_one_bound D hPure) = 0 :=
    (arithmetic_genus_formula ℂ D hPure).2.2.mpr (ξ.of.property ℂ s₀)
  let q : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ⟶ ℙ(Fin 2; B) :=
    pullback.lift (Proj.projToSpec (Fin 2) ℂ) (Proj.projMap (Fin 2) (ULift.{0} ℤ) ℂ)
      (by apply terminal.hom_ext)
  have : IsIso q := polynomialProjectiveLineBaseChange_isIso
  have hq : q ≫ ProjectiveSpace.toBase (Fin 2) B = Proj.projToSpec (Fin 2) ℂ :=
    pullback.lift_fst _ _ _
  have hLines := (genus_zero_normalization ℂ D hPure
    (fun q hq => (nodalPoint_alternatives_iff ℂ D hPure q hq).mpr (by
      dsimp only
      rw [nonempty_algEquiv_completedNodeAlgebra_zero_iff]
      exact hn.2.2 q hq))
    hpa).2.2.2.1
  choose Z hZ hrest using hLines
  choose e he using fun v => (hrest v).2.2.2.2.2.2
  refine ⟨{ component := Z
            component_mem := hZ
            closure_image := fun v => (hrest v).1
            iso := fun v => (asIso q).symm ≪≫ (e v).symm
            iso_over := fun v => ?_ }⟩
  have he' := (congrArg ((e v).hom ≫ ·) (Proj.toSpecCoeff_def _).symm).trans (he v)
  rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, asIso_inv, Category.assoc]
  calc
    _ = inv q ≫ (e v).inv ≫ (e v).hom ≫ Proj.projToSpec (Fin 2) ℂ :=
      congrArg (fun a => inv q ≫ (e v).inv ≫ a) he'.symm
    _ = inv q ≫ Proj.projToSpec (Fin 2) ℂ :=
      congrArg (fun a => inv q ≫ a) ((e v).inv_hom_id_assoc _)
    _ = inv q ≫ q ≫ ProjectiveSpace.toBase (Fin 2) B := congrArg (fun a => inv q ≫ a) hq.symm
    _ = ProjectiveSpace.toBase (Fin 2) B := IsIso.inv_hom_id_assoc q _

end HodgeAtoms
