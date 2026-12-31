module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.AlgebraicGeometry.FormalScheme.FormalSpectrumFpqcSheaf
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.AffineBaseChange
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor
import StacksFrontier.AlgebraicGeometry.Smooth.CotangentRestrictNatural
import Oka.RingTheory.MvPolynomial.HomogeneousLocalization

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MvPolynomial
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
local notation "V[" XX "," AA "]" => pullback ((AA).1.ι ≫ (XX).hom) ((D0).ι ≫ (PL).hom)
local notation "inclV[" XX "," AA "]" => (pullback.lift
  (pullback.fst ((AA).1.ι ≫ (XX).hom) ((D0).ι ≫ (PL).hom) ≫ (AA).1.ι)
  (pullback.snd ((AA).1.ι ≫ (XX).hom) ((D0).ι ≫ (PL).hom) ≫ (D0).ι)
  (by simp only [Category.assoc, pullback.condition]; exact (Category.assoc _ _ _).symm) :
  V[XX,AA] ⟶ (XX ⊗ PL).left)
local notation "UA[" XX "," AA "]" =>
  (pullback.fst (XX).hom (PL).hom) ⁻¹ᵁ (AA).1 ⊓ (pullback.snd (XX).hom (PL).hom) ⁻¹ᵁ D0

theorem aeval_exists_const_add_mul {B : Type*} [CommRing B] [Algebra ℂ B] (s : B)
    (p : Polynomial ℂ) : ∃ (c : ℂ) (b : B), Polynomial.aeval s p = algebraMap ℂ B c + s * b := by
  refine ⟨p.coeff 0, Polynomial.aeval s p.divX, ?_⟩
  conv_lhs => rw [← Polynomial.divX_mul_X_add p]
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  ring

theorem plChart_exists_const_add_s0_mul (d : Γ((PL).left, D0)) :
    ∃ (c : ℂ) (d' : Γ((PL).left, D0)),
      d = @algebraMap ℂ Γ((PL).left, D0) _ _ prodChartAlgebraD0 c + plChartS0 * d' := by
  obtain ⟨p, hp⟩ := plChartS0_aeval_surjective d
  obtain ⟨c, b, h⟩ := @aeval_exists_const_add_mul _ _ plChartAlgebra plChartS0 p
  refine ⟨c, b, ?_⟩
  rw [← prodChartAlgebraMapEq]
  exact hp.trans h

theorem tensor_exists_tmul_one_add (X : Over S) (A : X.left.affineOpens)
    (t : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)) :
    ∃ (a : Γ(X.left, A.1)) (t' : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)),
      t = a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)) + ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0) * t' := by
  induction t using TensorProduct.inductionOn with
  | tmul a d =>
      obtain ⟨c, d', hd⟩ := plChart_exists_const_add_s0_mul d
      refine ⟨c • a, a ⊗ₜ[ℂ] d', ?_⟩
      rw [hd, TensorProduct.tmul_add, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add x y hx hy =>
      obtain ⟨a, u, rfl⟩ := hx
      obtain ⟨b, v, rfl⟩ := hy
      refine ⟨a + b, u + v, ?_⟩
      rw [TensorProduct.add_tmul, mul_add]
      abel

theorem ker_eq_span_s0 (X : Over S) (A : X.left.affineOpens)
    (E : (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)) →+* Γ(X.left, A.1))
    (hE1 : ∀ a, E (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) = a)
    (hEs : E ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0) = 0) :
    RingHom.ker E = Ideal.span {(1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0} := by
  apply le_antisymm
  · intro t ht
    obtain ⟨a, t', rfl⟩ := tensor_exists_tmul_one_add X A t
    rw [RingHom.mem_ker, map_add, map_mul, hE1, hEs, zero_mul, add_zero] at ht
    rw [ht, TensorProduct.zero_tmul, zero_add]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hEs

end HodgeAtoms
