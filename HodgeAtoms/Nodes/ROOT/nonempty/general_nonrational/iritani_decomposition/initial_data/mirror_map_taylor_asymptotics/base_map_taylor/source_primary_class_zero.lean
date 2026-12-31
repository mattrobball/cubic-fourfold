module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.exponent_cone
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.class_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.source_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.source_class_zero

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- The primary factor of the source chart at exponent zero is the base Kirwan image of `λ^n b_i` at
the monomial `(i, n)` and vanishes at every other monomial. -/
@[blueprint "master_fourier_source_primary_class_zero"]
theorem masterFourierSource_primary_class_zero
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ))
    (hUnitZ : ∃ i, bZ 0 i =
      (TopCat.of (ComplexPoint Z[X.over,I])).singularCohomologyZeroOne (k := ℂ)) {N : ℕ}
    (frame : MasterEquivariantFrame X I g N) (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one
      frame.degree P) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    let A := Polynomial ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let κ : H →ₗ[ℂ] OrdinaryCohomologyRing (ComplexPoint X.over) ℂ :=
      DirectSum.toModule ℂ ℕ _ fun d => (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom
    (∀ c : Fin N ×ₗ ℕ, P.source.primary 0 (Finsupp.single c 1) =
      κ (((Polynomial.X : A) ^ (ofLex c).2) • frame.basis (ofLex c).1)) ∧
    ∀ m, (∀ c, m ≠ Finsupp.single c 1) → P.source.primary 0 m = 0 := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  dsimp only
  obtain ⟨ampleW⟩ := (masterBlowup_exists_ample X.over I).2
  have h00 := (geometricFourierUnitFactorization_primary_zero X I r hr codimension g ampleW N frame.basis
    one frame.degree frame.homogeneous P hP).1
  obtain ⟨f, bx, bt, cz, hf, hImg, hVal, -⟩ := geometricFourierUnitFactorization_images X I r hr
    codimension g N frame.basis one frame.degree P hP
  obtain ⟨hnn, h1, h2⟩ := masterFourierImages_source_class_zero X I r hr codimension g h bX bZ hUnitX
    hUnitZ N frame.basis one frame.degree hOne frame.homogeneous f bx bt cz hf hImg
  have hex : ∀ d, (masterFourierNovikovExponents X I r hr codimension g).1 d =
      (d.val, (0 : Fin 3 → ℤ)) :=
    masterFourierNovikovExponents_fst_apply X I r hr codimension g
  have key := fun m => (ordinaryFourierSolution_class_zero X _ _ _ _ _ bx hVal
    (equivariantCurveLattice ℂ X.over I r hr codimension
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2.1.2.1
    (masterSourceCone_add_eq_zero X I r hr codimension g ampleW)
    (fourierInputExponentX_mem X I r hr codimension g)
    (fun d hd => Subtype.ext (congrArg Prod.fst ((hex d).symm.trans hd)))
    ((hex 0).trans rfl) rfl P.source.support h00 hnn m).2
  refine ⟨fun c => (key _).trans (h1 c), fun m hm => ?_⟩
  by_cases h0 : m = 0
  · rw [h0]
    exact h00
  · exact (key m).trans (h2 m h0 hm)

end HodgeAtoms
