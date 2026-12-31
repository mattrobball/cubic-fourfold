module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentSheafScheme
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.cotangent_eigenlines
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.dual_lines
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Dual

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open AlgebraicGeometry.ComplexProjectiveSpace
open Opposite
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "evAt[" Y ", " f ", " j "]" =>
  (f).toStableMap.obj.of.obj.ev (j) ≫ Limits.pullback.fst (Y).structureMap (𝟙 Pt)
local notation "Fc[" g ", " j "]" =>
  seidelMasterComponent g ((![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
attribute [local instance high] SubMulAction.mulAction
attribute [local instance] pointVarietyAction

/-- Let `p` be a point of a fixed component of the master space, the weights of whose normal bundle lie
in the set `Wt`. The tangent sheaf of the Seidel variety relative to the base, pulled back along the
constant section over `p`, is a finite sum of line bundles on the projective line of degree `k * w`. The weights are zero or in `Wt`,
and each normal weight occurs with the rank of its normal summand. -/
@[blueprint "HodgeAtoms.seidelConstantSection_vertical"]
theorem seidelConstantSection_vertical (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3)
    (F : SmoothProjectiveComplexVariety) (e : F.over ≅ Fc[g, j].1)
    {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : letI : ModObj (T).X (W[X, I]).over := g.action
      IsNormalWeightDecomposition W[X, I] F (e.hom ≫ Fc[g, j].2) Wt V)
    (e₁ : projectiveLine ℂ ≅ (P₁).left)
    (he₁ : e₁.hom ≫ (P₁).hom = projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ)) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    ∀ (E₀ : SeidelVariety k pointVariety)
      (f : E.variety.over ⟶ E₀.variety.over) [Smooth f.left],
      (∀ v y, Point.map f (E.points (seidelMk k v y)) =
          E₀.points (seidelMk k v pointVarietyPoint)) →
    ∀ (p : ComplexPoint F.over) (c : P₁ ⟶ E.variety.over),
      (∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v (p ≫ e.hom ≫ Fc[g, j].2))) →
    ∀ Tv : FiniteLocallyFreeSheaf E.variety.scheme,
      Nonempty (Tv.dual.obj ≅ Stacks.Smooth.cotangentSheaf f.left) →
      ∃ (N : ℕ) (L : Fin N → InvertibleSheaf (P₁).left) (w : Fin N → ℤ),
        (∀ i, w i = 0 ∨ w i ∈ Wt) ∧
        (∀ a : Wt, Fintype.card {i // w i = a.val} = (V a).rank (genericPoint F.scheme)) ∧
        (∀ i, ((InvertibleSheaf.pullback e₁.hom).obj (L i)).eulerDegree ℂ = k * w i) ∧
        Nonempty ((Scheme.Modules.pullback c.left).obj Tv.obj ≅ Limits.biproduct fun i => (L i).obj) := by
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  intro E E₀ f hf hfp p c hc Tv hTv
  let i : F.over ⟶ (W[X,I]).over := e.hom ≫ Fc[g,j].2
  have hi : IsClosedImmersion (Fc[g,j].2).left :=
    (seidelMasterComponent_properties g _ (by fin_cases j <;> decide)).1
  have : IsClosedImmersion i.left := by
    change IsClosedImmersion (e.hom.left ≫ Fc[g,j].2.left)
    infer_instance
  let : ModObj (T).X (W[X,I]).over := g.action
  have ha : ∀ (s : ℂˣ) (z : ComplexPoint (W[X,I]).over),
      Point.map ((SemiCartesianMonoidalCategory.toUnit (W[X,I]).over ≫
        ClosedPointAction.pointsEquiv.symm s) • (𝟙 (W[X,I]).over)) z = s • z := by
    intro s z
    change z ≫ ((_ ≫ ClosedPointAction.pointsEquiv.symm s) • (𝟙 (W[X,I]).over)) = _
    rw [ModObj.comp_smul, Category.comp_id, ← Category.assoc,
      show z ≫ SemiCartesianMonoidalCategory.toUnit (W[X,I]).over = 𝟙 _ from
        Subsingleton.elim _ _, Category.id_comp]
    rfl
  have hc' : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
      E.points (seidelMk k v (p ≫ i)) := hc
  obtain ⟨J,inst,w,L,hw,hn,hl,⟨h⟩⟩ := seidelCotangentEigenlines hk ha F i hWt V hV p
    E E₀ f hfp c hc' e₁ he₁
  obtain ⟨t⟩ := hTv
  obtain ⟨d⟩ := seidelDualLines c.left Tv L
    ((Scheme.Modules.pullback c.left).mapIso
      (t ≪≫ (Stacks.AlgebraicGeometry.Scheme.Hom.cotangentSheafIso f.left).symm) ≪≫ h)
  let q := Fintype.equivFin J
  refine ⟨Fintype.card J,fun a => (L (q.symm a)).dual,fun a => w (q.symm a),
    fun a => hw _,?_,?_,⟨d ≪≫ Limits.biproduct.whiskerEquiv q ?_⟩⟩
  · intro a
    exact (Fintype.card_congr (q.symm.subtypeEquiv (p := fun b => w (q.symm b) = a.val)
      (q := fun b => w b = a.val) (fun _ => Iff.rfl))).trans (hn a)
  · intro a
    rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, projectiveLine.eulerDegree_inv,
      LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk, hl, neg_neg]
  · intro a
    simp only [Equiv.symm_apply_apply]
    exact Iso.refl _

end HodgeAtoms
