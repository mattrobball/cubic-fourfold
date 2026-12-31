module

public import HodgeAtoms.Nodes.def.iritani.finite_slice_kirwan_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.kirwan_base_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.unit_column
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" => Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)

/-- The lifted matrix fixes the coordinates of the blowup unit whenever it fixes
the column indexed by the base unit. -/
theorem finiteSliceKirwanClasses_mulVec_unit
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    [Fintype (Idx(ιX,ιZ,r))] [DecidableEq (Idx(ιX,ιZ,r))]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hbasis : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ i)
    (U : Matrix (Idx(ιX,ιZ,r)) (Idx(ιX,ιZ,r)) ℂ)
    (hU : ∀ a, bX 0 a = unitClass (TopCat.of (ComplexPoint X.over)) →
      ∀ i, U i (.inl ⟨0,a⟩) = if i = .inl ⟨0,a⟩ then 1 else 0)
    {R : Type*} [Semiring R] (f : ℂ → R) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    (U.map f).mulVec (fun i => f (bXt.repr 1 i)) = fun i => f (bXt.repr 1 i) := by
  obtain ⟨a, ha⟩ := hUnitX
  refine mulVec_lift_repr_of_fixed_column bXt (.inl ⟨0,a⟩) 1 ?_ U
    (hU a (ha.trans (TopCat.singularCohomologyZeroOne_def _))) f hf0 hf1
  rw [hbasis]
  have hbase := finiteSliceKirwanClasses_inl_kirwan X I r hr codimension g h bX bZ
    ⟨a, ha⟩ hUnitZ 0 a
  rw [ha] at hbase
  refine hbase.trans ?_
  let φ : Bl[X.over,I] ⟶ X.over := Over.homMk I.blowUpπ rfl
  have hp := TauCeti.singularCohomologyMap_singularCohomologyZeroOne
    (k := ℂ) (TopCat.ofHom (Point.continuousMap φ))
  exact (congrArg (DirectSum.of (fun d => Hℂ (TopCat.of (ComplexPoint Bl[X.over,I])) d) 0)
    hp).trans (one_ordinaryCohomologyRing _).symm

end HodgeAtoms
