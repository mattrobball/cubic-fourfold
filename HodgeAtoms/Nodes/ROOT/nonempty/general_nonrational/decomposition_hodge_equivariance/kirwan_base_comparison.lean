module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.kirwan_base_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.euler_betti_naturality

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The base Kirwan column corresponds to the complexified rational base summand. -/
theorem finiteSliceKirwanClasses_inl_eq_embedX
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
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
    (q : ℕ) (a : ιX q) :
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    letI : IsProjective X.over.hom := X.projective
    let dec := blowupDecompositionMap X.over.hom n r I hr hrn
    let decX := dec ∘ₗ LinearMap.inl ℚ _ _
    (eulerBettiComparison Xt).symm ((complexBettiToTauCeti (TopCat.of (ComplexPoint Xt.over))).symm
      (finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ (.inl ⟨q, a⟩))) =
      decX.baseChange ℂ ((eulerBettiComparison X).symm
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
          (DirectSum.of _ q (bX q a)))) := by
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let : IsProjective X.over.hom := X.projective
  let φ : Xt.over ⟶ X.over := Over.homMk I.blowUpπ rfl
  let f := TopCat.ofHom (Point.continuousMap φ)
  let v := (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
    (DirectSum.of _ q (bX q a))
  have hn := complexBettiToTauCeti_eulerBettiComparison_baseChange_naturality X Xt f
    ((eulerBettiComparison X).symm v)
  rw [LinearEquiv.apply_symm_apply] at hn
  unfold v at hn
  rw [LinearEquiv.apply_symm_apply, DirectSum.lmap_of] at hn
  have hd := blowupDecompositionMapComponents_fst_eq_lmap X.over.hom n r I hr hrn
  rw [blowupDecompositionMapComponents_fst] at hd
  dsimp only
  rw [hd]
  apply (eulerBettiComparison Xt).symm_apply_eq.mpr
  apply (complexBettiToTauCeti (TopCat.of (ComplexPoint Xt.over))).symm_apply_eq.mpr
  exact (finiteSliceKirwanClasses_inl_kirwan X I r hr codimension g h bX bZ
    hUnitX hUnitZ q a).trans hn.symm

end HodgeAtoms
