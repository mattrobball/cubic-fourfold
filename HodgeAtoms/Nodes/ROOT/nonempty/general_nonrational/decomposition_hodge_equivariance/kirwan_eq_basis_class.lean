module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_nonempty_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.kirwan_base_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.kirwan_center_comparison
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import HodgeConjecture.Mathlib.Topology.KrullDimension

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
local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)

/-- Inverse Betti comparison takes every finite-slice Kirwan column to the corresponding
basis class of the complexified rational blowup decomposition. -/
theorem finiteSliceKirwanClasses_eq_birkhoffBasisClass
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
    (i : Idx(ιX,ιZ,r)) :
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let K := Idx(ιX,ιZ,r)
    let cn := masterCenterNormalData X I r hr codimension
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
    let dec := blowupDecompositionMap X.over.hom n r I hr hrn
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let decX := dec ∘ₗ LinearMap.inl ℚ _ _
    let embedX (v : HX) :=
      decX.baseChange ℂ ((eulerBettiComparison X).symm
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm v))
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let TC := TopCat.of (ComplexPoint cn.1.over)
    let TZ := TopCat.of (ComplexPoint YZ)
    let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
    let VZ := ⨁ d : ℕ, (Cohomology ℚ TZ d : Type)
    let isoZ : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
    let pullZ : VC →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
    let decZ (l : Fin (r - 1)) :=
      dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l ∘ₗ pullZ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let embedZ (l : Fin (r - 1)) (v : HC) :=
      (decZ l).baseChange ℂ ((eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm v))
    let basisClass : K → ℂ ⊗[ℚ] VB := Sum.elim
      (fun i => embedX (DirectSum.of _ i.1 (bX i.1 i.2)))
      (fun i => embedZ i.2.1 (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of _ i.1 (bZ i.1 i.2.2))))
    (eulerBettiComparison Xt).symm ((complexBettiToTauCeti (TopCat.of (ComplexPoint Xt.over))).symm
      (finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ i)) =
      basisClass i := by
  rcases i with ⟨q, a⟩ | ⟨q, l, a⟩
  · exact finiteSliceKirwanClasses_inl_eq_embedX X I n r hr hrn codimension g h bX bZ
      hUnitX hUnitZ q a
  let : AlgebraicGeometry.IsIntegral X.scheme := X.isIntegral
  let : IsProjective X.structureMap := X.projective
  let : SmoothOfRelativeDimension n X.structureMap := by
    change SmoothOfRelativeDimension n X.over.hom
    infer_instance
  let : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.structureMap) := by
    change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
    infer_instance
  let : IrreducibleSpace X.scheme :=
    ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced X.scheme).mp X.isIntegral).1
  let : IrreducibleSpace I.subscheme :=
    ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced I.subscheme).mp inferInstance).1
  have hx : topologicalKrullDim X.scheme = (n : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_krullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := X.structureMap) (d := n)
  have hz : topologicalKrullDim I.subscheme = ((n - r : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_krullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex
      (f := I.subschemeι ≫ X.structureMap) (d := n - r)
  have hne : I ≠ ⊥ := by
    intro he
    let : IsIso I.subschemeι := by rw [he]; infer_instance
    have dim : topologicalKrullDim I.subscheme = topologicalKrullDim X.scheme :=
      IsHomeomorph.topologicalKrullDim_eq _ (TopCat.homeoOfIso (asIso I.subschemeι.base)).isHomeomorph
    rw [hz, hx] at dim
    have : n - r = n := by exact_mod_cast dim
    omega
  let : FiniteType X.structureMap :=
    { toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
  let : AlgebraicGeometry.IsIntegral I.exceptionalDivisor.subscheme :=
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_nonempty_integral
      X n r hx I hz hr hrn hne).2
  let : AlgebraicGeometry.IsIntegral I.blowUp :=
    (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.2.2.2.1
  have uniqueDim {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
      (f : Y ⟶ Spec (CommRingCat.of ℂ)) {u v : ℕ}
      (hu : SmoothOfRelativeDimension u f) (hv : SmoothOfRelativeDimension v f) : u = v := by
    have e := (SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := f) (d := u)).symm.trans
      (SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := f) (d := v))
    exact_mod_cast e
  have hB : h.ordinaryAmbientDimension = n :=
    uniqueDim (I.blowUpπ ≫ X.over.hom) h.ordinaryAmbientSmooth
      (smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn)
  have hD : h.ordinaryDivisorDimension = n - 1 :=
    uniqueDim (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.over.hom) h.ordinaryDivisorSmooth
      (AlgebraicGeometry.smoothOfRelativeDimension_exceptional X.over.hom n r I hrn)
  exact finiteSliceKirwanClasses_inr_eq_embedZ X I n r hr hrn codimension g h bX bZ
    hUnitX hUnitZ hB hD q l a

end HodgeAtoms
