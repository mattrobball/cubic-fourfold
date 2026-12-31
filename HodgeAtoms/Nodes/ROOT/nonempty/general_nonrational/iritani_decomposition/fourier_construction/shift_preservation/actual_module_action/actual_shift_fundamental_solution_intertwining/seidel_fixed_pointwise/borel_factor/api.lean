module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.coordinates

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))

/-- Forgetting the target coordinate of the Borel map leaves a map
factoring continuously through the homogeneous-coordinate projection. -/
theorem seidelBorelProjectionFactor {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (π : E.variety.over ⟶ P₁)
    (hπ : ∀ z : ComplexPoint E.variety.over, Point.map π z =
      projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z)))
    (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val) :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    ∃ b : TopCat.of (ComplexPoint P₁) ⟶ borelApproximation PUnit.{1} 2,
      E.toBorel φ hφ ≫ borelApproximationMap (ContinuousMap.const (ComplexPoint Y.over) PUnit.unit)
        (fun _ _ => Subsingleton.elim _ _) 2 = complexAnalytification.map π ≫ b := by
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  obtain ⟨e, he⟩ := projectiveLineCoordinateHomeomorph 1
  let q : C(SeidelVector, Projectivization ℂ (CoordinateSpace 1)) :=
    ⟨Projectivization.mk' ℂ, Projectivization.continuous_mk'⟩
  have hq : Topology.IsQuotientMap q := Projectivization.isQuotientMap_mk'
  let c : C(SeidelVector, borelApproximation PUnit.{1} 2) :=
    ⟨fun v => TauCeti.BalancedProduct.mk ℂˣ (φ v) PUnit.unit,
      continuous_quotient_mk'.comp (φ.continuous.prodMk continuous_const)⟩
  have hc : Function.FactorsThrough c q := by
    intro v w hvw
    obtain ⟨s, hs⟩ := (Projectivization.mk'_eq_mk'_iff ℂ v w).mp hvw
    have h : φ v = (s ^ k : ℂˣ) • φ w :=
      (congrArg φ hs.symm).trans (Subtype.ext (hφ s w))
    change TauCeti.BalancedProduct.mk ℂˣ (φ v) PUnit.unit =
      TauCeti.BalancedProduct.mk ℂˣ (φ w) PUnit.unit
    rw [h, TauCeti.BalancedProduct.mk_smul_left]
  let l := hq.lift c hc
  have hl : ∀ v : SeidelVector, l (q v) = c v :=
    fun v => DFunLike.congr_fun (hq.lift_comp c hc) v
  refine ⟨TopCat.ofHom (l.comp ⟨e.symm, e.symm.continuous⟩), ?_⟩
  apply TopCat.ext
  intro z
  have hz : ∃ v y, E.points.symm z = seidelMk k v y := by
    obtain ⟨⟨v,y⟩, hv⟩ := Quotient.exists_rep (E.points.symm z)
    exact ⟨v, y, hv.symm⟩
  obtain ⟨v, y, hv⟩ := hz
  have h₁ : E.toBorel φ hφ z = TauCeti.BalancedProduct.mk ℂˣ (φ v) y := by
    rw [← E.points.apply_symm_apply z, hv]
    unfold SeidelVariety.toBorel
    erw [TopCat.ofHom_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Homeomorph.symm_apply_apply]
    <;> rfl
  have h₂ : Point.map π z = e (q v) := by
    rw [hπ, hv, seidelProjection_mk, he]
    rfl
  change borelApproximationMap (ContinuousMap.const (ComplexPoint Y.over) PUnit.unit)
    (fun _ _ => Subsingleton.elim _ _) 2 (E.toBorel φ hφ z) = l (e.symm (Point.map π z))
  rw [h₁, borelApproximationMap_mk]
  change c v = l (e.symm (Point.map π z))
  rw [h₂, Homeomorph.symm_apply_apply, hl]

end HodgeAtoms
