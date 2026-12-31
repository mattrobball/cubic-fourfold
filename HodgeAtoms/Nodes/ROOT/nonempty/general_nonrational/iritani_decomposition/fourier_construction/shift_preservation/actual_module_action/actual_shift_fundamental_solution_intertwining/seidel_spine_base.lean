module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_negative_vector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_spine_conjugate
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates.section_evaluation

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))

private theorem seidelSignedLift (k : ℤ) (hk : k = -1 ∨ k = 1) :
    let L := TopCat.of (Projectivization ℂ (Fin 2 → ℂ))
    ∃ (u : C(SeidelVector, SeidelVector)) (g : L ⟶ L),
      (∀ (s : ℂˣ) v, u (s • v) = (s ^ k : ℂˣ) • u v) ∧
      (∀ v, Projectivization.mk' ℂ (u v) = g (Projectivization.mk' ℂ v)) ∧
      TopCat.singularCohomologyMap g 2 (Projectivization.hyperplaneClass (Fin 2 → ℂ)) =
        k • Projectivization.hyperplaneClass (Fin 2 → ℂ) := by
    intro L
    rcases hk with rfl | rfl
    · obtain ⟨u, hu, hg⟩ := seidelNegativeVector
      refine ⟨u, TopCat.ofHom (exceptionalFiberProjectivizationConjugation 0).toContinuousMap,
        hu, hg, ?_⟩
      rw [neg_one_zsmul]
      exact seidelSpineConjugate 0
    · refine ⟨ContinuousMap.id _, 𝟙 L, fun s v => by rw [zpow_one]; rfl, fun _ => rfl, ?_⟩
      rw [one_zsmul, TopCat.singularCohomologyMap_id]
      rfl

private theorem seidelBaseDescent (k : ℤ)
    (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val) :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    let L := TopCat.of (Projectivization ℂ (Fin 2 → ℂ))
    let r : L ⟶ TopCat.of (ComplexPoint P₁) :=
      TopCat.ofHom ⟨projectivizationToComplexPoint (n := 1),
        continuous_projectivizationToComplexPoint (n := 1)⟩
    ∃ b : TopCat.of (ComplexPoint P₁) ⟶ borelApproximation PUnit.{1} 2,
      ∀ v : SeidelVector, b (r (Projectivization.mk' ℂ v)) =
        TauCeti.BalancedProduct.mk ℂˣ (φ v) PUnit.unit := by
  let : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  intro L r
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
  let b : TopCat.of (ComplexPoint P₁) ⟶ borelApproximation PUnit.{1} 2 :=
    TopCat.ofHom (l.comp ⟨e.symm, e.symm.continuous⟩)
  have hb : ∀ v : SeidelVector, b (r (q v)) = c v := by
    intro v
    change l (e.symm (projectivizationToComplexPoint (n := 1) (q v))) = _
    rw [← he, Homeomorph.symm_apply_apply, hl]
  exact ⟨b, hb⟩

private theorem seidelHyperplaneComposite (k : ℤ)
    (F : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) (hF : Function.Injective F)
    (g : TopCat.of (Projectivization ℂ (Fin 2 → ℂ)) ⟶ TopCat.of (Projectivization ℂ (Fin 2 → ℂ)))
    (hd : TopCat.singularCohomologyMap g 2 (Projectivization.hyperplaneClass (Fin 2 → ℂ)) =
        k • Projectivization.hyperplaneClass (Fin 2 → ℂ)) :
    TopCat.singularCohomologyMap (g ≫ TopCat.ofHom (Projectivization.mapContinuousMap F hF)) 2
      (Projectivization.hyperplaneClass (Fin 3 → ℂ)) =
      k • Projectivization.hyperplaneClass (Fin 2 → ℂ) := by
  exact (TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℤ (ULift.{0} ℤ))
    (M := ModuleCat.of ℤ ℤ) (k := ℤ) g (TopCat.ofHom (Projectivization.mapContinuousMap F hF))
    2 (Projectivization.hyperplaneClass (Fin 3 → ℂ))).trans
      ((congrArg (fun x : (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralCohomology 2 => TopCat.singularCohomologyMap g 2 x)
        (Projectivization.hyperplaneClass_map F hF)).trans hd)

/-- A homogeneous representative of the signed classifying map on the section. -/
@[blueprint "HodgeAtoms.seidelSpineBase"]
theorem seidelSpineBase (k : ℤ) (hk : k = -1 ∨ k = 1) :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    let L := TopCat.of (Projectivization ℂ (Fin 2 → ℂ))
    let D := TopCat.of (Projectivization ℂ (Fin 3 → ℂ))
    let r : L ⟶ TopCat.of (ComplexPoint P₁) :=
      TopCat.ofHom ⟨projectivizationToComplexPoint (n := 1),
        continuous_projectivizationToComplexPoint (n := 1)⟩
    let baseMap : borelApproximation PUnit.{1} 2 ⟶ D :=
      TopCat.ofHom ((TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 2).toContinuousMap.comp
        (finiteModelProjectiveProjection PUnit.{1} 2))
    ∃ (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
      (_ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
      (b : TopCat.of (ComplexPoint P₁) ⟶ borelApproximation PUnit.{1} 2),
      (∀ v : SeidelVector, b (r (Projectivization.mk' ℂ v)) =
        TauCeti.BalancedProduct.mk ℂˣ (φ v) PUnit.unit) ∧
      TopCat.singularCohomologyMap (r ≫ b ≫ baseMap) 2
        (Projectivization.hyperplaneClass (Fin 3 → ℂ)) =
        k • Projectivization.hyperplaneClass (Fin 2 → ℂ) := by
  let : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  intro L D r baseMap
  obtain ⟨u, g, hu, hg, hd⟩ := seidelSignedLift k hk
  let F : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    LinearMap.pi fun i => LinearMap.proj (Fin.cases 0 id i)
  have hF : Function.Injective F := by
    intro x y h
    funext i
    exact congrFun h i.succ
  let φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)) :=
    ⟨fun v => ⟨F (u v).val, fun h => (u v).property (hF (h.trans F.map_zero.symm))⟩,
      (F.continuous_of_finiteDimensional.comp
        (continuous_subtypeVal.comp u.continuous)).subtype_mk _⟩
  have hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val := by
    intro s v
    change F (u (s • v)).val = _ • F (u v).val
    rw [hu]
    exact F.map_smul _ _
  obtain ⟨b, hb⟩ := seidelBaseDescent k φ hφ
  let q : C(SeidelVector, Projectivization ℂ (CoordinateSpace 1)) :=
    ⟨Projectivization.mk' ℂ, Projectivization.continuous_mk'⟩
  have hq : Topology.IsQuotientMap q := Projectivization.isQuotientMap_mk'
  refine ⟨φ, hφ, b, hb, ?_⟩
  have hm : r ≫ b ≫ baseMap = g ≫ TopCat.ofHom (Projectivization.mapContinuousMap F hF) := by
    apply TopCat.ext
    intro z
    obtain ⟨v, rfl⟩ := hq.surjective z
    change baseMap (b (r (q v))) = Projectivization.mapContinuousMap F hF
      (g (Projectivization.mk' ℂ v))
    change baseMap (b (r (Projectivization.mk' ℂ v))) = _
    rw [hb, ← hg]
    exact finiteModelProjectiveProjection_point_mk 2 (φ v) PUnit.unit
  rw [hm]
  exact seidelHyperplaneComposite k F hF g hd

end HodgeAtoms
