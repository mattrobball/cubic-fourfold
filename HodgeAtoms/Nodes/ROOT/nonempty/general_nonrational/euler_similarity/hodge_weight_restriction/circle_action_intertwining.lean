module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.circle_eigenspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.hodge_matrix_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_column
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.circle_action_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.api
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.actual_complex_circle_point_group_hom_public.hodgeGroupComplexCirclePointHom

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped ContDiff DirectSum Manifold TensorProduct Classical
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

attribute [local irreducible] quantumPoincareBasis smoothCenterBlowupVariety in

/-- Circle-action matrix properties and weight-2 eigenspace identifications for `hodgeWeightRestriction`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.circle_action_intertwining"]
theorem hodgeWeightRestriction_circleActionIntertwining
    (X Z : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (n : ℕ) (hn : SmoothOfRelativeDimension n X.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)) (hrn : r ≤ n)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun k =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) k)))
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun k =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) k)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun k =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) k)))
    (SXt : Finset (Fin (LXt + 1)))
    (hSXt : IsHodgeAdaptedBasis (smoothCenterBlowupVariety X I r hr hcodim) φXt SXt) :
    let Xt := smoothCenterBlowupVariety X I r hr hcodim
    let HXt := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) k : Type)
    let HX := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) k : Type)
    let HZ := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) k : Type)
    letI : FiniteDimensional ℚ HXt := (componentwiseBettiHodgeFacts Xt.over).1
    letI : FiniteDimensional ℚ HX := (componentwiseBettiHodgeFacts X.over).1
    letI : FiniteDimensional ℚ HZ := (componentwiseBettiHodgeFacts Z.over).1
    let DXt := smoothProjectiveBettiHodgeStructure Xt.over
    let DX := smoothProjectiveBettiHodgeStructure X.over
    let DZ := smoothProjectiveBettiHodgeStructure Z.over
    let M : Circle → Matrix (Fin (LXt + 1)) (Fin (LXt + 1)) ℂ := fun z =>
      LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φXt) (Algebra.TensorProduct.basis ℂ φXt)
        (hodgeGroupComplexPointActionHom HXt DXt
          (Offline.hodgeGroupComplexCirclePointHom HXt DXt z)).toLinearMap
    let MX : Circle → Matrix (Fin (LX + 1)) (Fin (LX + 1)) ℂ := fun z =>
      LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φX) (Algebra.TensorProduct.basis ℂ φX)
        (DX.complexWeightAction z).toLinearMap
    let MZ : Circle → Matrix (Fin (LZ + 1)) (Fin (LZ + 1)) ℂ := fun z =>
      LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φZ) (Algebra.TensorProduct.basis ℂ φZ)
        (DZ.complexWeightAction z).toLinearMap
    let W := Hℂ[X] × (Fin (r - 1) → Hℂ[Z])
    let Mlin : Circle → Hℂ[Xt] →ₗ[ℂ] Hℂ[Xt] := fun z =>
      Matrix.toLin (quantumPoincareBasis Xt φXt).1 (quantumPoincareBasis Xt φXt).1 (M z)
    let Glin : Circle → W →ₗ[ℂ] W := fun z =>
      (Matrix.toLin (quantumPoincareBasis X φX).1 (quantumPoincareBasis X φX).1 (MX z)).prodMap
        (LinearMap.pi fun j =>
          (Matrix.toLin (quantumPoincareBasis Z φZ).1 (quantumPoincareBasis Z φZ).1 (MZ z)).comp
            (LinearMap.proj j))
    let VXt : Submodule ℂ Hℂ[Xt] :=
      ((hodgeClassSpaces Xt).1.2).map (complexPointULiftToBetti Xt.over).toLinearMap
    let VX : Submodule ℂ Hℂ[X] :=
      ((hodgeClassSpaces X).1.2).map (complexPointULiftToBetti X.over).toLinearMap
    let VZ : Submodule ℂ Hℂ[Z] :=
      ((hodgeClassSpaces Z).1.2).map (complexPointULiftToBetti Z.over).toLinearMap
    let VW : Submodule ℂ W :=
      VX.prod (Submodule.pi Set.univ fun _ : Fin (r - 1) => VZ)
    (∀ z : Circle, M z ∈ smoothProjectiveHodgeGroupMatrices HXt DXt φXt) ∧
    (∀ (z : Circle) (β α : Fin (LXt + 1)), M z β α ≠ 0 → eXt β = eXt α) ∧
    (∀ (z : Circle) (α : Fin (LXt + 1)), α ∈ SXt → ∀ β, M z β α = if β = α then 1 else 0) ∧
    (∀ (z : Circle) (MX' : Matrix (Fin (LX + 1)) (Fin (LX + 1)) ℂ)
        (MZ' : Matrix (Fin (LZ + 1)) (Fin (LZ + 1)) ℂ),
      IsDecompositionIntertwining φXt φX φZ
        (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1
        (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 (M z) MX' MZ' →
      MX' = MX z ∧ MZ' = MZ z) ∧
    ((VXt : Set Hℂ[Xt]) = {v : Hℂ[Xt] | ∀ z : Circle, Mlin z v = (z : ℂ) ^ (2 : ℤ) • v}) ∧
    ((VW : Set W) = {w : W | ∀ z : Circle, Glin z w = (z : ℂ) ^ (2 : ℤ) • w}) := by
  intro Xt HXt HX HZ DXt DX DZ M MX MZ W Mlin Glin VXt VX VZ VW
  let : FiniteDimensional ℚ HXt := (componentwiseBettiHodgeFacts Xt.over).1
  let : FiniteDimensional ℚ HX := (componentwiseBettiHodgeFacts X.over).1
  let : FiniteDimensional ℚ HZ := (componentwiseBettiHodgeFacts Z.over).1
  obtain ⟨hBridgeXt, hVXt_eig⟩ := hodgeWeightRestriction_circleEigenspace Xt LXt φXt
  obtain ⟨_, hVX_eig⟩ := hodgeWeightRestriction_circleEigenspace X LX φX
  obtain ⟨_, hVZ_eig⟩ := hodgeWeightRestriction_circleEigenspace Z LZ φZ
  have hM_eq : ∀ z : Circle,
      M z = LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φXt) (Algebra.TensorProduct.basis ℂ φXt)
        (DXt.complexWeightAction z).toLinearMap := by
    intro z
    ext β α
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, hBridgeXt]
  -- (1) Membership in smoothProjectiveHodgeGroupMatrices
  have h1 : ∀ z : Circle, M z ∈ smoothProjectiveHodgeGroupMatrices HXt DXt φXt := fun z =>
    ⟨Offline.hodgeGroupComplexCirclePointHom HXt DXt z, rfl⟩
  have h2 : ∀ (z : Circle) (β α : Fin (LXt + 1)), M z β α ≠ 0 → eXt β = eXt α :=
    fun z _ _ hne => smoothProjectiveHodgeGroupMatrices_degree Xt φXt eXt hφXt (h1 z) hne
  have h3 : ∀ (z : Circle) (α : Fin (LXt + 1)), α ∈ SXt →
      ∀ β, M z β α = if β = α then 1 else 0 := by
    intro z α hα β
    have hmem := (((isHodgeAdaptedBasis_iff Xt φXt SXt).mp hSXt).1 α).1 hα
    exact smoothProjectiveHodgeGroupMatrices_hodge_column HXt DXt φXt (h1 z) hmem β
  -- (4) Uniqueness of (MX, MZ) from IsDecompositionIntertwining
  have h4 : ∀ (z : Circle) (MX' : Matrix (Fin (LX + 1)) (Fin (LX + 1)) ℂ)
      (MZ' : Matrix (Fin (LZ + 1)) (Fin (LZ + 1)) ℂ),
      IsDecompositionIntertwining φXt φX φZ
        (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1
        (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 (M z) MX' MZ' →
      MX' = MX z ∧ MZ' = MZ z := by
    intro z MX' MZ' hint'
    rw [hM_eq z] at hint'
    exact hodgeWeightRestriction_circleActionUnique X Z I eZ r hr hcodim n hn hnZ hrn
      LX φX LXt φXt LZ φZ z MX' MZ' hint'
  -- (5) Weight-2 eigenspace for Xt
  have h5 : (VXt : Set Hℂ[Xt]) =
      {v : Hℂ[Xt] | ∀ z : Circle, Mlin z v = (z : ℂ) ^ (2 : ℤ) • v} := by
    ext v
    have h := Set.ext_iff.mp hVXt_eig v
    simpa only [Mlin, hM_eq, Set.mem_ofPred_eq] using h
  -- (6) Weight-2 eigenspace for W
  have h6 : (VW : Set W) = {w : W | ∀ z : Circle, Glin z w = (z : ℂ) ^ (2 : ℤ) • w} := by
    ext ⟨wX, wZ⟩
    have hX := Set.ext_iff.mp hVX_eig wX
    have hZ : ∀ j : Fin (r - 1), wZ j ∈ (VZ : Set Hℂ[Z]) ↔
        ∀ z : Circle,
          Matrix.toLin (quantumPoincareBasis Z φZ).1 (quantumPoincareBasis Z φZ).1 (MZ z) (wZ j) =
            (z : ℂ) ^ (2 : ℤ) • wZ j := fun j => Set.ext_iff.mp hVZ_eig (wZ j)
    change (wX ∈ VX ∧ ∀ j ∈ Set.univ, wZ j ∈ VZ) ↔
      ∀ z : Circle, Glin z (wX, wZ) = (z : ℂ) ^ (2 : ℤ) • (wX, wZ)
    simp only [Set.mem_univ, forall_true_left]
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq] at hX hZ
    rw [hX]
    simp_rw [hZ]
    constructor
    · rintro ⟨h1', h2'⟩ z
      refine Prod.ext (h1' z) (funext fun j => h2' j z)
    · intro h
      refine ⟨fun z => congrArg Prod.fst (h z), fun j z => congrFun (congrArg Prod.snd (h z)) j⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end HodgeAtoms
