module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.basis_class
public import HodgeAtoms.Nodes.def.iritani.finite_slice_kirwan_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_block_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.kirwan_eq_basis_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.kirwan_unit

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))
local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Any matrix representing this Hodge point has the same degree-preserving
blocks, acts in the compared Kirwan basis and fixes the lifted unit. -/
theorem birkhoffBasis_action_blocks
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
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hbasis : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ i) :
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let cn := masterCenterNormalData X I r hr codimension
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom :=
      cn.2.2.2.2.2.2.2.2.2.2.2.1
    let HB := smoothProjectiveBettiHodgeStructure YB
    let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
    let fixed := Offline.hodgeGroupComplexFixedSubspace VB HB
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
    let action := hodgeGroupComplexPointActionHom VB HB
    ∀ pt : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup VB HB).1),

    ∀ U : Matrix K K ℂ, (∀ i, action pt (basisClass i) = ∑ j : K, U j i • basisClass j) →
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let c (i : K) := (eulerBettiComparison Xt).symm
      ((complexBettiToTauCeti (TopCat.of (ComplexPoint Xt.over))).symm (bXt i))
    (∀ V : Matrix K K ℂ, (∀ i, action pt (basisClass i) = ∑ j : K, V j i • basisClass j) → U = V) ∧
    (∀ i, action pt (c i) = ∑ j : K, U j i • c j) ∧
    (∀ i j, U i j ≠ 0 → p i = p j) ∧
    (∀ {R : Type*} [Semiring R] (f : ℂ → R), f 0 = 0 → f 1 = 1 →
      (U.map f).mulVec (fun i => f (bXt.repr 1 i)) = fun i => f (bXt.repr 1 i)) ∧
      ∃ (UX : Matrix (Σ q, ιX q) (Σ q, ιX q) ℂ)
        (UZ : Matrix (Σ q, ιZ q) (Σ q, ιZ q) ℂ),
        IsUnit UX ∧ IsUnit UZ ∧
        (∀ i j, UX i j ≠ 0 → i.1 = j.1) ∧ (∀ i j, UZ i j ≠ 0 → i.1 = j.1) ∧
        U = Matrix.of fun i j => match i, j with
          | .inl a, .inl b => UX a b
          | .inr ⟨d, l, a⟩, .inr ⟨d', l', b⟩ => if l = l' then UZ ⟨d, a⟩ ⟨d', b⟩ else 0
          | _, _ => 0 := by
  intro K p cn YB HB VB fixed dec HX decX embedX YZ TC TZ VC VZ isoZ pullZ decZ HC embedZ
    basisClass action pt U hU Xt c
  obtain ⟨b, hb, -⟩ := birkhoffBasis X I n r hr hrn codimension bX bZ
  have hlin : LinearIndependent ℂ basisClass := by
    rw [← show (⇑b) = basisClass from funext hb]
    exact b.linearIndependent
  have hu : ∀ V : Matrix K K ℂ,
      (∀ i, action pt (basisClass i) = ∑ j : K, V j i • basisClass j) → U = V := by
    intro V hV
    apply Matrix.ext
    intro j i
    have he : (fun k => U k i) = (fun k => V k i) :=
      hlin.fintypeLinearCombination_injective ((hU i).symm.trans (hV i))
    exact congrFun he j
  have hc : c = basisClass := by
    funext i
    dsimp only [c]
    rw [hbasis]
    exact finiteSliceKirwanClasses_eq_birkhoffBasisClass X I n r hr hrn codimension g h
      bX bZ hUnitX hUnitZ i
  refine ⟨hu, by rw [hc]; exact hU, ?_⟩
  obtain ⟨UX, UZ, hx, hz, dx, dz, ha, -, hp, hcol⟩ :=
    birkhoffBasis_block_action X I n r hr hrn codimension bX bZ pt
  have he := hu _ ha
  rw [he]
  refine ⟨hp, ?_, UX, UZ, hx, hz, dx, dz, rfl⟩
  intro R inst f hf0 hf1
  exact finiteSliceKirwanClasses_mulVec_unit X I r hr codimension g h bX bZ
    hUnitX hUnitZ bXt hbasis _ hcol f hf0 hf1

end HodgeAtoms
