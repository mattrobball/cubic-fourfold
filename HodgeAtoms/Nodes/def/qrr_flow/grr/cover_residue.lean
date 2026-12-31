module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalRelativeDimensionOne
import HodgeAtoms.Nodes.def.qrr_flow.grr.branch_pushout
import HodgeAtoms.Nodes.def.qrr_flow.grr.cover_nodal
import HodgeAtoms.Nodes.def.qrr_flow.grr.residue_branch
import HodgeAtoms.Nodes.def.scheme_grr.node_sequence
import HodgeAtoms.Nodes.def.scheme_grr.regular_nodes
import HodgeAtoms.Nodes.def.scheme_grr.regular_curve
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
import Mathlib.RingTheory.Kaehler.Basic
import TauCeti.RingTheory.Node.Differential

/-! # The residue of the dualizing bundle of a scheme cover at the nodes of one splitting type -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.Chow Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack QRR
open KaehlerDifferential

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β
set_option quotPrecheck false in
local notation "h(" U ")" =>
  (StackOver.mk (schemeStack (Comma.left U)) (schemeStackMap (Comma.hom U)) : StackOver B₀)

local notation "Sing(" f ")" => Stacks.AlgebraicGeometry.relativeSingularIdeal f
local notation "Ω(" f ")" => Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f

/-- **Independence of the residue on a chart ring.** On a chart ring `A` over `R` with
coordinates `x`, `y` defining the node locus, let `φ` be the scalar map of a trivialization of
the dualizing bundle: it sends `dx` to `x` and `dy` to `-y`, and every differential into the
ideal `I = (x, y)`. Then the residue of `db / b` along the first branch, for `b` in the
principal ideal `(x)`, does not depend on the choice of `b`: the cross-differences lie in
`I²`, and the residue factors `u + φ(du)` agree with `u` modulo `I`. -/
theorem qrrCoverResidue_chart_independent {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {x y : A} (φ : Ω[A⁄R] →ₗ[A] A)
    (hφx : φ (D R A x) = x) (_hφy : φ (D R A y) = -y)
    (hφI : ∀ u : A, φ (D R A u) ∈ Ideal.span ({x, y} : Set A)) :
    (∀ u : A, φ (D R A (x * u)) = x * (u + φ (D R A u))) ∧
    (∀ u v : A, (u + φ (D R A u)) * v - (v + φ (D R A v)) * u ∈
      Ideal.span ({x, y} : Set A)) ∧
    (∀ b₁ ∈ Ideal.span ({x} : Set A), ∀ b₂ ∈ Ideal.span ({x} : Set A),
      φ (D R A b₁) * b₂ - φ (D R A b₂) * b₁ ∈ (Ideal.span ({x, y} : Set A)) ^ 2) := by
  have hmul : ∀ u : A, φ (D R A (x * u)) = x * (u + φ (D R A u)) := by
    intro u
    have h := (KaehlerDifferential.D R A).leibniz x u
    rw [h, map_add, map_smul, map_smul, hφx, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨hmul, fun u v => ?_, fun b₁ hb₁ b₂ hb₂ => ?_⟩
  · have e : (u + φ (D R A u)) * v - (v + φ (D R A v)) * u =
        φ (D R A u) * v - φ (D R A v) * u := by ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (hφI u))
      (Ideal.mul_mem_right _ _ (hφI v))
  · obtain ⟨u₁, rfl⟩ := Ideal.mem_span_singleton.mp hb₁
    obtain ⟨u₂, rfl⟩ := Ideal.mem_span_singleton.mp hb₂
    rw [hmul u₁, hmul u₂]
    have e : x * (u₁ + φ (D R A u₁)) * (x * u₂) - x * (u₂ + φ (D R A u₂)) * (x * u₁) =
        (x * u₂) * (x * φ (D R A u₁)) - (x * u₁) * (x * φ (D R A u₂)) := by
      ring
    rw [e, pow_two]
    refine Ideal.sub_mem _ (Ideal.mul_mem_mul ?_ ?_) (Ideal.mul_mem_mul ?_ ?_)
    · apply Ideal.mul_mem_right
      exact Ideal.subset_span (by simp)
    · apply Ideal.mul_mem_left
      exact hφI u₁
    · apply Ideal.mul_mem_right
      exact Ideal.subset_span (by simp)
    · apply Ideal.mul_mem_left
      exact hφI u₂

/-- The residue map of the nodal chart ring `R[x, y] / (xy - a)`: it sends `dx` to `x`,
`dy` to `-y`, and every differential into the ideal `(x, y)`, and the conclusions of
`qrrCoverResidue_chart_independent` hold for it. -/
theorem qrrCoverResidue_nodeAlgebra {R : Type*} [CommRing R] (a : R) :
    ∃ φ : Ω[TauCeti.NodeAlgebra R a⁄R] →ₗ[TauCeti.NodeAlgebra R a] TauCeti.NodeAlgebra R a,
      φ (D R (TauCeti.NodeAlgebra R a) (TauCeti.NodeAlgebra.coord a 0)) =
        TauCeti.NodeAlgebra.coord a 0 ∧
      φ (D R (TauCeti.NodeAlgebra R a) (TauCeti.NodeAlgebra.coord a 1)) =
        -TauCeti.NodeAlgebra.coord a 1 ∧
      (∀ u : TauCeti.NodeAlgebra R a, φ (D R (TauCeti.NodeAlgebra R a) u) ∈
        Ideal.span ({TauCeti.NodeAlgebra.coord a 0, TauCeti.NodeAlgebra.coord a 1} :
          Set (TauCeti.NodeAlgebra R a))) ∧
      ((∀ u : TauCeti.NodeAlgebra R a, φ (D R (TauCeti.NodeAlgebra R a)
          (TauCeti.NodeAlgebra.coord a 0 * u)) =
        TauCeti.NodeAlgebra.coord a 0 *
          (u + φ (D R (TauCeti.NodeAlgebra R a) u))) ∧
      (∀ u v : TauCeti.NodeAlgebra R a,
        (u + φ (D R (TauCeti.NodeAlgebra R a) u)) * v -
          (v + φ (D R (TauCeti.NodeAlgebra R a) v)) * u ∈
        Ideal.span ({TauCeti.NodeAlgebra.coord a 0, TauCeti.NodeAlgebra.coord a 1} :
          Set (TauCeti.NodeAlgebra R a))) ∧
      (∀ b₁ ∈ Ideal.span ({TauCeti.NodeAlgebra.coord a 0} :
          Set (TauCeti.NodeAlgebra R a)),
        ∀ b₂ ∈ Ideal.span ({TauCeti.NodeAlgebra.coord a 0} :
          Set (TauCeti.NodeAlgebra R a)),
        φ (D R (TauCeti.NodeAlgebra R a) b₁) * b₂ -
          φ (D R (TauCeti.NodeAlgebra R a) b₂) * b₁ ∈
        (Ideal.span ({TauCeti.NodeAlgebra.coord a 0, TauCeti.NodeAlgebra.coord a 1} :
          Set (TauCeti.NodeAlgebra R a))) ^ 2)) := by
  let δ : Derivation R (TauCeti.NodeAlgebra R a) (TauCeti.NodeAlgebra R a) :=
    (TauCeti.NodeAlgebra.derivationEquivValues a).symm
      ⟨![TauCeti.NodeAlgebra.coord a 0, -TauCeti.NodeAlgebra.coord a 1], by
        rw [TauCeti.NodeAlgebra.mem_derivationValues_iff]
        simp only [smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring⟩
  have hδ0 : δ (TauCeti.NodeAlgebra.coord a 0) = TauCeti.NodeAlgebra.coord a 0 := by
    simp [δ, TauCeti.NodeAlgebra.derivationEquivValues_symm_apply]
  have hδ1 : δ (TauCeti.NodeAlgebra.coord a 1) = -TauCeti.NodeAlgebra.coord a 1 := by
    simp [δ, TauCeti.NodeAlgebra.derivationEquivValues_symm_apply]
  let φ : Ω[TauCeti.NodeAlgebra R a⁄R] →ₗ[TauCeti.NodeAlgebra R a]
      TauCeti.NodeAlgebra R a :=
    δ.liftKaehlerDifferential
  have hφD : ∀ u : TauCeti.NodeAlgebra R a,
      φ (D R (TauCeti.NodeAlgebra R a) u) = δ u := fun u =>
    Derivation.liftKaehlerDifferential_comp_D δ u
  have hφ0 : φ (D R (TauCeti.NodeAlgebra R a) (TauCeti.NodeAlgebra.coord a 0)) =
      TauCeti.NodeAlgebra.coord a 0 := by
    rw [hφD, hδ0]
  have hφ1 : φ (D R (TauCeti.NodeAlgebra R a) (TauCeti.NodeAlgebra.coord a 1)) =
      -TauCeti.NodeAlgebra.coord a 1 := by
    rw [hφD, hδ1]
  have hδI : ∀ u : TauCeti.NodeAlgebra R a, δ u ∈
      Ideal.span ({TauCeti.NodeAlgebra.coord a 0, TauCeti.NodeAlgebra.coord a 1} :
        Set (TauCeti.NodeAlgebra R a)) := by
    intro u
    obtain ⟨p, rfl⟩ := TauCeti.NodeAlgebra.mk_surjective a u
    induction p using MvPolynomial.induction_on with
    | C r =>
      have e : TauCeti.NodeAlgebra.mk a (MvPolynomial.C r) =
          algebraMap R (TauCeti.NodeAlgebra R a) r := by
        simp
      rw [e]
      simp
    | add p q ihp ihq =>
      rw [map_add, map_add]
      exact Ideal.add_mem _ ihp ihq
    | mul_X p i ih =>
      have e : TauCeti.NodeAlgebra.mk a (p * MvPolynomial.X i) =
          TauCeti.NodeAlgebra.mk a p * TauCeti.NodeAlgebra.coord a i := by
        simp [TauCeti.NodeAlgebra.mk_X]
      rw [e, δ.leibniz]
      have hcoordall : ∀ j : Fin 2, δ (TauCeti.NodeAlgebra.coord a j) ∈
          Ideal.span ({TauCeti.NodeAlgebra.coord a 0, TauCeti.NodeAlgebra.coord a 1} :
            Set (TauCeti.NodeAlgebra R a)) := by
        rw [Fin.forall_fin_two]
        refine ⟨?_, ?_⟩
        · rw [hδ0]; exact Ideal.subset_span (by simp)
        · rw [hδ1]
          apply neg_mem
          exact Ideal.subset_span (by simp)
      have hcoord := hcoordall i
      refine Ideal.add_mem _ ?_ ?_
      · rw [smul_eq_mul]; exact Ideal.mul_mem_left _ _ hcoord
      · rw [smul_eq_mul]; exact Ideal.mul_mem_left _ _ ih
  have hφI : ∀ u : TauCeti.NodeAlgebra R a, φ (D R (TauCeti.NodeAlgebra R a) u) ∈
      Ideal.span ({TauCeti.NodeAlgebra.coord a 0, TauCeti.NodeAlgebra.coord a 1} :
        Set (TauCeti.NodeAlgebra R a)) := fun u => hφD u ▸ hδI u
  refine ⟨φ, hφ0, hφ1, hφI, ?_⟩
  exact qrrCoverResidue_chart_independent φ hφ0 hφ1 hφI

/-- A line bundle on the ambient curve which is the bundle of relative differentials
where the curve is smooth is trivial on the nodes of one splitting type: its residue along the first branch is an
isomorphism. -/
theorem qrrFlowGRRCover_residue {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)}
    (c : QrrFlowGRRCover F A j n β stable δ) [LocallyOfFinitePresentation c.ambientProj.left]
    (ω : c.ambientCurve.left.Modules) (hω : IsFiniteLocallyFreeOfRank.{0, 0, 0} ω 1)
    (e : Nonempty ((Scheme.Modules.restrictFunctor c.ambientProj.left.smoothLocus.ι).obj ω ≅
      (Scheme.Modules.restrictFunctor c.ambientProj.left.smoothLocus.ι).obj Ω(c.ambientProj.left)))
    {I : Finset (Fin n)} {d₁ d₂ : H₂(A)} (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    (h : d₁ + d₂ = δ) {Z : Scheme.{0}} (inc : Z ⟶ c.ambientCurve.left)
    [AlgebraicGeometry.IsClosedImmersion inc]
    (u : (schemeStack Z).toSchPseudofunctor ⟶ D.U.X.toSchPseudofunctor)
    (sq : IsTwoCartesian u (schemeStackMap inc) D.node.left
      (cast (by rw [h]) c.ambientMap : StackOver.Hom h(c.ambientCurve) M(A,n+2,d₁+d₂)).left) :
    Nonempty ((Scheme.Modules.pullback inc).obj ω ≅
      (SheafOfModules.unit Z.ringCatSheaf : Z.Modules)) := by
  have := c.embed_closed
  have := c.smoothBase
  have := c.smoothCurve
  have hf := qrrFlowGRRCover_nodal c
  have : Smooth (c.ambientProj.left ≫ c.ambientBase.hom) := by
    rw [Over.w]
    infer_instance
  have : IsLocallyNoetherian c.ambientBase.left :=
    LocallyOfFiniteType.isLocallyNoetherian c.ambientBase.hom
  have : IsLocallyNoetherian c.ambientCurve.left :=
    LocallyOfFiniteType.isLocallyNoetherian c.ambientCurve.hom
  have hs := SchemeGRR.isRegularClosedImmersionOfCodim_nodes c.ambientProj.left c.ambientBase.hom hf
  have seq : ∃ (φ : Ω(c.ambientProj.left) ⟶ ω)
      (hφ : φ ≫ (Scheme.Modules.pullbackPushforwardAdjunction
        (Stacks.AlgebraicGeometry.relativeSingularIdeal c.ambientProj.left).subschemeι).unit.app ω = 0),
      (ShortComplex.mk φ _ hφ).ShortExact := by
    let π := Stacks.AlgebraicGeometry.projectiveSpaceOver (c.codim+1) c.ambientBase.left ↘
      c.ambientBase.left
    have : SmoothOfRelativeDimension (c.codim+1) π :=
      Stacks.AlgebraicGeometry.projectiveSpaceOver.smoothOfRelativeDimension _ _
    have proj : c.embed ≫ π = c.ambientProj.left := c.embed_proj
    have : LocallyOfFinitePresentation (c.embed ≫ π) := proj.symm ▸ inferInstanceAs
      (LocallyOfFinitePresentation c.ambientProj.left)
    have hf' : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne (c.embed ≫ π) :=
      proj.symm ▸ hf
    have hr := SchemeGRR.isRegularClosedImmersionOfCodim_curve c.embed π c.codim hf'.1
    rw [← proj]
    apply SchemeGRR.nodeSequence_nodal c.embed π c.codim hr hf' _ ω hω
    · let R (f : c.ambientCurve.left ⟶ c.ambientBase.left) [LocallyOfFinitePresentation f] :=
        Nonempty ((Scheme.Modules.restrictFunctor f.smoothLocus.ι).obj ω ≅
          (Scheme.Modules.restrictFunctor f.smoothLocus.ι).obj Ω(f))
      have transport (f g : c.ambientCurve.left ⟶ c.ambientBase.left)
          [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (eq : f = g) :
          R g → R f := by subst g; exact id
      exact transport _ _ proj e
    · rwa [proj]
  obtain ⟨φ,hφ,hex⟩ := seq
  have H := qrrCoverBranchPushout c D h inc u sq
  rw [qrrStableBranchSquare_iff] at H
  obtain ⟨C,a,g,l,r,pb,po,hl,hr,hi⟩ := (qrrSchemeBranchSquare_iff _ _ _ _ _ _).mp H
  let x : Pseudofunctor.CoGrothendieck M(A,I.card+1,d₁).X.toSchPseudofunctor :=
    ⟨Z, ((u ≫ D.left.left).app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩⟩
  let y : Pseudofunctor.CoGrothendieck M(A,Iᶜ.card+2,d₂).X.toSchPseudofunctor :=
    ⟨Z, ((u ≫ D.right.left).app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩⟩
  exact qrrCoverResidue_branch c.ambientProj.left hf ω hω φ hφ hex inc
    ((stableMapFamily A (I.card+1) d₁).obj x).fiber.of.obj.curve
    ((stableMapFamily A (Iᶜ.card+2) d₂).obj y).fiber.of.obj.curve
    (Fin.last I.card) 0 (stableMapFamily_base x) (stableMapFamily_base y)
    a g l r pb po hl hr hi

end HodgeAtoms
