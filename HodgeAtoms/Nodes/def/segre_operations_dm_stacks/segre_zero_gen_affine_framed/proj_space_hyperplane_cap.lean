module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.normal_scheme_stack_first_chern_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_closed_pushforward.rational_section_divisor_iso
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
import HodgeAtoms.Nodes.«def».chow.unit_trivializationGeneratorRationalUnit_self
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.AlgebraicGeometry.Chow.Pushforward
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator

public section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Hyperplane cap step on `ℙ^{k+1}_V`: for a Cartesian line bundle `M` on `Stack(ℙ^{k+1}_V)` whose
scheme realization on `ℙ^{k+1}_V` is isomorphic to `𝒪(1)`, capping the whole class `[ℙ^{k+1}_V]`
with `c₁(M)` equals the pushforward of `[ℙ^k_V]` along the coordinate hyperplane inclusion `ι_k`. -/
theorem segreZero_projSpace_hyperplane_cap_aux
    {K : Type u} [Field K]
    (V : Over (Spec (CommRingCat.of K))) (hVint : IsIntegral V.left) (hVaff : IsAffine V.left)
    (hV_lft : LocallyOfFiniteType V.hom)
    (m : ℤ) (hm : 0 ≤ m) (k : ℕ)
    (hSPk : letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 1)) (R := Γ(V.left, ⊤))
      let Pk := AlgebraicGeometry.Proj
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) k)
      let fPk : Pk ⟶ Spec (CommRingCat.of K) :=
        AlgebraicGeometry.Proj.toSpecCoeff
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) k) ≫
        V.left.isoSpec.inv ≫ V.hom
      IsDeligneMumford (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk))))
    (hSPk1 : letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 2)) (R := Γ(V.left, ⊤))
      let Pk1 := AlgebraicGeometry.Proj
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1))
      let fPk1 : Pk1 ⟶ Spec (CommRingCat.of K) :=
        AlgebraicGeometry.Proj.toSpecCoeff
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1)) ≫
        V.left.isoSpec.inv ≫ V.hom
      IsDeligneMumford (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk1))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk1))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk1))))
    (F : letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 1)) (R := Γ(V.left, ⊤))
      letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 2)) (R := Γ(V.left, ⊤))
      Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1) →+*ᵍ
        Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) k)
    (hF_eq : F.toRingHom =
      (MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin (k + 1)) Γ(V.left, ⊤))
        MvPolynomial.X) : MvPolynomial (Fin (k + 2)) Γ(V.left, ⊤) →ₐ[Γ(V.left, ⊤)]
        MvPolynomial (Fin (k + 1)) Γ(V.left, ⊤)).toRingHom)
    (hFirrel : letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 1)) (R := Γ(V.left, ⊤))
      letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 2)) (R := Γ(V.left, ⊤))
      HomogeneousIdeal.irrelevant
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) k) ≤
        HomogeneousIdeal.map F
          (HomogeneousIdeal.irrelevant
            (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1))))
    (ιk : letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 1)) (R := Γ(V.left, ⊤))
      letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 2)) (R := Γ(V.left, ⊤))
      let Pk := AlgebraicGeometry.Proj
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) k)
      let Pk1 := AlgebraicGeometry.Proj
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1))
      let fPk : Pk ⟶ Spec (CommRingCat.of K) :=
        AlgebraicGeometry.Proj.toSpecCoeff
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) k) ≫
        V.left.isoSpec.inv ≫ V.hom
      let fPk1 : Pk1 ⟶ Spec (CommRingCat.of K) :=
        AlgebraicGeometry.Proj.toSpecCoeff
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1)) ≫
        V.left.isoSpec.inv ≫ V.hom
      StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk)))
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk1))))
    (hιk_left : letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 1)) (R := Γ(V.left, ⊤))
      letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 2)) (R := Γ(V.left, ⊤))
      ιk.left = HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (AlgebraicGeometry.Proj.map F hFirrel)))
    (hιk_proper : IsProperMorphismDMStacks hSPk hSPk1 ιk)
    (WPk : letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 1)) (R := Γ(V.left, ⊤))
      let Pk := AlgebraicGeometry.Proj
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) k)
      let fPk : Pk ⟶ Spec (CommRingCat.of K) :=
        AlgebraicGeometry.Proj.toSpecCoeff
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) k) ≫
        V.left.isoSpec.inv ≫ V.hom
      IntegralClosedSubstack (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk))))
    (hWPk_top : WPk.W.objects.prop = ⊤)
    (hWPk_dim : WPk.dimension = WithBot.some (Int.toNat (m + (k : ℤ)) : ℕ∞))
    (WPk1 : letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 2)) (R := Γ(V.left, ⊤))
      let Pk1 := AlgebraicGeometry.Proj
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1))
      let fPk1 : Pk1 ⟶ Spec (CommRingCat.of K) :=
        AlgebraicGeometry.Proj.toSpecCoeff
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1)) ≫
        V.left.isoSpec.inv ≫ V.hom
      IntegralClosedSubstack (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk1))))
    (hWPk1_top : WPk1.W.objects.prop = ⊤)
    (hWPk1_dim : WPk1.dimension = WithBot.some (Int.toNat (m + ((k + 1 : ℕ) : ℤ)) : ℕ∞))
    (M : letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 2)) (R := Γ(V.left, ⊤))
      let Pk1 := AlgebraicGeometry.Proj
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1))
      let fPk1 : Pk1 ⟶ Spec (CommRingCat.of K) :=
        AlgebraicGeometry.Proj.toSpecCoeff
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1)) ≫
        V.left.isoSpec.inv ≫ V.hom
      StackFiniteLocallyFreeModule (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk1))).X)
    (hM_rank : ∀ x (t : x.base), (M.pullback x).rank t = 1)
    (eM : letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 2)) (R := Γ(V.left, ⊤))
      let Pk1 := AlgebraicGeometry.Proj
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1))
      let fPk1 : Pk1 ⟶ Spec (CommRingCat.of K) :=
        AlgebraicGeometry.Proj.toSpecCoeff
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1)) ≫
        V.left.isoSpec.inv ≫ V.hom
      let idPt : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk1))).X.toSchPseudofunctor.CoGrothendieck :=
        ⟨Pk1, ⟨⟨𝟙 Pk1⟩⟩⟩
      Nonempty ((M.pullback idPt).obj ≅
        AlgebraicGeometry.Proj.twistingSheaf
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1)) 1)) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 1)) (R := Γ(V.left, ⊤))
    letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 2)) (R := Γ(V.left, ⊤))
    let Pk := AlgebraicGeometry.Proj
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) k)
    let Pk1 := AlgebraicGeometry.Proj
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1))
    let fPk : Pk ⟶ Spec (CommRingCat.of K) :=
      AlgebraicGeometry.Proj.toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) k) ≫
      V.left.isoSpec.inv ≫ V.hom
    let fPk1 : Pk1 ⟶ Spec (CommRingCat.of K) :=
      AlgebraicGeometry.Proj.toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1)) ≫
      V.left.isoSpec.inv ≫ V.hom
    let SPk := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk))
    let SPk1 := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk1))
    let L := stackFiniteLocallyFree_toEtale M
    letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf SPk1.X.toSchPseudofunctor) L :=
      etaleModuleHasRank_one_isInvertible L
        (stackFiniteLocallyFree_toEtale_hasRank hSPk1.1 M 1 hM_rank)
    firstChernChowOperation SPk1 hSPk1 L (m + ((k + 1 : ℕ) : ℤ))
        ((rationalChowQuotientComparison SPk1 hSPk1 (m + ((k + 1 : ℕ) : ℤ))).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WPk1, hWPk1_dim, by omega⟩ (1 : ℚ)))) =
      cast (congrArg (rationalChowGroup SPk1.X)
          (by push_cast; omega : m + (k : ℤ) = m + ((k + 1 : ℕ) : ℤ) - 1))
        (chowProperPushforward K (m + (k : ℤ)) hSPk hSPk1 ιk hιk_proper
          ((rationalChowQuotientComparison SPk hSPk (m + (k : ℤ))).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨WPk, hWPk_dim, by omega⟩ (1 : ℚ))))) := by
  classical
  let : GradedAlgebra (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) k) :=
    MvPolynomial.gradedAlgebra
  let : GradedAlgebra (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (k + 1)) :=
    MvPolynomial.gradedAlgebra
  have : IsDomain Γ(V.left, ⊤) := inferInstance
  let R := Γ(V.left, ⊤)
  let 𝒜k := Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading R k
  let 𝒜k1 := Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading R (k + 1)
  let Pk := AlgebraicGeometry.Proj 𝒜k
  let Pk1 := AlgebraicGeometry.Proj 𝒜k1
  let fPk : Pk ⟶ Spec (CommRingCat.of K) :=
    AlgebraicGeometry.Proj.toSpecCoeff 𝒜k ≫ V.left.isoSpec.inv ≫ V.hom
  let fPk1 : Pk1 ⟶ Spec (CommRingCat.of K) :=
    AlgebraicGeometry.Proj.toSpecCoeff 𝒜k1 ≫ V.left.isoSpec.inv ≫ V.hom
  let SPk := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk))
  let SPk1 := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk1))
  let ι_sch : Pk ⟶ Pk1 := AlgebraicGeometry.Proj.map F hFirrel
  let L := stackFiniteLocallyFree_toEtale M
  have hL_rank : EtaleModuleHasRank L 1 :=
    stackFiniteLocallyFree_toEtale_hasRank hSPk1.1 M 1 hM_rank
  let : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf SPk1.X.toSchPseudofunctor) L :=
    etaleModuleHasRank_one_isInvertible L hL_rank
  -- Basic scheme-theoretic instances on `Pk` and `Pk1`.
  have hPk_int : AlgebraicGeometry.IsIntegral Pk :=
    Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj R k
  have hPk1_int : AlgebraicGeometry.IsIntegral Pk1 :=
    Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj R (k + 1)
  have htoSpec_proper : ∀ n : ℕ,
      let : GradedAlgebra (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading R n) :=
        MvPolynomial.gradedAlgebra
      AlgebraicGeometry.IsProper
        (AlgebraicGeometry.Proj.toSpecCoeff
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading R n)) := by
    intro n
    let : GradedAlgebra (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading R n) :=
      MvPolynomial.gradedAlgebra
    have : Algebra.FiniteType R (MvPolynomial (Fin (n + 1)) R) := inferInstance
    have : Algebra.IsIntegral R (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading R n 0) := by
      refine ⟨fun x => ?_⟩
      have hr : (x.1 : MvPolynomial (Fin (n + 1)) R) =
          MvPolynomial.C (MvPolynomial.constantCoeff x.1) :=
        MvPolynomial.IsHomogeneous.eq_C_constantCoeff x.2
      have heq : x = algebraMap R (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading R n 0)
          (MvPolynomial.constantCoeff x.1) := by
        apply Subtype.ext
        simpa [SetLike.GradeZero.coe_algebraMap] using hr
      rw [heq]; exact isIntegral_algebraMap
    exact AlgebraicGeometry.Proj.isProper_toSpecCoeff
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading R n)
  have : AlgebraicGeometry.IsProper (AlgebraicGeometry.Proj.toSpecCoeff 𝒜k) := htoSpec_proper k
  have : AlgebraicGeometry.IsProper (AlgebraicGeometry.Proj.toSpecCoeff 𝒜k1) :=
    htoSpec_proper (k + 1)
  have hfPk_lft : LocallyOfFiniteType fPk := inferInstance
  have hfPk1_lft : LocallyOfFiniteType fPk1 := inferInstance
  have : IsLocallyNoetherian (Spec (CommRingCat.of K)) := inferInstance
  have hPk_noeth : IsLocallyNoetherian Pk :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian fPk
  have hPk1_noeth : IsLocallyNoetherian Pk1 :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian fPk1
  have hι_surj : Function.Surjective F := by
    let evSec : MvPolynomial (Fin (k + 1)) R →ₐ[R] MvPolynomial (Fin (k + 2)) R :=
      MvPolynomial.aeval (fun i => MvPolynomial.X i.castSucc)
    intro p
    refine ⟨evSec p, ?_⟩
    change F.toRingHom (evSec p) = p
    rw [hF_eq]
    have hcomp : (MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin (k + 1)) R)
        MvPolynomial.X) : MvPolynomial (Fin (k + 2)) R →ₐ[R] MvPolynomial (Fin (k + 1)) R).comp
        evSec = AlgHom.id R _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [evSec]
    exact congrArg (fun f => f p) hcomp
  have hι_closed : AlgebraicGeometry.IsClosedImmersion ι_sch :=
    AlgebraicGeometry.Proj.isClosedImmersion_map_of_surjective F hFirrel hι_surj
  have hι_spec : ι_sch ≫ AlgebraicGeometry.Proj.toSpecCoeff 𝒜k1 =
      AlgebraicGeometry.Proj.toSpecCoeff 𝒜k :=
    AlgebraicGeometry.Proj.map_toSpecCoeff _ F hFirrel fun r => by
      apply Subtype.ext
      change F.toRingHom (MvPolynomial.C r) = MvPolynomial.C r
      rw [hF_eq]
      simp
  have hι_w : ι_sch ≫ fPk1 = fPk := by
    dsimp [fPk, fPk1]
    rw [← Category.assoc, hι_spec]
  let : Pk.Over (Spec (CommRingCat.of K)) := ⟨fPk⟩
  let : Pk1.Over (Spec (CommRingCat.of K)) := ⟨fPk1⟩
  let : LocallyOfFiniteType (Pk ↘ Spec (CommRingCat.of K)) := hfPk_lft
  let : LocallyOfFiniteType (Pk1 ↘ Spec (CommRingCat.of K)) := hfPk1_lft
  let : ι_sch.IsOver (Spec (CommRingCat.of K)) := ⟨hι_w⟩
  have hNoethR : IsNoetherianRing R := by
    let φ : CommRingCat.of K ⟶ R := (Scheme.Spec.preimage (V.left.isoSpec.inv ≫ V.hom)).unop
    have hφ : LocallyOfFiniteType (Spec.map φ) := by
      have hspec : Spec.map φ = V.left.isoSpec.inv ≫ V.hom :=
        Scheme.Spec.map_preimage (V.left.isoSpec.inv ≫ V.hom)
      rw [hspec]; infer_instance
    let : Algebra K R := φ.hom.toAlgebra
    have : Algebra.FiniteType K R := (AlgebraicGeometry.LocallyOfFiniteType.SpecMap_iff φ).mp hφ
    exact Algebra.FiniteType.isNoetherianRing K R
  -- Step 1: Identify `mZ := projectiveBundleTestModule hSPk1.1 L hL_rank id` with `𝒪_{Pk1}(1)`.
  let id1 : StackInGroupoids.Hom (schemeStack Pk1) SPk1.X :=
    Pseudofunctor.StrongTrans.id (schemeStack Pk1).toSchPseudofunctor
  let idPt1 : SPk1.X.toSchPseudofunctor.CoGrothendieck := ⟨Pk1, ⟨⟨𝟙 Pk1⟩⟩⟩
  have hpt1_eq : projectiveBundlePoint idPt1 = id1 := by
    apply strongTrans_eq_of_pt; intro _ _; rfl
  let mZ := projectiveBundleTestModule hSPk1.1 L hL_rank id1
  have hmZ_inv : SheafOfModules.isInvertible Pk1 mZ.obj :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one mZ).2
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff mZ 1).1
        (projectiveBundleTestModule_isConstantRank hSPk1.1 L hL_rank id1))
  obtain ⟨eM0⟩ := eM
  let eMZ_O1 : mZ.obj ≅ AlgebraicGeometry.Proj.twistingSheaf 𝒜k1 1 :=
    (ObjectProperty.ι _).mapIso
      (eqToIso (congrArg (projectiveBundleTestModule hSPk1.1 L hL_rank) hpt1_eq.symm) ≪≫
        stackProjectiveBundle_testModuleIsoPullbackCompatible SPk1 hSPk1.1 M hM_rank idPt1) ≪≫
      eM0
  -- Step 2: Reduce to `ℚ ⊗[ℤ] ChowGroup Pk1 (m + k)` via `exists_addEquiv_chowGroup_schemeStack`.
  have hdeg : m + (k : ℤ) = m + ((k + 1 : ℕ) : ℤ) - 1 := by push_cast; omega
  let eChow1 := (exists_addEquiv_chowGroup_schemeStack K Pk1 (m + ((k + 1 : ℕ) : ℤ) - 1)).choose
  let eChow1_Q := eChow1.toIntLinearEquiv.toLinearMap.baseChange ℚ
  have heChow1_inj : Function.Injective eChow1_Q := by
    let eInv := eChow1.symm.toIntLinearEquiv.toLinearMap.baseChange ℚ
    intro x y hxy
    have hcomp : eInv.comp eChow1_Q = LinearMap.id := by
      ext a
      simp [eInv, eChow1_Q]
    have h1 := congrArg eInv hxy
    simpa [← LinearMap.comp_apply, hcomp] using h1
  apply heChow1_inj
  -- Rewrite LHS using `firstChernChowOperation` and `normalSchemeStack_firstChernComparison_testModule`.
  have hLHS_op : firstChernChowOperation SPk1 hSPk1 L (m + ((k + 1 : ℕ) : ℤ))
      ((rationalChowQuotientComparison SPk1 hSPk1 (m + ((k + 1 : ℕ) : ℤ))).exists.choose
        (Submodule.Quotient.mk (Finsupp.single ⟨WPk1, hWPk1_dim, by omega⟩ (1 : ℚ)))) =
      firstChernOperationDMStacks SPk1 hSPk1 L (m + ((k + 1 : ℕ) : ℤ))
        (Finsupp.single ⟨WPk1, hWPk1_dim, by omega⟩ (1 : ℚ)) := by
    simp only [firstChernChowOperation, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    rfl
  -- Helper identifying the basis comparison image of a whole class on a scheme stack.
  have hWholeBasis : ∀ (n : ℤ) (hn : 0 ≤ n) (Z : Over (Spec (CommRingCat.of K)))
      [IsIntegral Z.left]
      (hZ : IsDeligneMumford (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
      (WZ : IntegralClosedSubstack (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
      (hWZtop : WZ.W.objects.prop = ⊤)
      (hWZdim : WZ.dimension = WithBot.some (Int.toNat n : ℕ∞)),
      ∃ (γ : cyclesOfDimension (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X n)
        (hgen : genericPoint Z.left ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension Z.left n),
        (∀ y : Z.left,
          ((⟨Function.locallyFinsuppWithin.single (genericPoint Z.left) 1,
            HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩ :
            TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z.left n) :
            AlgebraicGeometry.AlgebraicCycle Z.left ℤ) y =
          (γ : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)) ℤ)
            (StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor) y)) ∧
        (rationalCycleBasisComparison
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ n).choose
          (Finsupp.single ⟨WZ, hWZdim, hn⟩ (1 : ℚ)) = (1 : ℚ) ⊗ₜ[ℤ] γ ∧
        (rationalChowQuotientComparison
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ n).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WZ, hWZdim, hn⟩ (1 : ℚ))) =
          (1 : ℚ) ⊗ₜ[ℤ] (ChowGroup.cycleClass γ) := by
    intro n hn Z _ hZ WZ hWZtop hWZdim
    let XZ := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))
    let pZ : StackInGroupoids.Hom (schemeStack Z.left) WZ.W.toStack :=
      ClosedSubstack.lift WZ.W
        (show StackInGroupoids.Hom (schemeStack Z.left) XZ.X from Pseudofunctor.StrongTrans.id _)
        (fun _ _ => by rw [hWZtop]; trivial)
    have hfe : StackInGroupoids.Hom.IsFiberwiseEquiv pZ := by
      rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro T
      exact (CategoryTheory.Equivalence.mk
        (pZ.app (.mk (Opposite.op T))).toFunctor
        { obj := fun y => y.obj
          map := fun f => f.hom
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
          simp only [Iso.refl_hom]
          exact (Category.comp_id _).trans (Category.id_comp _).symm))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
          simp only [Iso.refl_hom]
          exact (Category.comp_id _).trans (Category.id_comp _).symm))).isEquivalence_functor
    have hpZEt : IsRepresentableWith (HoldsViaSome @Etale) pZ := by
      refine IsRepresentableWith.of_fiberwiseEquiv pZ hfe _ fun T => ?_
      refine ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, ?_⟩
      have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by simp
      rw [hid]; exact inferInstanceAs (Etale (𝟙 T))
    have hpZSurj : IsRepresentableWith (HoldsViaSome @Surjective) pZ := by
      refine IsRepresentableWith.of_fiberwiseEquiv pZ hfe _ fun T => ?_
      refine ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, ?_⟩
      have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by simp
      rw [hid]; exact ⟨Function.surjective_id⟩
    obtain ⟨ξ, γ, hξc, hξuni, hγs, hγe⟩ :=
      (rationalCycleBasisComparison XZ hZ n).choose_spec ⟨WZ, hWZdim, hn⟩ Z.left pZ hpZEt hpZSurj
    obtain ⟨ξ', γ', hξc', hγs', hγe'⟩ :=
      (rationalChowQuotientComparison XZ hZ n).exists.choose_spec.2 ⟨WZ, hWZdim, hn⟩ Z.left pZ
        hpZEt hpZSurj
    have hξeq : ξ' = ξ := hξuni ξ' (hξc'.trans hξc.symm)
    subst ξ'
    have hγeq : γ' = γ := Subtype.ext (hγs'.trans hγs.symm)
    subst γ'
    -- Identify `ξ = StackPoints.ofScheme id (genericPoint Z.left)`.
    have hcompId : pZ.vcomp (ClosedSubstack.inclusionOver XZ WZ.W).left =
        Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor :=
      ClosedSubstack.lift_comp_inclusion WZ.W
        (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor)
        (fun _ _ => by rw [hWZtop]; trivial)
    let hHomeo : Z.left ≃ₜ StackPoints (schemeStack Z.left) :=
      (isHomeomorph_stackPointsOfScheme_id Z.left).homeomorph
    have hξgen : ξ = StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor)
        (genericPoint Z.left) := by
      have hcl : closure ({(StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor)
            (genericPoint Z.left))} : Set (StackPoints XZ.X)) =
          Set.range (StackPoints.ofScheme (pZ.vcomp (ClosedSubstack.inclusionOver XZ WZ.W).left)) := by
        rw [hcompId]
        change closure ({(hHomeo (genericPoint Z.left))} : Set (StackPoints (schemeStack Z.left))) =
          Set.range hHomeo
        rw [← Set.image_singleton, ← hHomeo.image_closure, genericPoint_spec, Set.image_univ]
      exact (hξuni _ (hcl.trans hξc.symm)).symm
    have hgen : genericPoint Z.left ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension Z.left n := by
      have hdim : WZ.dimension = if 0 ≤ n then (n.toNat : WithBot ℕ∞) else ⊥ := by
        simpa [hn] using hWZdim
      obtain ⟨d, hd1, hd2⟩ := (pointHeight_iff_substackDimension XZ hZ n ξ).2
        ⟨WZ, Z.left, pZ, hdim, hpZEt, hpZSurj, hξc⟩
      rw [TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension]
      refine ⟨d, ?_, hd2⟩
      let o : @OrderIso Z.left (StackPoints (schemeStack Z.left)) _
          (specializationPreorder (StackPoints (schemeStack Z.left))).toLE :=
        { toEquiv := hHomeo.toEquiv
          map_rel_iff' := fun {a b} => hHomeo.isInducing.specializes_iff }
      have hht := @Order.height_orderIso Z.left (StackPoints (schemeStack Z.left)) _
        (specializationPreorder (StackPoints (schemeStack Z.left))) o (genericPoint Z.left)
      rw [← hht]
      exact (congrArg _ hξgen.symm).trans hd1
    refine ⟨γ, hgen, ?_, hγe, hγe'⟩
    intro y
    rw [hγs, hξgen]
    change Function.locallyFinsuppWithin.single (genericPoint Z.left) (1 : ℤ) y =
      Function.locallyFinsuppWithin.single
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor)
          (genericPoint Z.left)) (1 : ℤ)
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor) y)
    rw [Function.locallyFinsuppWithin.single_apply, Function.locallyFinsuppWithin.single_apply]
    by_cases hy : y = genericPoint Z.left
    · subst hy; simp
    · have hne : StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor) y ≠
          StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor)
          (genericPoint Z.left) :=
        fun h => hy ((isHomeomorph_stackPointsOfScheme_id Z.left).injective h)
      simp [hy, hne]
  have : AlgebraicGeometry.IsIntegral (Over.mk fPk1).left := hPk1_int
  have : AlgebraicGeometry.IsIntegral (Over.mk fPk).left := hPk_int
  have : LocallyOfFiniteType (Over.mk fPk1).hom := hfPk1_lft
  have : LocallyOfFiniteType (Over.mk fPk).hom := hfPk_lft
  have : LocallyOfFiniteType ((Over.mk fPk1).left ↘ Spec (CommRingCat.of K)) := hfPk1_lft
  have : LocallyOfFiniteType ((Over.mk fPk).left ↘ Spec (CommRingCat.of K)) := hfPk_lft
  have : IsLocallyNoetherian (Over.mk fPk1).left := hPk1_noeth
  have : IsLocallyNoetherian (Over.mk fPk).left := hPk_noeth
  let ιOver : Over.mk fPk ⟶ Over.mk fPk1 := Over.homMk ι_sch hι_w
  have : AlgebraicGeometry.IsProper ιOver.left :=
    inferInstanceAs (AlgebraicGeometry.IsProper ι_sch)
  obtain ⟨γ1, hgen1, hγ1_eq, hγ1_basis, _⟩ :=
    hWholeBasis (m + ((k + 1 : ℕ) : ℤ)) (by omega) (Over.mk fPk1) hSPk1 WPk1 hWPk1_top hWPk1_dim
  obtain ⟨γ0, hgen0, hγ0_eq, _, hγ0_chow⟩ :=
    hWholeBasis (m + (k : ℤ)) (by omega) (Over.mk fPk) hSPk WPk hWPk_top hWPk_dim
  have hgen1' : genericPoint Pk1 ∈
      TauCeti.AlgebraicGeometry.Chow.pointsOfDimension Pk1 (m + ((k + 1 : ℕ) : ℤ) - 1 + 1) := by
    have h1 : m + ((k + 1 : ℕ) : ℤ) - 1 + 1 = m + ((k + 1 : ℕ) : ℤ) := by omega
    rwa [h1]
  let β1 : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Pk1 (m + ((k + 1 : ℕ) : ℤ) - 1 + 1) :=
    ⟨Function.locallyFinsuppWithin.single (genericPoint Pk1) 1,
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen1'⟩
  have hLHS_eq : eChow1_Q (firstChernChowOperation SPk1 hSPk1 L (m + ((k + 1 : ℕ) : ℤ))
      ((rationalChowQuotientComparison SPk1 hSPk1 (m + ((k + 1 : ℕ) : ℤ))).exists.choose
        (Submodule.Quotient.mk (Finsupp.single ⟨WPk1, hWPk1_dim, by omega⟩ (1 : ℚ))))) =
      (1 : ℚ) ⊗ₜ[ℤ] (@HodgeAtoms.Chow.cyclesChernCap K _ Pk1 _ _ _ mZ.obj hmZ_inv
        (m + ((k + 1 : ℕ) : ℤ) - 1) β1) := by
    rw [hLHS_op]
    exact normalSchemeStack_firstChernComparison_testModule (Over.mk fPk1) hSPk1 L hL_rank
      (m + ((k + 1 : ℕ) : ℤ)) β1 γ1 hγ1_eq
      (Finsupp.single ⟨WPk1, hWPk1_dim, by omega⟩ (1 : ℚ)) hγ1_basis
  -- Compute RHS using `schemeStack_chowProperPushforward`.
  let β0 : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Pk (m + (k : ℤ)) :=
    ⟨Function.locallyFinsuppWithin.single (genericPoint Pk) 1,
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen0⟩
  have hRHS_eq : eChow1_Q (cast (congrArg (rationalChowGroup SPk1.X) hdeg)
      (chowProperPushforward K (m + (k : ℤ)) hSPk hSPk1 ιk hιk_proper
        ((rationalChowQuotientComparison SPk hSPk (m + (k : ℤ))).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WPk, hWPk_dim, by omega⟩ (1 : ℚ)))))) =
      (1 : ℚ) ⊗ₜ[ℤ] (cast (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup Pk1) hdeg)
        (TauCeti.AlgebraicGeometry.Chow.cycleClass
          (TauCeti.AlgebraicGeometry.Chow.cyclesMap K ι_sch β0))) := by
    have hcast_eChow : ∀ {a b : ℤ} (hab : a = b) (x : rationalChowGroup SPk1.X a),
        (((exists_addEquiv_chowGroup_schemeStack K Pk1 b).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
          (cast (congrArg (rationalChowGroup SPk1.X) hab) x)) =
        cast (congrArg (fun z => TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup Pk1 z)) hab)
          (((exists_addEquiv_chowGroup_schemeStack K Pk1 a).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ) x) := by
      intro a b hab x; cases hab; rfl
    have hcast_tmul : ∀ {a b : ℤ} (hab : a = b) (y : TauCeti.AlgebraicGeometry.Chow.ChowGroup Pk1 a),
        cast (congrArg (fun z => TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup Pk1 z)) hab)
          ((1 : ℚ) ⊗ₜ[ℤ] y) =
        (1 : ℚ) ⊗ₜ[ℤ] (cast (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup Pk1) hab) y) := by
      intro a b hab y; cases hab; rfl
    rw [hcast_eChow hdeg]
    have hpush := schemeStack_chowProperPushforward K (Over.mk fPk) (Over.mk fPk1)
      ιOver (m + (k : ℤ)) hSPk hSPk1 ιk
      (by
        rw [hιk_left]
        rfl)
      hιk_proper
      ((rationalChowQuotientComparison SPk hSPk (m + (k : ℤ))).exists.choose
        (Submodule.Quotient.mk (Finsupp.single ⟨WPk, hWPk_dim, by omega⟩ (1 : ℚ))))
    have hpush' : ((exists_addEquiv_chowGroup_schemeStack K Pk1 (m + (k : ℤ))).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
        (chowProperPushforward K (m + (k : ℤ)) hSPk hSPk1 ιk hιk_proper
          ((rationalChowQuotientComparison SPk hSPk (m + (k : ℤ))).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨WPk, hWPk_dim, by omega⟩ (1 : ℚ))))) =
        (1 : ℚ) ⊗ₜ[ℤ] (TauCeti.AlgebraicGeometry.Chow.cycleClass
          (TauCeti.AlgebraicGeometry.Chow.cyclesMap K ι_sch β0)) := by
      rw [LinearMap.baseChange_eq_lTensor]
      refine hpush.trans ?_
      rw [hγ0_chow]
      have he0 := (exists_addEquiv_chowGroup_schemeStack K Pk (m + (k : ℤ))).choose_spec γ0 β0 hγ0_eq
      change (1 : ℚ) ⊗ₜ[ℤ] (HodgeAtoms.Chow.ChowGroup.map K ιOver.left
          ((exists_addEquiv_chowGroup_schemeStack K Pk (m + (k : ℤ))).choose
            (ChowGroup.cycleClass γ0))) = _
      rw [he0, HodgeAtoms.Chow.ChowGroup.map_cycleClass]
      rfl
    rw [hpush', hcast_tmul hdeg]
  refine hLHS_eq.trans ((?_ : _ = _).trans hRHS_eq.symm)
  congr 1
  -- Step 3: Now we work purely in `ChowGroup Pk1 (m + (k + 1) - 1)`!
  -- Build the standard trivialization of `T := 𝒪_{Pk1}(1)` on `U_last := D₊(X_{k+1})`.
  let T : Pk1.Modules := AlgebraicGeometry.Proj.twistingSheaf 𝒜k1 1
  let lastIdx : Fin (k + 2) := Fin.last (k + 1)
  let X_last : MvPolynomial (Fin (k + 2)) R := MvPolynomial.X lastIdx
  have hX_last : X_last ∈ 𝒜k1 1 :=
    Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one R (k + 1) lastIdx
  let U_last : Pk1.Opens := AlgebraicGeometry.Proj.basicOpen 𝒜k1 X_last
  have hU_last_ne : Nonempty U_last := by
    let ιL := AlgebraicGeometry.Proj.awayι 𝒜k1 X_last hX_last one_pos
    have : Nontrivial (HomogeneousLocalization.Away 𝒜k1 X_last) :=
      (Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv R (k + 1) lastIdx).symm.toEquiv.nontrivial
    have : Nonempty (Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜k1 X_last))) :=
      inferInstance
    let pt := ιL (Classical.arbitrary _)
    have hmem : pt ∈ U_last := by
      have h1 : pt ∈ ιL.opensRange := ⟨Classical.arbitrary _, rfl⟩
      rwa [AlgebraicGeometry.Proj.opensRange_awayι 𝒜k1 X_last hX_last one_pos] at h1
    exact ⟨⟨pt, hmem⟩⟩
  have hU_last_dense : Dense (U_last : Set Pk1) :=
    U_last.isOpen.dense ⟨hU_last_ne.some.1, hU_last_ne.some.2⟩
  let e_last : _root_.SheafOfModules.free (R := Pk1.ringCatSheaf.over U_last) PUnit ≅ T.over U_last :=
    TauCeti.SheafOfModules.freePUnitIsoUnit (Pk1.ringCatSheaf.over U_last) ≪≫
      AlgebraicGeometry.Proj.twistingSheaf.chartIso 1 X_last hX_last U_last le_rfl
  have : TauCeti.SheafOfModules.IsInvertible (R := Pk1.ringCatSheaf) mZ.obj := hmZ_inv
  have : SheafOfModules.isInvertible Pk1 T :=
    TauCeti.SheafOfModules.IsInvertible.of_iso (R := Pk1.ringCatSheaf) eMZ_O1
  -- Connect `cyclesChernCap K mZ.obj β1` to `cycleClass (rationalSectionDivisor T e_last hU_last_dense)`.
  have hCap_eq_div : @HodgeAtoms.Chow.cyclesChernCap K _ Pk1 _ _ _ mZ.obj hmZ_inv
        (m + ((k + 1 : ℕ) : ℤ) - 1) β1 =
      TauCeti.AlgebraicGeometry.Chow.cycleClass
        ⟨HodgeAtoms.Chow.rationalSectionDivisor T e_last hU_last_dense,
          HodgeAtoms.Chow.rationalSectionDivisor_mem_cyclesOfDimension K T e_last
            hU_last_dense hgen1'⟩ := by
    let ιC := AlgebraicGeometry.cycleComponentι Pk1 (genericPoint Pk1)
    have hιC_iso : IsIso ιC := by
      change IsIso (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure {genericPoint Pk1}, isClosed_closure⟩).subschemeι
      rw [Scheme.isIso_subschemeι_iff_eq_bot]
      have hcl : (⟨closure {genericPoint Pk1}, isClosed_closure⟩ : TopologicalSpace.Closeds Pk1) = ⊤ := by
        ext x; simp
      rw [hcl, Scheme.IdealSheafData.vanishingIdeal_top]
      exact Pk1.nilradical_eq_bot
    let φC : AlgebraicGeometry.cycleComponent Pk1 (genericPoint Pk1) ≅ Pk1 := asIso ιC
    have hEx := TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback ιC).obj mZ.obj)
    let U₁ := hEx.choose
    let hU₁ := hEx.choose_spec.2.1
    let e₁ := hEx.choose_spec.2.2.some
    rw [HodgeAtoms.Chow.cyclesChernCap_eq_of_section K mZ.obj hgen1' e₁ hU₁]
    obtain ⟨gRat, hgRat⟩ := HodgeAtoms.Chow.exists_rationalSectionDivisor_eq_map_add_div_of_iso
      φC ((Scheme.Modules.pullback ιC).obj mZ.obj) T ((Scheme.Modules.pullback ιC).mapIso eMZ_O1.symm)
      e₁ hU₁ e_last hU_last_dense
    dsimp only [φC, asIso_hom] at hgRat
    have hgenW : genericPoint (AlgebraicGeometry.cycleComponent Pk1 (genericPoint Pk1)) ∈
        TauCeti.AlgebraicGeometry.Chow.pointsOfDimension
          (AlgebraicGeometry.cycleComponent Pk1 (genericPoint Pk1))
          (m + ((k + 1 : ℕ) : ℤ) - 1 + 1) := by
      let hHomeoC : AlgebraicGeometry.cycleComponent Pk1 (genericPoint Pk1) ≃ₜ Pk1 :=
        TopCat.homeoOfIso (Scheme.forgetToTop.mapIso φC)
      let oC : AlgebraicGeometry.cycleComponent Pk1 (genericPoint Pk1) ≃o Pk1 :=
        { toEquiv := hHomeoC.toEquiv
          map_rel_iff' := fun {a b} => hHomeoC.isInducing.specializes_iff }
      have hgen_img : hHomeoC (genericPoint (AlgebraicGeometry.cycleComponent Pk1 (genericPoint Pk1))) =
          genericPoint Pk1 := by
        have hcl : closure ({hHomeoC (genericPoint (AlgebraicGeometry.cycleComponent Pk1 (genericPoint Pk1)))} : Set Pk1) =
            Set.univ := by
          rw [← Set.image_singleton, ← hHomeoC.image_closure, genericPoint_spec, Set.image_univ,
            hHomeoC.surjective.range_eq]
        exact inseparable_iff_eq.mp
          (inseparable_iff_closure_eq.mpr (hcl.trans (genericPoint_spec Pk1).symm))
      rw [TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension] at hgen1' ⊢
      obtain ⟨d, hd1, hd2⟩ := hgen1'
      refine ⟨d, ?_, hd2⟩
      calc Order.height (genericPoint (AlgebraicGeometry.cycleComponent Pk1 (genericPoint Pk1)))
          = Order.height (oC (genericPoint (AlgebraicGeometry.cycleComponent Pk1 (genericPoint Pk1)))) :=
            (Order.height_orderIso oC _).symm
        _ = Order.height (genericPoint Pk1) := congrArg Order.height hgen_img
        _ = (d : ℕ∞) := hd1
    symm
    refine TauCeti.AlgebraicGeometry.Chow.cycleClass_eq_cycleClass_iff.mpr
      (TauCeti.AlgebraicGeometry.Chow.mem_ratEquiv_of_coe_eq_map_div ιC hgenW gRat ?_)
    rw [AddSubgroup.coe_sub]
    change HodgeAtoms.Chow.rationalSectionDivisor T e_last hU_last_dense -
        AlgebraicGeometry.AlgebraicCycle.map ιC Order.height Order.height
          (HodgeAtoms.Chow.rationalSectionDivisor ((Scheme.Modules.pullback ιC).obj mZ.obj) e₁ hU₁) =
      AlgebraicGeometry.AlgebraicCycle.map ιC Order.height Order.height
        (TauCeti.AlgebraicGeometry.AlgebraicCycle.div gRat)
    rw [hgRat]
    ext y
    by_cases hy : y ∈ Set.range ιC
    · obtain ⟨w, rfl⟩ := hy
      simp only [Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_add,
        Pi.sub_apply, Pi.add_apply,
        AlgebraicGeometry.AlgebraicCycle.map_height_apply_of_isClosedImmersion]
      ring
    · simp [AlgebraicGeometry.AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hy]
  -- Step 4: Compute `rationalSectionDivisor T e_last hU_last_dense` pointwise on `Pk1`!
  have hDiv_eq_cycle :
      HodgeAtoms.Chow.rationalSectionDivisor T e_last hU_last_dense =
        (TauCeti.AlgebraicGeometry.Chow.cyclesMap K ι_sch β0 : AlgebraicGeometry.AlgebraicCycle Pk1 ℤ) := by
    have hRHS_apply : ∀ x : Pk1,
        (TauCeti.AlgebraicGeometry.Chow.cyclesMap K ι_sch β0 : AlgebraicGeometry.AlgebraicCycle Pk1 ℤ) x =
          if x = ι_sch (genericPoint Pk) then 1 else 0 := by
      intro x
      rw [TauCeti.AlgebraicGeometry.Chow.coe_cyclesMap]
      change AlgebraicGeometry.AlgebraicCycle.map ι_sch Order.height Order.height
        (Function.locallyFinsuppWithin.single (genericPoint Pk) 1) x = _
      by_cases hx : x ∈ Set.range ι_sch
      · obtain ⟨w, rfl⟩ := hx
        rw [AlgebraicGeometry.AlgebraicCycle.map_height_apply_of_isClosedImmersion,
          Function.locallyFinsuppWithin.single_apply]
        have hinj : Function.Injective ι_sch := hι_closed.isClosedEmbedding.injective
        by_cases hw : w = genericPoint Pk
        · subst hw; simp
        · have hne : ι_sch w ≠ ι_sch (genericPoint Pk) := fun h => hw (hinj h)
          simp [hw, hne]
      · rw [AlgebraicGeometry.AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hx]
        have hne : x ≠ ι_sch (genericPoint Pk) := fun h => hx ⟨genericPoint Pk, h.symm⟩
        simp [hne]
    -- The point `ι_sch (genericPoint Pk)` has homogeneous ideal `ker(ev)` containing `X_last`.
    have hGen_not_Ulast : ι_sch (genericPoint Pk) ∉ U_last := by
      intro hmem
      have hX0 : F X_last = 0 := by
        change F.toRingHom X_last = 0
        rw [hF_eq]; simp [X_last, lastIdx]
      have hmem_ideal : X_last ∈ (ι_sch (genericPoint Pk)).asHomogeneousIdeal := by
        change F X_last ∈ (genericPoint Pk).asHomogeneousIdeal
        rw [hX0]
        exact (genericPoint Pk).asHomogeneousIdeal.zero_mem
      exact hmem hmem_ideal
    -- Helper: `trivializationGenerator` of `freePUnitIsoUnit ≪≫ chartIso` is `chartGenerator`.
    have htrivGen : ∀ (f : MvPolynomial (Fin (k + 2)) R) (hf : f ∈ 𝒜k1 1)
        (U : Pk1.Opens) (hU : U ≤ AlgebraicGeometry.Proj.basicOpen 𝒜k1 f),
        Scheme.Modules.trivializationGenerator T
          (TauCeti.SheafOfModules.freePUnitIsoUnit (Pk1.ringCatSheaf.over U) ≪≫
            AlgebraicGeometry.Proj.twistingSheaf.chartIso 1 f hf U hU) =
          AlgebraicGeometry.Proj.twistingSheaf.chartGenerator 1 f hf U hU := by
      intro f hf U hU
      let eU := TauCeti.SheafOfModules.freePUnitIsoUnit (Pk1.ringCatSheaf.over U) ≪≫
        AlgebraicGeometry.Proj.twistingSheaf.chartIso 1 f hf U hU
      apply (Scheme.Modules.trivializationCoordinate T eU (𝟙 U)).injective
      rw [Scheme.Modules.trivializationCoordinate_trivializationGenerator,
        Scheme.Modules.trivializationCoordinate_apply]
      dsimp only [eU]
      rw [Scheme.Modules.trivializationCoordinateIso_freePUnitIsoUnit_trans,
        Iso.symm_hom, AlgebraicGeometry.Proj.twistingSheaf.chartIso_inv_app_apply,
        eq_comm, LinearEquiv.symm_apply_eq]
      exact (AlgebraicGeometry.Proj.twistingSheaf.chartSectionsLinearEquiv_one 1 f hf U hU).symm
    ext x
    rw [hRHS_apply x]
    by_cases hxL : x ∈ U_last
    · -- Case 1: `x ∈ U_last = D₊(X_{k+1})`.
      have hne : x ≠ ι_sch (genericPoint Pk) := fun h => hGen_not_Ulast (h ▸ hxL)
      simp only [hne, ↓reduceIte]
      rw [HodgeAtoms.Chow.rationalSectionDivisor_apply T e_last hU_last_dense e_last hxL,
        HodgeAtoms.Chow.trivializationGeneratorRationalUnit_self T e_last hU_last_dense]
      simp
    · -- Case 2: `x ∉ U_last`; pick `i ≠ lastIdx` with `x ∈ U_i = D₊(X_i)`.
      have hcover : ∃ i : Fin (k + 2),
          x ∈ AlgebraicGeometry.Proj.basicOpen 𝒜k1 (MvPolynomial.X i) := by
        have hx : x ∈ ⨆ i : Fin (k + 2),
            AlgebraicGeometry.Proj.basicOpen 𝒜k1 (MvPolynomial.X i) := by
          rw [Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top R (k + 1)]
          trivial
        simpa using hx
      obtain ⟨i, hxi⟩ := hcover
      have hi_ne : lastIdx ≠ i := fun h => hxL (by subst h; exact hxi)
      let X_i : MvPolynomial (Fin (k + 2)) R := MvPolynomial.X i
      have hX_i : X_i ∈ 𝒜k1 1 := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one R (k + 1) i
      let U_i : Pk1.Opens := AlgebraicGeometry.Proj.basicOpen 𝒜k1 X_i
      have hU_i_ne : Nonempty U_i := ⟨⟨x, hxi⟩⟩
      let e_i : _root_.SheafOfModules.free (R := Pk1.ringCatSheaf.over U_i) PUnit ≅ T.over U_i :=
        TauCeti.SheafOfModules.freePUnitIsoUnit (Pk1.ringCatSheaf.over U_i) ≪≫
          AlgebraicGeometry.Proj.twistingSheaf.chartIso 1 X_i hX_i U_i le_rfl
      rw [HodgeAtoms.Chow.rationalSectionDivisor_apply T e_last hU_last_dense e_i hxi]
      -- Compute `(trivializationGeneratorRationalUnit T e_last hU_last_dense e_i)⁻¹ = germToFunctionField (X_last / X_i)`.
      let a_i : HomogeneousLocalization.Away 𝒜k1 X_i :=
        HomogeneousLocalization.Away.mk 𝒜k1 hX_i 1 X_last hX_last
      have hunit_inv :
          ((Scheme.Modules.trivializationGeneratorRationalUnit T e_last hU_last_dense e_i)⁻¹ :
            Pk1.functionFieldˣ).val =
            Pk1.germToFunctionField U_i (AlgebraicGeometry.Proj.awayToSection 𝒜k1 X_i a_i) := by
        let W : Pk1.Opens := U_i ⊓ U_last
        have hW_ne : Nonempty W := Set.Nonempty.to_subtype
          (hU_last_dense.inter_open_nonempty U_i U_i.isOpen ⟨x, hxi⟩)
        have htrans := AlgebraicGeometry.Proj.twistingSheaf.chartGenerator_transition 1
          hX_i hX_last W inf_le_left inf_le_right
        simp only [pow_one, Int.ofNat_one] at htrans
        have hrat := congrArg (Scheme.Modules.rationalFunction T e_last hU_last_dense W) htrans
        rw [Scheme.Modules.rationalFunction_smul] at hrat
        have hLHS_r : Scheme.Modules.rationalFunction T e_last hU_last_dense W
            (AlgebraicGeometry.Proj.twistingSheaf.chartGenerator 1 X_last hX_last W inf_le_right) = 1 := by
          have hres : AlgebraicGeometry.Proj.twistingSheaf.chartGenerator 1 X_last hX_last W inf_le_right =
              T.presheaf.map (homOfLE inf_le_right : W ⟶ U_last).op
                (Scheme.Modules.trivializationGenerator T e_last) := by
            rw [htrivGen]
            exact (AlgebraicGeometry.Proj.twistingSheaf.res_chartGenerator 1 X_last hX_last U_last
              le_rfl (homOfLE inf_le_right : W ⟶ U_last)).symm
          rw [hres, Scheme.Modules.rationalFunction_map,
            ← Scheme.Modules.coe_trivializationGeneratorRationalUnit,
            HodgeAtoms.Chow.trivializationGeneratorRationalUnit_self]
          rfl
        have hRHS_r : Scheme.Modules.rationalFunction T e_last hU_last_dense W
            (AlgebraicGeometry.Proj.twistingSheaf.chartGenerator 1 X_i hX_i W inf_le_left) =
            (Scheme.Modules.trivializationGeneratorRationalUnit T e_last hU_last_dense e_i :
              Pk1.functionField) := by
          have hres : AlgebraicGeometry.Proj.twistingSheaf.chartGenerator 1 X_i hX_i W inf_le_left =
              T.presheaf.map (homOfLE inf_le_left : W ⟶ U_i).op
                (Scheme.Modules.trivializationGenerator T e_i) := by
            rw [htrivGen]
            exact (AlgebraicGeometry.Proj.twistingSheaf.res_chartGenerator 1 X_i hX_i U_i
              le_rfl (homOfLE inf_le_left : W ⟶ U_i)).symm
          rw [hres, Scheme.Modules.rationalFunction_map,
            ← Scheme.Modules.coe_trivializationGeneratorRationalUnit]
        have hgerm_r : Pk1.germToFunctionField W
            (Pk1.presheaf.map (homOfLE inf_le_left : W ⟶ U_i).op
              (AlgebraicGeometry.Proj.awayToSection 𝒜k1 X_i a_i)) =
            Pk1.germToFunctionField U_i (AlgebraicGeometry.Proj.awayToSection 𝒜k1 X_i a_i) :=
          TopCat.Presheaf.germ_res_apply Pk1.presheaf (homOfLE inf_le_left : W ⟶ U_i)
            (genericPoint Pk1) (Scheme.genericPoint_mem W) _
        rw [hLHS_r, hRHS_r, hgerm_r] at hrat
        have hu := congrArg (fun z => z * ((Scheme.Modules.trivializationGeneratorRationalUnit T
          e_last hU_last_dense e_i)⁻¹ : Pk1.functionFieldˣ).val) hrat
        simp only [one_mul, mul_assoc, Units.mul_inv, mul_one] at hu
        exact hu
      rw [hunit_inv]
      -- Pull back along the affine chart `f_i : Spec (MvPolynomial {j // j ≠ i} R) ⟶ Pk1`.
      let σ := {j : Fin (k + 2) // j ≠ i}
      let A := MvPolynomial σ R
      let eRing : A ≃+* HomogeneousLocalization.Away 𝒜k1 X_i :=
        Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv R (k + 1) i
      let ι_i := AlgebraicGeometry.Proj.awayι 𝒜k1 X_i hX_i one_pos
      let f_i : Spec (CommRingCat.of A) ⟶ Pk1 :=
        Spec.map (CommRingCat.ofHom eRing.symm.toRingHom) ≫ ι_i
      have : IsIso (Spec.map (CommRingCat.ofHom eRing.symm.toRingHom)) := by
        have : IsIso (CommRingCat.ofHom eRing.symm.toRingHom) :=
          (ConcreteCategory.isIso_iff_bijective _).mpr eRing.symm.bijective
        infer_instance
      have : IsOpenImmersion f_i := inferInstance
      have : IsDomain A := inferInstance
      have : IsNoetherianRing A := MvPolynomial.isNoetherianRing
      have : IsIntegral (Spec (CommRingCat.of A)) := inferInstance
      have : IsLocallyNoetherian (Spec (CommRingCat.of A)) := inferInstance
      have : IsDominant f_i :=
        (isDominant_iff f_i).mpr
          ((inferInstance : IsOpenImmersion f_i).isOpen_range.dense
            ⟨f_i (genericPoint (Spec (CommRingCat.of A))), ⟨_, rfl⟩⟩)
      have hx_range : x ∈ Set.range f_i.base := by
        have h1 : x ∈ Set.range ι_i.base := by
          change x ∈ ι_i.opensRange
          rw [AlgebraicGeometry.Proj.opensRange_awayι 𝒜k1 X_i hX_i one_pos]
          exact hxi
        obtain ⟨y, hy⟩ := h1
        let gSpec := Spec.map (CommRingCat.ofHom eRing.symm.toRingHom)
        refine ⟨(asIso gSpec).inv y, ?_⟩
        change ι_i (((asIso gSpec).inv ≫ (asIso gSpec).hom) y) = x
        rw [Iso.inv_hom_id]
        exact hy
      obtain ⟨q, hq_eq⟩ := hx_range
      rw [← hq_eq, ← TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap f_i _ q]
      -- Identify `f_i.functionFieldMap (germToFunctionField U_i (awayToSection X_i a_i))` with `algebraMap A functionField (X last)`.
      let var : A := MvPolynomial.X ⟨lastIdx, hi_ne⟩
      have heRing_var : eRing var = a_i := by
        rw [Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv_apply,
          Stacks.AlgebraicGeometry.ProjPolyChart.chartHom_X]
        rfl
      have hle_fi : ⊤ ≤ f_i ⁻¹ᵁ U_i := by
        intro z _
        change ι_i (Spec.map (CommRingCat.ofHom eRing.symm.toRingHom) z) ∈ U_i
        have : ι_i (Spec.map (CommRingCat.ofHom eRing.symm.toRingHom) z) ∈ ι_i.opensRange :=
          ⟨_, rfl⟩
        rwa [AlgebraicGeometry.Proj.opensRange_awayι 𝒜k1 X_i hX_i one_pos] at this
      have happLE_var : f_i.appLE U_i ⊤ hle_fi (AlgebraicGeometry.Proj.awayToSection 𝒜k1 X_i a_i) =
          (Scheme.ΓSpecIso (CommRingCat.of A)).inv var := by
        rw [AlgebraicGeometry.Proj.comp_awayι_appLE_awayToSection]
        have hspec := (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom eRing.symm.toRingHom)).symm
        have h2 := congrArg (fun h => h.hom a_i) hspec
        refine h2.trans ?_
        change (Scheme.ΓSpecIso (CommRingCat.of A)).inv (eRing.symm a_i) = _
        rw [← heRing_var, eRing.symm_apply_apply]
      have hff_eq : f_i.functionFieldMap
          (Pk1.germToFunctionField U_i (AlgebraicGeometry.Proj.awayToSection 𝒜k1 X_i a_i)) =
          (Spec (CommRingCat.of A)).germToFunctionField ⊤
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv var) := by
        have h := congrArg (fun g : Γ(Pk1, U_i) ⟶ (Spec (CommRingCat.of A)).functionField =>
          g (AlgebraicGeometry.Proj.awayToSection 𝒜k1 X_i a_i))
          (f_i.appLE_germToFunctionField U_i ⊤ hle_fi).symm
        exact h.trans (congrArg ((Spec (CommRingCat.of A)).germToFunctionField ⊤) happLE_var)
      rw [hff_eq]
      -- Identify the prime ideal `P_var := Ideal.span {var}` in `A` and its image `f_i ⟨P_var, _⟩ = ι_sch (genericPoint Pk)`.
      let P_var : Ideal A := Ideal.span {var}
      have hP_var_prime : P_var.IsPrime := by
        let σ' := {j : σ // j ≠ ⟨lastIdx, hi_ne⟩}
        let φVar : A →ₐ[R] MvPolynomial σ' R :=
          MvPolynomial.aeval (fun j => if h : j = ⟨lastIdx, hi_ne⟩ then 0 else MvPolynomial.X ⟨j, h⟩)
        have hker : RingHom.ker φVar.toRingHom = P_var := by
          apply le_antisymm
          · intro p hp
            rw [RingHom.mem_ker] at hp
            have hdecomp : p - MvPolynomial.eval₂ MvPolynomial.C
                (fun j => if j = ⟨lastIdx, hi_ne⟩ then 0 else MvPolynomial.X j) p ∈ P_var := by
              clear hp
              induction p using MvPolynomial.induction_on with
              | C r => simp [P_var]
              | add p₁ p₂ ih₁ ih₂ =>
                have : (p₁ + p₂) - MvPolynomial.eval₂ MvPolynomial.C
                    (fun j => if j = ⟨lastIdx, hi_ne⟩ then 0 else MvPolynomial.X j) (p₁ + p₂) =
                    (p₁ - MvPolynomial.eval₂ MvPolynomial.C
                      (fun j => if j = ⟨lastIdx, hi_ne⟩ then 0 else MvPolynomial.X j) p₁) +
                    (p₂ - MvPolynomial.eval₂ MvPolynomial.C
                      (fun j => if j = ⟨lastIdx, hi_ne⟩ then 0 else MvPolynomial.X j) p₂) := by
                  rw [MvPolynomial.eval₂_add]; ring
                rw [this]; exact Ideal.add_mem _ ih₁ ih₂
              | mul_X p j ih =>
                by_cases hj : j = ⟨lastIdx, hi_ne⟩
                · subst hj
                  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
                  simp only [↓reduceIte, mul_zero, sub_zero]
                  exact Ideal.mul_mem_left _ p (Ideal.subset_span rfl)
                · rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
                  simp only [hj, ↓reduceIte]
                  have : p * MvPolynomial.X j - MvPolynomial.eval₂ MvPolynomial.C
                      (fun j => if j = ⟨lastIdx, hi_ne⟩ then 0 else MvPolynomial.X j) p *
                        MvPolynomial.X j =
                      (p - MvPolynomial.eval₂ MvPolynomial.C
                        (fun j => if j = ⟨lastIdx, hi_ne⟩ then 0 else MvPolynomial.X j) p) *
                        MvPolynomial.X j := by ring
                  rw [this]; exact Ideal.mul_mem_right _ _ ih
            have hzero : MvPolynomial.eval₂ MvPolynomial.C
                (fun j => if j = ⟨lastIdx, hi_ne⟩ then 0 else MvPolynomial.X j) p = 0 := by
              let lift : MvPolynomial σ' R →ₐ[R] A := MvPolynomial.aeval (fun j => MvPolynomial.X j.1)
              have hcomp : lift.comp φVar =
                  MvPolynomial.aeval (fun j => if j = ⟨lastIdx, hi_ne⟩ then (0 : A) else MvPolynomial.X j) := by
                apply MvPolynomial.algHom_ext
                intro j
                by_cases hj : j = ⟨lastIdx, hi_ne⟩ <;> simp [lift, φVar, hj]
              have h1 := congrArg (fun f => f p) hcomp
              have hp' : φVar p = 0 := hp
              change lift (φVar p) = MvPolynomial.eval₂ MvPolynomial.C
                (fun j => if j = ⟨lastIdx, hi_ne⟩ then (0 : A) else MvPolynomial.X j) p at h1
              rw [hp', map_zero] at h1
              exact h1.symm
            simpa [hzero] using hdecomp
          · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
            change φVar var = 0
            dsimp only [φVar, var]
            rw [MvPolynomial.aeval_X]
            simp
        rw [← hker]
        exact RingHom.ker_isPrime φVar.toRingHom
      let q_var : Spec (CommRingCat.of A) := ⟨P_var, hP_var_prime⟩
      have : q_var.asIdeal.IsPrime := hP_var_prime
      -- Prove `Order.coheight q_var = 1`.
      have hq_var_coheight : Order.coheight q_var = 1 := by
        have hst : ringKrullDim ((Spec (CommRingCat.of A)).presheaf.stalk q_var) =
            ringKrullDim (Localization.AtPrime q_var.asIdeal) :=
          ringKrullDim_eq_of_ringEquiv
            (Spec.stalkIso (CommRingCat.of A) q_var).commRingCatIsoToRingEquiv
        rw [← WithBot.coe_eq_coe, ← AlgebraicGeometry.ringKrullDim_stalk_eq_coheight q_var, hst]
        have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime q_var.asIdeal) =
            Ideal.span {algebraMap A (Localization.AtPrime q_var.asIdeal) var} := by
          rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q_var.asIdeal]
          change Ideal.map (algebraMap A _) (Ideal.span {var}) = _
          rw [Ideal.map_span, Set.image_singleton]
        have hle : ringKrullDim (Localization.AtPrime q_var.asIdeal) ≤ 1 :=
          IsLocalRing.ringKrullDim_le_one_of_isPrincipal_maximalIdeal ⟨⟨_, hmax⟩⟩
        have hge : (1 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime q_var.asIdeal) := by
          let p0 : PrimeSpectrum (Localization.AtPrime q_var.asIdeal) := ⟨⊥, Ideal.isPrime_bot⟩
          let p1 : PrimeSpectrum (Localization.AtPrime q_var.asIdeal) :=
            ⟨IsLocalRing.maximalIdeal _, (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩
          have hlt : p0 < p1 := by
            change p0.asIdeal < p1.asIdeal
            refine lt_of_le_of_ne bot_le fun h => ?_
            have h' : (⊥ : Ideal (Localization.AtPrime q_var.asIdeal)) =
                IsLocalRing.maximalIdeal (Localization.AtPrime q_var.asIdeal) := h
            have hmem : algebraMap A (Localization.AtPrime q_var.asIdeal) var ∈
                IsLocalRing.maximalIdeal (Localization.AtPrime q_var.asIdeal) := by
              rw [hmax]; exact Ideal.subset_span rfl
            rw [← h', Ideal.mem_bot] at hmem
            have hinj := IsLocalization.injective (Localization.AtPrime q_var.asIdeal)
              (M := q_var.asIdeal.primeCompl)
              (fun x hx => mem_nonZeroDivisors_of_ne_zero fun hx0 => hx (hx0 ▸ q_var.asIdeal.zero_mem))
            exact MvPolynomial.X_ne_zero _ (hinj (hmem.trans (map_zero _).symm))
          let hser : LTSeries (PrimeSpectrum (Localization.AtPrime q_var.asIdeal)) :=
            { length := 1
              toFun := Fin.cases p0 (fun _ => p1)
              step := fun j => by fin_cases j; exact hlt }
          exact Order.LTSeries.length_le_krullDim hser
        exact le_antisymm hle hge
      -- Prove `f_i q_var = ι_sch (genericPoint Pk)`.
      have hf_q_var : f_i q_var = ι_sch (genericPoint Pk) := by
        have hgen_in_Ui : ι_sch (genericPoint Pk) ∈ U_i := by
          have hi_lt : i.val < k + 1 := by
            have := i.isLt
            have : i.val ≠ k + 1 := fun h => hi_ne (Fin.ext h.symm)
            omega
          let i' : Fin (k + 1) := ⟨i.val, hi_lt⟩
          have hF_Xi : F X_i = MvPolynomial.X i' := by
            change F.toRingHom (MvPolynomial.X i) = MvPolynomial.X i'
            rw [hF_eq]
            have hi_eq : i = i'.castSucc := Fin.ext rfl
            rw [hi_eq]; simp
          have hXi'_ne : Nonempty (AlgebraicGeometry.Proj.basicOpen 𝒜k (MvPolynomial.X i')) := by
            have hX' : (MvPolynomial.X i' : MvPolynomial (Fin (k + 1)) R) ∈ 𝒜k 1 :=
              Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one R k i'
            let ι' := AlgebraicGeometry.Proj.awayι 𝒜k (MvPolynomial.X i') hX' one_pos
            have : Nontrivial (HomogeneousLocalization.Away 𝒜k (MvPolynomial.X i')) :=
              (Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv R k i').symm.toEquiv.nontrivial
            have : Nonempty (Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜k (MvPolynomial.X i')))) :=
              inferInstance
            let pt := ι' (Classical.arbitrary _)
            have hmem : pt ∈ AlgebraicGeometry.Proj.basicOpen 𝒜k (MvPolynomial.X i') := by
              have h1 : pt ∈ ι'.opensRange := ⟨Classical.arbitrary _, rfl⟩
              rwa [AlgebraicGeometry.Proj.opensRange_awayι 𝒜k (MvPolynomial.X i') hX' one_pos] at h1
            exact ⟨⟨pt, hmem⟩⟩
          have hmem' : genericPoint Pk ∈ AlgebraicGeometry.Proj.basicOpen 𝒜k (MvPolynomial.X i') :=
            Scheme.genericPoint_mem (AlgebraicGeometry.Proj.basicOpen 𝒜k (MvPolynomial.X i'))
          intro hmem
          apply hmem'
          rw [← hF_Xi]
          exact hmem
        have hrange_hyp : ι_sch (genericPoint Pk) ∈ Set.range f_i.base := by
          have h1 : ι_sch (genericPoint Pk) ∈ Set.range ι_i.base := by
            change ι_sch (genericPoint Pk) ∈ ι_i.opensRange
            rw [AlgebraicGeometry.Proj.opensRange_awayι 𝒜k1 X_i hX_i one_pos]
            exact hgen_in_Ui
          obtain ⟨y, hy⟩ := h1
          let gSpec := Spec.map (CommRingCat.ofHom eRing.symm.toRingHom)
          refine ⟨(asIso gSpec).inv y, ?_⟩
          change ι_i (((asIso gSpec).inv ≫ (asIso gSpec).hom) y) = _
          rw [Iso.inv_hom_id]
          exact hy
        obtain ⟨q_hyp, hq_hyp⟩ := hrange_hyp
        suffices q_var = q_hyp by rw [this, hq_hyp]
        have hpre_basic : f_i ⁻¹ᵁ Pk1.basicOpen (AlgebraicGeometry.Proj.awayToSection 𝒜k1 X_i a_i) =
            PrimeSpectrum.basicOpen var := by
          rw [Scheme.Hom.preimage_basicOpen]
          have happ : f_i.app U_i (AlgebraicGeometry.Proj.awayToSection 𝒜k1 X_i a_i) =
              (Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top : f_i ⁻¹ᵁ U_i ⟶ ⊤).op
                ((Scheme.ΓSpecIso (CommRingCat.of A)).inv var) := by
            rw [← happLE_var]
            change (f_i.app U_i) _ =
              ((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top : f_i ⁻¹ᵁ U_i ⟶ ⊤).op)
                (((Spec (CommRingCat.of A)).presheaf.map (homOfLE hle_fi).op) (f_i.app U_i _))
            rw [← Functor.map_comp_apply, ← op_comp]
            have hhom : (homOfLE le_top : f_i ⁻¹ᵁ U_i ⟶ ⊤) ≫ homOfLE hle_fi = 𝟙 (f_i ⁻¹ᵁ U_i) :=
              Subsingleton.elim _ _
            rw [hhom, op_id, (Spec (CommRingCat.of A)).presheaf.map_id]
            rfl
          rw [happ, Scheme.basicOpen_res, AlgebraicGeometry.basicOpen_eq_of_affine,
            top_le_iff.mp hle_fi]
          exact top_inf_eq _
        have hvar_mem : var ∈ q_hyp.asIdeal := by
          by_contra hnot
          have hmem_pre : q_hyp ∈ f_i ⁻¹ᵁ Pk1.basicOpen (AlgebraicGeometry.Proj.awayToSection 𝒜k1 X_i a_i) := by
            rw [hpre_basic]
            exact hnot
          have hmemU : f_i q_hyp ∈ Pk1.basicOpen (AlgebraicGeometry.Proj.awayToSection 𝒜k1 X_i a_i) := hmem_pre
          rw [AlgebraicGeometry.Proj.basicOpen_awayToSection_mk] at hmemU
          have hmemL : ι_sch (genericPoint Pk) ∈ U_last := by
            rw [← hq_hyp]
            exact fun h => hmemU (Ideal.mul_mem_left _ X_i h)
          exact hGen_not_Ulast hmemL
        have hle_ideal : q_var.asIdeal ≤ q_hyp.asIdeal := by
          rw [Ideal.span_singleton_le_iff_mem]
          exact hvar_mem
        have hq_var_in_range : f_i q_var ∈ Set.range ι_sch.base := by
          have hXlast_mem : X_last ∈ (f_i q_var).asHomogeneousIdeal := by
            by_contra hnot
            have hmem_prod : f_i q_var ∈ AlgebraicGeometry.Proj.basicOpen 𝒜k1 (X_i * X_last) := by
              intro hmul
              rcases (f_i q_var).isPrime.mem_or_mem hmul with h1 | h2
              · have hmemUi : f_i q_var ∈ U_i := by
                  have : f_i q_var ∈ ι_i.opensRange := ⟨_, rfl⟩
                  rwa [AlgebraicGeometry.Proj.opensRange_awayι 𝒜k1 X_i hX_i one_pos] at this
                exact hmemUi h1
              · exact hnot h2
            rw [← AlgebraicGeometry.Proj.basicOpen_awayToSection_mk hX_i 1 X_last hX_last] at hmem_prod
            have hmem_pre : q_var ∈ f_i ⁻¹ᵁ Pk1.basicOpen
                (AlgebraicGeometry.Proj.awayToSection 𝒜k1 X_i a_i) := hmem_prod
            rw [hpre_basic] at hmem_pre
            exact hmem_pre (Ideal.subset_span rfl)
          have hker_le : RingHom.ker F.toRingHom ≤ (f_i q_var).asHomogeneousIdeal.toIdeal := by
            intro p hp
            rw [RingHom.mem_ker] at hp
            have hdecomp : p - MvPolynomial.eval₂ MvPolynomial.C
                (Fin.lastCases 0 (fun j : Fin (k + 1) => (MvPolynomial.X j.castSucc :
                  MvPolynomial (Fin (k + 2)) R))) p ∈ Ideal.span {X_last} := by
              clear hp
              induction p using MvPolynomial.induction_on with
              | C r => simp
              | add p₁ p₂ ih₁ ih₂ =>
                have : (p₁ + p₂) - MvPolynomial.eval₂ MvPolynomial.C
                    (Fin.lastCases 0 (fun j : Fin (k + 1) => (MvPolynomial.X j.castSucc :
                      MvPolynomial (Fin (k + 2)) R))) (p₁ + p₂) =
                    (p₁ - MvPolynomial.eval₂ MvPolynomial.C
                      (Fin.lastCases 0 (fun j : Fin (k + 1) => (MvPolynomial.X j.castSucc :
                        MvPolynomial (Fin (k + 2)) R))) p₁) +
                    (p₂ - MvPolynomial.eval₂ MvPolynomial.C
                      (Fin.lastCases 0 (fun j : Fin (k + 1) => (MvPolynomial.X j.castSucc :
                        MvPolynomial (Fin (k + 2)) R))) p₂) := by
                  rw [MvPolynomial.eval₂_add]; ring
                rw [this]; exact Ideal.add_mem _ ih₁ ih₂
              | mul_X p j ih =>
                refine Fin.lastCases ?_ ?_ j
                · rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
                  simp only [Fin.lastCases_last, mul_zero, sub_zero]
                  exact Ideal.mul_mem_left _ p (Ideal.subset_span rfl)
                · intro j'
                  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
                  simp only [Fin.lastCases_castSucc]
                  have : p * MvPolynomial.X j'.castSucc - MvPolynomial.eval₂ MvPolynomial.C
                      (Fin.lastCases 0 (fun j : Fin (k + 1) => (MvPolynomial.X j.castSucc :
                        MvPolynomial (Fin (k + 2)) R))) p * MvPolynomial.X j'.castSucc =
                      (p - MvPolynomial.eval₂ MvPolynomial.C
                        (Fin.lastCases 0 (fun j : Fin (k + 1) => (MvPolynomial.X j.castSucc :
                          MvPolynomial (Fin (k + 2)) R))) p) * MvPolynomial.X j'.castSucc := by ring
                  rw [this]; exact Ideal.mul_mem_right _ _ ih
            let evSec : MvPolynomial (Fin (k + 1)) R →ₐ[R] MvPolynomial (Fin (k + 2)) R :=
              MvPolynomial.aeval (fun j => MvPolynomial.X j.castSucc)
            have hzero : MvPolynomial.eval₂ MvPolynomial.C
                (Fin.lastCases 0 (fun j : Fin (k + 1) => (MvPolynomial.X j.castSucc :
                  MvPolynomial (Fin (k + 2)) R))) p = 0 := by
              have hcomp : evSec.comp (MvPolynomial.aeval (Fin.lastCases
                  (0 : MvPolynomial (Fin (k + 1)) R) MvPolynomial.X) :
                  MvPolynomial (Fin (k + 2)) R →ₐ[R] MvPolynomial (Fin (k + 1)) R) =
                  MvPolynomial.aeval (Fin.lastCases 0 (fun j : Fin (k + 1) =>
                    (MvPolynomial.X j.castSucc : MvPolynomial (Fin (k + 2)) R))) := by
                apply MvPolynomial.algHom_ext
                intro j
                refine Fin.lastCases ?_ ?_ j <;> simp [evSec]
              have h1 := congrArg (fun g => g p) hcomp
              have hp' : (MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin (k + 1)) R)
                  MvPolynomial.X) : MvPolynomial (Fin (k + 2)) R →ₐ[R]
                  MvPolynomial (Fin (k + 1)) R) p = 0 := by
                change (MvPolynomial.aeval _).toRingHom p = 0
                rw [← hF_eq]; exact hp
              change evSec ((MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin (k + 1)) R)
                  MvPolynomial.X) : MvPolynomial (Fin (k + 2)) R →ₐ[R]
                  MvPolynomial (Fin (k + 1)) R) p) =
                MvPolynomial.eval₂ MvPolynomial.C (Fin.lastCases 0 (fun j : Fin (k + 1) =>
                  (MvPolynomial.X j.castSucc : MvPolynomial (Fin (k + 2)) R))) p at h1
              rw [hp', map_zero] at h1
              exact h1.symm
            have hmem_span : p ∈ Ideal.span {X_last} := by simpa [hzero] using hdecomp
            exact (Ideal.span_singleton_le_iff_mem _).mpr hXlast_mem hmem_span
          let I' : HomogeneousIdeal 𝒜k :=
            HomogeneousIdeal.map F (f_i q_var).asHomogeneousIdeal
          have : (f_i q_var).asHomogeneousIdeal.toIdeal.IsPrime := (f_i q_var).isPrime
          have hI'_prime : I'.toIdeal.IsPrime := by
            rw [HomogeneousIdeal.toIdeal_map]
            exact Ideal.map_isPrime_of_surjective hι_surj hker_le
          have hI'_irrel : ¬ HomogeneousIdeal.irrelevant 𝒜k ≤ I' := by
            intro hle
            have hcov : f_i q_var ∈ ⨆ l : Fin (k + 2),
                AlgebraicGeometry.Proj.basicOpen 𝒜k1 (MvPolynomial.X l) := by
              rw [Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top R (k + 1)]
              trivial
            obtain ⟨l, hl⟩ : ∃ l : Fin (k + 2),
                f_i q_var ∈ AlgebraicGeometry.Proj.basicOpen 𝒜k1 (MvPolynomial.X l) := by
              simpa using hcov
            refine Fin.lastCases ?_ ?_ l hl
            · intro hlast
              exact hlast hXlast_mem
            · intro j' hj'
              have hXj'_irrel : (MvPolynomial.X j' : MvPolynomial (Fin (k + 1)) R) ∈
                  HomogeneousIdeal.irrelevant 𝒜k := by
                rw [HomogeneousIdeal.mem_irrelevant_iff]
                have hmem1 := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one R k j'
                exact DirectSum.decompose_of_mem_ne 𝒜k hmem1 (one_ne_zero : (1 : ℕ) ≠ 0)
              have hmemI' : (MvPolynomial.X j' : MvPolynomial (Fin (k + 1)) R) ∈ I'.toIdeal :=
                hle hXj'_irrel
              have hFX : F (MvPolynomial.X j'.castSucc) = MvPolynomial.X j' := by
                change F.toRingHom (MvPolynomial.X j'.castSucc) = MvPolynomial.X j'
                rw [hF_eq]; simp
              have hcomap : (MvPolynomial.X j'.castSucc : MvPolynomial (Fin (k + 2)) R) ∈
                  Ideal.comap F.toRingHom
                    (Ideal.map F.toRingHom (f_i q_var).asHomogeneousIdeal.toIdeal) := by
                rw [HomogeneousIdeal.toIdeal_map] at hmemI'
                rw [Ideal.mem_comap]
                exact hFX ▸ hmemI'
              rw [Ideal.comap_map_of_surjective F.toRingHom hι_surj] at hcomap
              exact hj' ((sup_le le_rfl hker_le) hcomap)
          let w : Pk := ⟨I', hI'_prime, hI'_irrel⟩
          refine ⟨w, ?_⟩
          apply ProjectiveSpectrum.ext
          apply HomogeneousIdeal.toIdeal_injective
          change Ideal.comap F.toRingHom (Ideal.map F.toRingHom (f_i q_var).asHomogeneousIdeal.toIdeal) =
            (f_i q_var).asHomogeneousIdeal.toIdeal
          rw [Ideal.comap_map_of_surjective F.toRingHom hι_surj]
          exact sup_eq_left.mpr hker_le
        obtain ⟨w, hw⟩ := hq_var_in_range
        have hspec1 : genericPoint Pk ⤳ w := genericPoint_specializes w
        have hspec2 : ι_sch (genericPoint Pk) ⤳ f_i q_var := by
          rw [← hw]
          exact hspec1.map ι_sch.continuous
        have hspec3 : q_hyp ⤳ q_var := by
          rw [← (inferInstance : IsOpenImmersion f_i).base_open.isInducing.specializes_iff]
          exact hq_hyp.symm ▸ hspec2
        have hge_ideal : q_hyp.asIdeal ≤ q_var.asIdeal :=
          (PrimeSpectrum.le_iff_specializes _ _).mpr hspec3
        exact PrimeSpectrum.ext (le_antisymm hle_ideal hge_ideal)
      -- Now evaluate `(Spec A).ord (germToFunctionField ⊤ (ΓSpecIso.inv var)) q`!
      by_cases hco : Order.coheight q = 1
      · have : q.asIdeal.IsPrime := q.isPrime
        by_cases hmem : var ∈ q.asIdeal
        · -- `⊥ < P_var ≤ q.asIdeal` with `coheight q = 1` forces `q = q_var`!
          have hq_eq_var : q = q_var := by
            have hle : q_var.asIdeal ≤ q.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr hmem
            apply PrimeSpectrum.ext
            refine le_antisymm ?_ hle
            by_contra hnot
            have hlt : q_var.asIdeal < q.asIdeal := lt_of_le_of_ne hle (fun h => hnot (le_of_eq h.symm))
            have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime q.asIdeal) := by
              let p0 : PrimeSpectrum (Localization.AtPrime q.asIdeal) := ⟨⊥, Ideal.isPrime_bot⟩
              let p1 : PrimeSpectrum (Localization.AtPrime q.asIdeal) :=
                ⟨Ideal.map (algebraMap A _) q_var.asIdeal,
                  IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl _ q_var.asIdeal
                    hP_var_prime (Set.disjoint_left.mpr fun a ha1 ha2 => ha1 (hle ha2))⟩
              let p2 : PrimeSpectrum (Localization.AtPrime q.asIdeal) :=
                ⟨IsLocalRing.maximalIdeal _, (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩
              have h01 : p0 < p1 := by
                change p0.asIdeal < p1.asIdeal
                refine lt_of_le_of_ne bot_le fun h => ?_
                have hmem1 : algebraMap A (Localization.AtPrime q.asIdeal) var ∈ p1.asIdeal :=
                  Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
                rw [← h, Ideal.mem_bot] at hmem1
                have hinj := IsLocalization.injective (Localization.AtPrime q.asIdeal)
                  (M := q.asIdeal.primeCompl)
                  (fun a ha => mem_nonZeroDivisors_of_ne_zero fun ha0 => ha (ha0 ▸ q.asIdeal.zero_mem))
                exact MvPolynomial.X_ne_zero _ (hinj (hmem1.trans (map_zero _).symm))
              have h12 : p1 < p2 := by
                change p1.asIdeal < p2.asIdeal
                refine lt_of_le_of_ne ?_ ?_
                · change Ideal.map (algebraMap A _) q_var.asIdeal ≤
                    IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal)
                  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q.asIdeal]
                  exact Ideal.map_mono hle
                · intro h
                  have hcomap : Ideal.comap (algebraMap A (Localization.AtPrime q.asIdeal)) p1.asIdeal =
                      Ideal.comap (algebraMap A (Localization.AtPrime q.asIdeal)) p2.asIdeal :=
                    congrArg (Ideal.comap (algebraMap A _)) h
                  have hcomap1 : Ideal.comap (algebraMap A (Localization.AtPrime q.asIdeal)) p1.asIdeal =
                      q_var.asIdeal :=
                    IsLocalization.under_map_of_isPrime_disjoint (M := q.asIdeal.primeCompl)
                      (S := Localization.AtPrime q.asIdeal) hP_var_prime
                      (Set.disjoint_left.mpr fun a ha1 ha2 => ha1 (hle ha2))
                  have hcomap2 : Ideal.comap (algebraMap A (Localization.AtPrime q.asIdeal)) p2.asIdeal =
                      q.asIdeal := by
                    change Ideal.comap (algebraMap A (Localization.AtPrime q.asIdeal))
                      (IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal)) = q.asIdeal
                    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q.asIdeal]
                    exact IsLocalization.under_map_of_isPrime_disjoint (M := q.asIdeal.primeCompl)
                      (S := Localization.AtPrime q.asIdeal) q.isPrime disjoint_compl_left
                  exact hlt.ne ((hcomap1.symm.trans hcomap).trans hcomap2)
              let s : LTSeries (PrimeSpectrum (Localization.AtPrime q.asIdeal)) :=
                { length := 2
                  toFun := fun j => match j with | 0 => p0 | 1 => p1 | 2 => p2
                  step := fun j => by fin_cases j; exact h01; exact h12 }
              exact Order.LTSeries.length_le_krullDim s
            have hst : ringKrullDim ((Spec (CommRingCat.of A)).presheaf.stalk q) =
                ringKrullDim (Localization.AtPrime q.asIdeal) :=
              ringKrullDim_eq_of_ringEquiv
                (Spec.stalkIso (CommRingCat.of A) q).commRingCatIsoToRingEquiv
            rw [← hst, AlgebraicGeometry.ringKrullDim_stalk_eq_coheight q, hco] at h2
            exact absurd (WithBot.coe_le_coe.mp h2) (by decide)
          subst hq_eq_var
          rw [hf_q_var]
          simp only [↓reduceIte]
          rw [← AlgebraicGeometry.Scheme.algebraMap_germ_eq_germToFunctionField
              (Spec (CommRingCat.of A)) (U := ⊤) (x := q_var) trivial]
          refine TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_one hco specializes_rfl ?_
          have hst_id : ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes
              (specializes_rfl : q_var ⤳ q_var)).hom = RingHom.id _ := by
            simp [TopCat.Presheaf.stalkSpecializes_refl]
          rw [hst_id, Ideal.comap_id]
          let eSt := (Spec.stalkIso (CommRingCat.of A) q_var).commRingCatIsoToRingEquiv
          have hmap_var : eSt ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q_var trivial
              ((Scheme.ΓSpecIso (CommRingCat.of A)).inv var)) =
              algebraMap A (Localization.AtPrime q_var.asIdeal) var := by
            have h1 := congrArg (fun f => f.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv var))
              (Spec.germ_stalkMapIso_hom (R := CommRingCat.of A) q_var)
            have h2 : (Scheme.ΓSpecIso (CommRingCat.of A)).hom
                ((Scheme.ΓSpecIso (CommRingCat.of A)).inv var) = var :=
              congrArg (fun f => f.hom var)
                (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id
            exact h1.trans (congrArg (algebraMap A (Localization.AtPrime q_var.asIdeal)) h2)
          have hmax_loc : IsLocalRing.maximalIdeal (Localization.AtPrime q_var.asIdeal) =
              Ideal.span {algebraMap A (Localization.AtPrime q_var.asIdeal) var} := by
            rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q_var.asIdeal]
            change Ideal.map (algebraMap A _) (Ideal.span {var}) = _
            rw [Ideal.map_span, Set.image_singleton]
          have hmax_st : Ideal.map eSt.toRingHom
              (IsLocalRing.maximalIdeal ((Spec (CommRingCat.of A)).presheaf.stalk q_var)) =
              IsLocalRing.maximalIdeal (Localization.AtPrime q_var.asIdeal) :=
            IsLocalRing.map_maximalIdeal_of_surjective eSt.toRingHom eSt.surjective
          let gVar := (Spec (CommRingCat.of A)).presheaf.germ ⊤ q_var trivial
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv var)
          have hmap_eq : Ideal.map eSt.toRingHom
              (IsLocalRing.maximalIdeal ((Spec (CommRingCat.of A)).presheaf.stalk q_var)) =
              Ideal.map eSt.toRingHom (Ideal.span {gVar}) := by
            rw [hmax_st, hmax_loc, Ideal.map_span, Set.image_singleton]
            exact congrArg (fun z => Ideal.span {z}) hmap_var.symm
          have hboth := congrArg (Ideal.map eSt.symm.toRingHom) hmap_eq
          have hcomp : eSt.symm.toRingHom.comp eSt.toRingHom = RingHom.id _ :=
            RingHom.ext eSt.symm_apply_apply
          simpa only [Ideal.map_map, hcomp, Ideal.map_id] using hboth
        · -- `var ∉ q.asIdeal` -> `q ≠ q_var`, so `f_i q ≠ ι_sch (genericPoint Pk)`, and `ord = 0`.
          have hne : f_i q ≠ ι_sch (genericPoint Pk) := by
            rw [← hf_q_var]
            intro h
            have hqq : q = q_var := (inferInstance : IsOpenImmersion f_i).base_open.injective h
            exact hmem (hqq ▸ Ideal.subset_span rfl)
          simp only [hne, ↓reduceIte]
          rw [← AlgebraicGeometry.Scheme.algebraMap_germ_eq_germToFunctionField
              (Spec (CommRingCat.of A)) (U := ⊤) (x := q) trivial]
          let eSt := (Spec.stalkIso (CommRingCat.of A) q).commRingCatIsoToRingEquiv
          have hmap_var : eSt ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial
              ((Scheme.ΓSpecIso (CommRingCat.of A)).inv var)) =
              algebraMap A (Localization.AtPrime q.asIdeal) var := by
            have h1 := congrArg (fun f => f.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv var))
              (Spec.germ_stalkMapIso_hom (R := CommRingCat.of A) q)
            have h2 : (Scheme.ΓSpecIso (CommRingCat.of A)).hom
                ((Scheme.ΓSpecIso (CommRingCat.of A)).inv var) = var :=
              congrArg (fun f => f.hom var)
                (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id
            exact h1.trans (congrArg (algebraMap A (Localization.AtPrime q.asIdeal)) h2)
          have hunit_e : IsUnit (eSt ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial
              ((Scheme.ΓSpecIso (CommRingCat.of A)).inv var))) := by
            rw [hmap_var]
            exact IsLocalization.map_units (Localization.AtPrime q.asIdeal)
              (⟨var, hmem⟩ : q.asIdeal.primeCompl)
          have hunit_g : IsUnit ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial
              ((Scheme.ΓSpecIso (CommRingCat.of A)).inv var)) :=
            (isUnit_map_iff eSt _).mp hunit_e
          rw [TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff hco specializes_rfl
              hunit_g.ne_zero]
          have hst_id : ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes
              (specializes_rfl : q ⤳ q)).hom = RingHom.id _ := by
            simp [TopCat.Presheaf.stalkSpecializes_refl]
          rw [hst_id, Ideal.comap_id]
          exact IsLocalRing.notMem_maximalIdeal.mpr hunit_g
      · -- `Order.coheight q ≠ 1` -> `q ≠ q_var`, so `f_i q ≠ ι_sch (genericPoint Pk)`, and `ord = 0`.
        have hne : f_i q ≠ ι_sch (genericPoint Pk) := by
          rw [← hf_q_var]
          intro h
          have hqq : q = q_var := (inferInstance : IsOpenImmersion f_i).base_open.injective h
          exact hco (hqq ▸ hq_var_coheight)
        simp only [hne, ↓reduceIte]
        exact Scheme.ord_eq_zero_of_coheight_neq_one hco _
  -- Finish by combining `hCap_eq_div` and `hDiv_eq_cycle` with the degree cast `hdeg`.
  rw [hCap_eq_div]
  have hcast_cc : ∀ {a b : ℤ} (hab : a = b)
      (c : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Pk1 a),
      cast (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup Pk1) hab)
        (TauCeti.AlgebraicGeometry.Chow.cycleClass c) =
      TauCeti.AlgebraicGeometry.Chow.cycleClass
        ⟨(c : AlgebraicGeometry.AlgebraicCycle Pk1 ℤ), hab ▸ c.2⟩ := by
    intro a b hab c; cases hab; rfl
  rw [hcast_cc hdeg]
  congr 1
  exact Subtype.ext hDiv_eq_cycle

end HodgeAtoms.Stack
