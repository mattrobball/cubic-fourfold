module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_gen_affine_framed.common
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_gen_affine_framed.proj_space_setup
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_gen_affine_framed.proj_space_hyperplane_cap
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

public section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Inductive projective-space cap formula: for every `k : ℕ` and every Cartesian line bundle `M`
on `Stack(ℙ^k_V)` whose scheme realization is isomorphic to `𝒪(1)`, capping `[ℙ^k_V]` `k` times
with `c₁(M)` equals the pushforward along the coordinate point inclusion `j₀ : ℙ^0_V ⟶ ℙ^k_V` of
`[ℙ^0_V]`, and pushing `[ℙ^0_V]` down along `π₀ : ℙ^0_V ⟶ V` recovers `[V]`. -/
theorem segreZero_projSpace_ind_aux
    {K : Type u} [Field K]
    (V : Over (Spec (CommRingCat.of K))) (hVint : IsIntegral V.left) (hVaff : IsAffine V.left)
    (hV_lft : LocallyOfFiniteType V.hom)
    (hTV : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom))))
    (m : ℤ) (hm : 0 ≤ m)
    (WV : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom))))
    (hWVtop : WV.W.objects.prop = ⊤)
    (hWVdim : WV.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (hVdim_eq : topologicalKrullDim V.left = WithBot.some (Int.toNat m : ℕ∞))
    (k : ℕ) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (k + 1)) (R := Γ(V.left, ⊤))
    letI := MvPolynomial.gradedAlgebra (σ := Fin 1) (R := Γ(V.left, ⊤))
    let Pk := AlgebraicGeometry.Proj
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) k)
    let P0 := AlgebraicGeometry.Proj
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0)
    let fPk : Pk ⟶ Spec (CommRingCat.of K) :=
      AlgebraicGeometry.Proj.toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) k) ≫
      V.left.isoSpec.inv ≫ V.hom
    let fP0 : P0 ⟶ Spec (CommRingCat.of K) :=
      AlgebraicGeometry.Proj.toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0) ≫
      V.left.isoSpec.inv ≫ V.hom
    let SV := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom))
    let SPk := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPk))
    let SP0 := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fP0))
    let πk : StackOver.Hom SPk SV :=
      StackOver.ofAlgSpaceMap (Over.homMk
        (AlgSpace.ofScheme.map
          (AlgebraicGeometry.Proj.toSpecCoeff
              (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) k) ≫
            V.left.isoSpec.inv))
        (by
          change AlgSpace.ofScheme.map _ ≫ AlgSpace.ofScheme.map V.hom = AlgSpace.ofScheme.map fPk
          rw [← AlgSpace.ofScheme.map_comp, Category.assoc]))
    let π0 : StackOver.Hom SP0 SV :=
      StackOver.ofAlgSpaceMap (Over.homMk
        (AlgSpace.ofScheme.map
          (AlgebraicGeometry.Proj.toSpecCoeff
              (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0) ≫
            V.left.isoSpec.inv))
        (by
          change AlgSpace.ofScheme.map _ ≫ AlgSpace.ofScheme.map V.hom = AlgSpace.ofScheme.map fP0
          rw [← AlgSpace.ofScheme.map_comp, Category.assoc]))
    ∃ (hSPk : IsDeligneMumford SPk.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack SPk ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack SPk)
      (hSP0 : IsDeligneMumford SP0.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack SP0 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack SP0)
      (WPk : IntegralClosedSubstack SPk) (hWPk_top : WPk.W.objects.prop = ⊤)
      (hWPk_dim : WPk.dimension = WithBot.some (Int.toNat (m + (k : ℤ)) : ℕ∞))
      (WP0 : IntegralClosedSubstack SP0) (hWP0_top : WP0.W.objects.prop = ⊤)
      (hWP0_dim : WP0.dimension = WithBot.some (Int.toNat (m + ((0 : ℕ) : ℤ)) : ℕ∞))
      (j0 : StackOver.Hom SP0 SPk) (hj0_proper : IsProperMorphismDMStacks hSP0 hSPk j0)
      (hπ0_proper : IsProperMorphismDMStacks hSP0 hTV π0),
      (show SP0.toOver ⟶ SV.toOver from j0 ≫ πk) = π0 ∧
      (cast (congrArg (rationalChowGroup SV.X) (by simp : m + ((0 : ℕ) : ℤ) = m))
          (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hSP0 hTV π0 hπ0_proper
            ((rationalChowQuotientComparison SP0 hSP0 (m + ((0 : ℕ) : ℤ))).exists.choose
              (Submodule.Quotient.mk (Finsupp.single ⟨WP0, hWP0_dim, by omega⟩ (1 : ℚ))))) =
        (rationalChowQuotientComparison SV hTV m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ)))) ∧
      ∀ (M : StackFiniteLocallyFreeModule SPk.X)
        (hM_rank : ∀ x (t : x.base), (M.pullback x).rank t = 1)
        (_eM : Nonempty ((M.pullback (⟨Pk, ⟨⟨𝟙 Pk⟩⟩⟩ : SPk.X.toSchPseudofunctor.CoGrothendieck)).obj ≅
          AlgebraicGeometry.Proj.twistingSheaf
            (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) k) 1)),
        let L := stackFiniteLocallyFree_toEtale M
        letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf SPk.X.toSchPseudofunctor) L :=
          etaleModuleHasRank_one_isInvertible L
            (stackFiniteLocallyFree_toEtale_hasRank hSPk.1 M 1 hM_rank)
        firstChernChowOperationIter SPk hSPk L k (m + (k : ℤ))
            ((rationalChowQuotientComparison SPk hSPk (m + (k : ℤ))).exists.choose
              (Submodule.Quotient.mk (Finsupp.single ⟨WPk, hWPk_dim, by omega⟩ (1 : ℚ)))) =
          cast (congrArg (rationalChowGroup SPk.X)
              (by omega : m + ((0 : ℕ) : ℤ) = m + (k : ℤ) - (k : ℤ)))
            (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hSP0 hSPk j0 hj0_proper
              ((rationalChowQuotientComparison SP0 hSP0 (m + ((0 : ℕ) : ℤ))).exists.choose
                (Submodule.Quotient.mk (Finsupp.single ⟨WP0, hWP0_dim, by omega⟩ (1 : ℚ))))) := by
  classical
  have : IsDomain Γ(V.left, ⊤) := inferInstance
  let SV := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom))
  let Pk : ℕ → Scheme.{u} := fun n =>
    AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n)
  let fPk : ∀ n : ℕ, Pk n ⟶ Spec (CommRingCat.of K) := fun n =>
    AlgebraicGeometry.Proj.toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n) ≫
      V.left.isoSpec.inv ≫ V.hom
  let SPk : ℕ → StackOver (Spec (CommRingCat.of K)) := fun n =>
    StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (fPk n)))
  let πk : ∀ n : ℕ, StackOver.Hom (SPk n) SV := fun n =>
    StackOver.ofAlgSpaceMap (Over.homMk
      (AlgSpace.ofScheme.map
        (AlgebraicGeometry.Proj.toSpecCoeff
            (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n) ≫
          V.left.isoSpec.inv))
      (by
        change AlgSpace.ofScheme.map _ ≫ AlgSpace.ofScheme.map V.hom =
          AlgSpace.ofScheme.map (fPk n)
        rw [← AlgSpace.ofScheme.map_comp, Category.assoc]))
  obtain ⟨hSPk, WPk_obj, hWPk_top, hWPk_dim, hπ0_proper, hBase0⟩ :=
    segreZero_projSpace_setup_aux V hVint hVaff hV_lft hTV m hm WV hWVtop hWVdim hVdim_eq
  let WPk_class : ∀ n : ℕ, rationalChowGroup (SPk n).X (m + (n : ℤ)) := fun n =>
    (rationalChowQuotientComparison (SPk n) (hSPk n) (m + (n : ℤ))).exists.choose
      (Submodule.Quotient.mk (Finsupp.single ⟨WPk_obj n, hWPk_dim n, by omega⟩ (1 : ℚ)))
  -- Explicit coordinate hyperplane graded homomorphisms `Fk n : polyGrading (n + 1) →+*ᵍ polyGrading n`.
  let evk : ∀ n : ℕ, MvPolynomial (Fin (n + 2)) Γ(V.left, ⊤) →ₐ[Γ(V.left, ⊤)]
      MvPolynomial (Fin (n + 1)) Γ(V.left, ⊤) := fun n =>
    MvPolynomial.aeval (Fin.lastCases 0 MvPolynomial.X)
  let evSeck : ∀ n : ℕ, MvPolynomial (Fin (n + 1)) Γ(V.left, ⊤) →ₐ[Γ(V.left, ⊤)]
      MvPolynomial (Fin (n + 2)) Γ(V.left, ⊤) := fun n =>
    MvPolynomial.aeval (fun i => MvPolynomial.X i.castSucc)
  have hevk_leftInv : ∀ n : ℕ, Function.LeftInverse (evk n) (evSeck n) := by
    intro n p
    have hcomp : (evk n).comp (evSeck n) = AlgHom.id Γ(V.left, ⊤) _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [evk, evSeck]
    exact congrArg (fun f => f p) hcomp
  let Fk : ∀ n : ℕ,
      Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (n + 1) →+*ᵍ
        Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n := fun n =>
    { toRingHom := (evk n).toRingHom
      map_mem := by
        intro d p hp
        change MvPolynomial.IsHomogeneous (evk n p) d
        rw [show evk n p =
          MvPolynomial.eval₂ MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X) p from rfl]
        have hhom : ∀ i : Fin (n + 2),
            MvPolynomial.IsHomogeneous
              ((Fin.lastCases 0 MvPolynomial.X :
                Fin (n + 2) → MvPolynomial (Fin (n + 1)) Γ(V.left, ⊤)) i) 1 := by
          intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa using MvPolynomial.isHomogeneous_zero (Fin (n + 1)) Γ(V.left, ⊤) 1
          · intro j
            simpa using MvPolynomial.isHomogeneous_X Γ(V.left, ⊤) j
        have := MvPolynomial.IsHomogeneous.eval₂ hp MvPolynomial.C
          (Fin.lastCases (0 : MvPolynomial (Fin (n + 1)) Γ(V.left, ⊤)) MvPolynomial.X)
          (fun r => MvPolynomial.isHomogeneous_C _ r) hhom
        simpa using this }
  have hFkirrel : ∀ n : ℕ,
      HomogeneousIdeal.irrelevant
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n) ≤
        HomogeneousIdeal.map (Fk n)
          (HomogeneousIdeal.irrelevant
            (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (n + 1))) := by
    intro n p hp
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hp
    have hdecomp : p = ∑ i ∈ (DirectSum.decompose
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n) p).support,
        (DirectSum.decompose
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n) p i :
          MvPolynomial (Fin (n + 1)) Γ(V.left, ⊤)) :=
      (DirectSum.sum_support_decompose _ p).symm
    rw [hdecomp]
    refine Submodule.sum_mem _ fun d _ => ?_
    by_cases hd : d = 0
    · subst hd
      have hz : (DirectSum.decompose
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n) p 0 :
          MvPolynomial (Fin (n + 1)) Γ(V.left, ⊤)) = 0 := hp
      rw [hz]; exact Submodule.zero_mem _
    · let q := DirectSum.decompose
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n) p d
      have hmem : evSeck n q.1 ∈
          Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (n + 1) d := by
        change MvPolynomial.IsHomogeneous (evSeck n q.1) d
        rw [show evSeck n q.1 = MvPolynomial.eval₂ MvPolynomial.C
          (fun j => (MvPolynomial.X j.castSucc : MvPolynomial (Fin (n + 2)) Γ(V.left, ⊤))) q.1
          from rfl]
        have := MvPolynomial.IsHomogeneous.eval₂ q.2 MvPolynomial.C
          (fun j => (MvPolynomial.X j.castSucc : MvPolynomial (Fin (n + 2)) Γ(V.left, ⊤)))
          (fun r => MvPolynomial.isHomogeneous_C _ r)
          (fun j => MvPolynomial.isHomogeneous_X Γ(V.left, ⊤) j.castSucc)
        simpa using this
      have hq_irrel : evSeck n q.1 ∈
          HomogeneousIdeal.irrelevant
            (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (n + 1)) := by
        rw [HomogeneousIdeal.mem_irrelevant_iff]
        exact DirectSum.decompose_of_mem_ne _ hmem hd
      have hF_evSec : Fk n (evSeck n q.1) = q.1 := hevk_leftInv n q.1
      rw [← hF_evSec]
      exact Ideal.mem_map_of_mem (Fk n).toRingHom hq_irrel
  let ιk_sch : ∀ n : ℕ, Pk n ⟶ Pk (n + 1) :=
    fun n => AlgebraicGeometry.Proj.map (Fk n) (hFkirrel n)
  have hιk_closed : ∀ n : ℕ, AlgebraicGeometry.IsClosedImmersion (ιk_sch n) := fun n =>
    AlgebraicGeometry.Proj.isClosedImmersion_map_of_surjective (Fk n) (hFkirrel n)
      (hevk_leftInv n).surjective
  have hιk_spec : ∀ n : ℕ,
      ιk_sch n ≫ AlgebraicGeometry.Proj.toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (n + 1)) =
      AlgebraicGeometry.Proj.toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n) := fun n =>
    AlgebraicGeometry.Proj.map_toSpecCoeff _ (Fk n) (hFkirrel n) fun r => by
      apply Subtype.ext
      exact MvPolynomial.aeval_C _ r
  let ιk : ∀ n : ℕ, StackOver.Hom (SPk n) (SPk (n + 1)) := fun n =>
    StackOver.ofAlgSpaceMap (Over.homMk (AlgSpace.ofScheme.map (ιk_sch n))
      (by
        change AlgSpace.ofScheme.map (ιk_sch n) ≫ AlgSpace.ofScheme.map (fPk (n + 1)) =
          AlgSpace.ofScheme.map (fPk n)
        rw [← AlgSpace.ofScheme.map_comp]
        congr 1
        dsimp [fPk]
        rw [← Category.assoc, hιk_spec n]))
  have hιk_proper : ∀ n : ℕ, IsProperMorphismDMStacks (hSPk n) (hSPk (n + 1)) (ιk n) := by
    intro n
    have : AlgebraicGeometry.IsClosedImmersion (ιk_sch n) := hιk_closed n
    have : IsFinite (ιk_sch n) := inferInstance
    exact segreZero_repFin_proper_of_scheme_aux (X := Over.mk (fPk n)) (Y := Over.mk (fPk (n + 1)))
      (hSPk n) (hSPk (n + 1)) (ιk_sch n) (ιk n) (StackOver.ofAlgSpaceMap_left _)
  have hιk_comp : ∀ n : ℕ,
      (show (SPk n).toOver ⟶ SV.toOver from ιk n ≫ πk (n + 1)) = πk n := by
    intro n
    apply Over.OverMorphism.ext
    change (ιk n).left.vcomp (πk (n + 1)).left = (πk n).left
    rw [StackOver.ofAlgSpaceMap_left, StackOver.ofAlgSpaceMap_left,
      StackOver.ofAlgSpaceMap_left]
    refine (ofPresheafHom_comp_algSpace
      (A := AlgSpace.ofScheme.obj (Pk n))
      (B := AlgSpace.ofScheme.obj (Pk (n + 1)))
      (C := AlgSpace.ofScheme.obj V.left)
      ((AlgSpace.ofScheme.map (ιk_sch n)).hom)
      ((AlgSpace.ofScheme.map
        (AlgebraicGeometry.Proj.toSpecCoeff
            (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (n + 1)) ≫
          V.left.isoSpec.inv)).hom)).symm.trans ?_
    congr 1
    dsimp [πk, Over.homMk]
    rw [AlgSpace.ofScheme_map_hom, AlgSpace.ofScheme_map_hom, AlgSpace.ofScheme_map_hom]
    exact (yoneda.map_comp _ _).symm.trans
      (congrArg yoneda.map (by rw [← Category.assoc, hιk_spec n]))
  -- Degree-cast and iterated-Chern peeling helpers.
  have hcastIter : ∀ {X : StackOver (Spec (CommRingCat.of K))}
      (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L]
      (e : ℕ) {a b : ℤ} (h : a = b) (x : rationalChowGroup X.X a),
      firstChernChowOperationIter X hX L e b (cast (congrArg (rationalChowGroup X.X) h) x) =
        cast (congrArg (rationalChowGroup X.X) (congrArg (fun z => z - (e : ℤ)) h))
          (firstChernChowOperationIter X hX L e a x) := by
    intro X hX L _ e a b h x; cases h; rfl
  have hcastPush : ∀ {X Y : StackOver (Spec (CommRingCat.of K))}
      (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
      {a b : ℤ} (h : a = b) (x : rationalChowGroup X.X a),
      chowProperPushforward K b hX hY p hp (cast (congrArg (rationalChowGroup X.X) h) x) =
        cast (congrArg (rationalChowGroup Y.X) h) (chowProperPushforward K a hX hY p hp x) := by
    intro X Y hX hY p hp a b h x; cases h; rfl
  have hcastMerge : ∀ {X : StackOver (Spec (CommRingCat.of K))} {a b c : ℤ}
      (h₁ : a = b) (h₂ : b = c) (x : rationalChowGroup X.X a),
      cast (congrArg (rationalChowGroup X.X) h₂)
          (cast (congrArg (rationalChowGroup X.X) h₁) x) =
        cast (congrArg (rationalChowGroup X.X) (h₁.trans h₂)) x := by
    intro X a b c h₁ h₂ x; cases h₁; cases h₂; rfl
  have hiter_peel : ∀ {X : StackOver (Spec (CommRingCat.of K))}
      (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L]
      (e : ℕ) (a : ℤ) (x : rationalChowGroup X.X a),
      firstChernChowOperationIter X hX L (e + 1) a x =
        cast (congrArg (rationalChowGroup X.X)
            (by push_cast; omega : a - 1 - (e : ℤ) = a - ((e + 1 : ℕ) : ℤ)))
          (firstChernChowOperationIter X hX L e (a - 1)
            (firstChernChowOperation X hX L a x)) := by
    intro X hX L _ e
    have hrec : ∀ {p q : ℤ} (hpq : p = q) (y : rationalChowGroup X.X p),
        (@Eq.rec ℤ p (fun r _ => rationalChowGroup X.X p →ₗ[ℚ] rationalChowGroup X.X r)
          LinearMap.id q hpq) y =
          cast (congrArg (rationalChowGroup X.X) hpq) y := by
      intro p q hpq y; subst hpq; rfl
    have hcastOp : ∀ {p q : ℤ} (hpq : p = q) (y : rationalChowGroup X.X p),
        firstChernChowOperation X hX L q (cast (congrArg (rationalChowGroup X.X) hpq) y) =
          cast (congrArg (rationalChowGroup X.X) (congrArg (fun z => z - 1) hpq))
            (firstChernChowOperation X hX L p y) := by
      intro p q hpq y; cases hpq; rfl
    induction e with
    | zero =>
      intro a x
      have h0 : a = a - ((0 : ℕ) : ℤ) := by simp
      have h1 : a - ((0 : ℕ) : ℤ) - 1 = a - ((1 : ℕ) : ℤ) := by push_cast; omega
      have h2 : a - 1 = a - 1 - ((0 : ℕ) : ℤ) := by simp
      have h3 : a - 1 - ((0 : ℕ) : ℤ) = a - ((1 : ℕ) : ℤ) := by push_cast; omega
      have hLHS : firstChernChowOperationIter X hX L 1 a x =
          cast (congrArg (rationalChowGroup X.X) h1)
            (firstChernChowOperation X hX L (a - ((0 : ℕ) : ℤ))
              (cast (congrArg (rationalChowGroup X.X) h0) x)) := by
        change (@Eq.rec ℤ (a - ((0 : ℕ) : ℤ) - 1)
            (fun r _ => rationalChowGroup X.X (a - ((0 : ℕ) : ℤ) - 1) →ₗ[ℚ] rationalChowGroup X.X r)
            LinearMap.id (a - ((1 : ℕ) : ℤ)) h1)
            (firstChernChowOperation X hX L (a - ((0 : ℕ) : ℤ))
              ((@Eq.rec ℤ a (fun r _ => rationalChowGroup X.X a →ₗ[ℚ] rationalChowGroup X.X r)
                LinearMap.id (a - ((0 : ℕ) : ℤ)) h0) x)) = _
        rw [hrec h1, hrec h0]
      have hRHS : firstChernChowOperationIter X hX L 0 (a - 1)
            (firstChernChowOperation X hX L a x) =
          cast (congrArg (rationalChowGroup X.X) h2)
            (firstChernChowOperation X hX L a x) := by
        change (@Eq.rec ℤ (a - 1)
            (fun r _ => rationalChowGroup X.X (a - 1) →ₗ[ℚ] rationalChowGroup X.X r)
            LinearMap.id (a - 1 - ((0 : ℕ) : ℤ)) h2)
            (firstChernChowOperation X hX L a x) = _
        exact hrec h2 _
      calc firstChernChowOperationIter X hX L 1 a x
          = cast (congrArg (rationalChowGroup X.X) h1)
              (firstChernChowOperation X hX L (a - ((0 : ℕ) : ℤ))
                (cast (congrArg (rationalChowGroup X.X) h0) x)) := hLHS
        _ = cast (congrArg (rationalChowGroup X.X) h1)
              (cast (congrArg (rationalChowGroup X.X) (congrArg (fun z => z - 1) h0))
                (firstChernChowOperation X hX L a x)) :=
            congrArg (cast (congrArg (rationalChowGroup X.X) h1)) (hcastOp h0 x)
        _ = cast (congrArg (rationalChowGroup X.X) ((congrArg (fun z => z - 1) h0).trans h1))
              (firstChernChowOperation X hX L a x) :=
            hcastMerge (congrArg (fun z => z - 1) h0) h1 _
        _ = cast (congrArg (rationalChowGroup X.X) (h2.trans h3))
              (firstChernChowOperation X hX L a x) := rfl
        _ = cast (congrArg (rationalChowGroup X.X) h3)
              (cast (congrArg (rationalChowGroup X.X) h2)
                (firstChernChowOperation X hX L a x)) :=
            (hcastMerge h2 h3 _).symm
        _ = cast (congrArg (rationalChowGroup X.X) h3)
              (firstChernChowOperationIter X hX L 0 (a - 1)
                (firstChernChowOperation X hX L a x)) :=
            congrArg (cast (congrArg (rationalChowGroup X.X) h3)) hRHS.symm
    | succ e ih =>
      intro a x
      have hA : a - ((e + 1 : ℕ) : ℤ) - 1 = a - ((e + 1 + 1 : ℕ) : ℤ) := by push_cast; omega
      have hB : a - 1 - (e : ℤ) = a - ((e + 1 : ℕ) : ℤ) := by push_cast; omega
      have hC : a - 1 - (e : ℤ) - 1 = a - 1 - ((e + 1 : ℕ) : ℤ) := by push_cast; omega
      have hD : a - 1 - ((e + 1 : ℕ) : ℤ) = a - ((e + 1 + 1 : ℕ) : ℤ) := by push_cast; omega
      have hL1 : firstChernChowOperationIter X hX L (e + 1 + 1) a x =
          cast (congrArg (rationalChowGroup X.X) hA)
            (firstChernChowOperation X hX L (a - ((e + 1 : ℕ) : ℤ))
              (firstChernChowOperationIter X hX L (e + 1) a x)) := by
        change (@Eq.rec ℤ (a - ((e + 1 : ℕ) : ℤ) - 1)
            (fun r _ => rationalChowGroup X.X (a - ((e + 1 : ℕ) : ℤ) - 1) →ₗ[ℚ]
              rationalChowGroup X.X r)
            LinearMap.id (a - ((e + 1 + 1 : ℕ) : ℤ)) hA) _ = _
        exact hrec hA _
      have hR1 : firstChernChowOperationIter X hX L (e + 1) (a - 1)
            (firstChernChowOperation X hX L a x) =
          cast (congrArg (rationalChowGroup X.X) hC)
            (firstChernChowOperation X hX L (a - 1 - (e : ℤ))
              (firstChernChowOperationIter X hX L e (a - 1)
                (firstChernChowOperation X hX L a x))) := by
        change (@Eq.rec ℤ (a - 1 - (e : ℤ) - 1)
            (fun r _ => rationalChowGroup X.X (a - 1 - (e : ℤ) - 1) →ₗ[ℚ]
              rationalChowGroup X.X r)
            LinearMap.id (a - 1 - ((e + 1 : ℕ) : ℤ)) hC) _ = _
        exact hrec hC _
      calc firstChernChowOperationIter X hX L (e + 1 + 1) a x
          = cast (congrArg (rationalChowGroup X.X) hA)
              (firstChernChowOperation X hX L (a - ((e + 1 : ℕ) : ℤ))
                (firstChernChowOperationIter X hX L (e + 1) a x)) := hL1
        _ = cast (congrArg (rationalChowGroup X.X) hA)
              (firstChernChowOperation X hX L (a - ((e + 1 : ℕ) : ℤ))
                (cast (congrArg (rationalChowGroup X.X) hB)
                  (firstChernChowOperationIter X hX L e (a - 1)
                    (firstChernChowOperation X hX L a x)))) :=
            congrArg (fun z => cast (congrArg (rationalChowGroup X.X) hA)
              (firstChernChowOperation X hX L (a - ((e + 1 : ℕ) : ℤ)) z)) (ih a x)
        _ = cast (congrArg (rationalChowGroup X.X) hA)
              (cast (congrArg (rationalChowGroup X.X) (congrArg (fun z => z - 1) hB))
                (firstChernChowOperation X hX L (a - 1 - (e : ℤ))
                  (firstChernChowOperationIter X hX L e (a - 1)
                    (firstChernChowOperation X hX L a x)))) :=
            congrArg (cast (congrArg (rationalChowGroup X.X) hA)) (hcastOp hB _)
        _ = cast (congrArg (rationalChowGroup X.X) ((congrArg (fun z => z - 1) hB).trans hA))
              (firstChernChowOperation X hX L (a - 1 - (e : ℤ))
                (firstChernChowOperationIter X hX L e (a - 1)
                  (firstChernChowOperation X hX L a x))) :=
            hcastMerge (congrArg (fun z => z - 1) hB) hA _
        _ = cast (congrArg (rationalChowGroup X.X) (hC.trans hD))
              (firstChernChowOperation X hX L (a - 1 - (e : ℤ))
                (firstChernChowOperationIter X hX L e (a - 1)
                  (firstChernChowOperation X hX L a x))) := rfl
        _ = cast (congrArg (rationalChowGroup X.X) hD)
              (cast (congrArg (rationalChowGroup X.X) hC)
                (firstChernChowOperation X hX L (a - 1 - (e : ℤ))
                  (firstChernChowOperationIter X hX L e (a - 1)
                    (firstChernChowOperation X hX L a x)))) :=
            (hcastMerge hC hD _).symm
        _ = cast (congrArg (rationalChowGroup X.X) hD)
              (firstChernChowOperationIter X hX L (e + 1) (a - 1)
                (firstChernChowOperation X hX L a x)) :=
            congrArg (cast (congrArg (rationalChowGroup X.X) hD)) hR1.symm
  -- Abstract zero and successor steps over opaque stacks `S0`, `X`, `Y` so `isDefEq` never unfolds `Proj`.
  have hZeroStep : ∀ (S0 : StackOver (Spec (CommRingCat.of K)))
      (hS0 : IsDeligneMumford S0.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S0 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S0)
      (c0 : rationalChowGroup S0.X (m + ((0 : ℕ) : ℤ)))
      (M : StackFiniteLocallyFreeModule S0.X)
      (hM_rank : ∀ x (t : x.base), (M.pullback x).rank t = 1),
      let L := stackFiniteLocallyFree_toEtale M
      letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf S0.X.toSchPseudofunctor) L :=
        etaleModuleHasRank_one_isInvertible L
          (stackFiniteLocallyFree_toEtale_hasRank hS0.1 M 1 hM_rank)
      firstChernChowOperationIter S0 hS0 L 0 (m + ((0 : ℕ) : ℤ)) c0 =
        cast (congrArg (rationalChowGroup S0.X)
            (by omega : m + ((0 : ℕ) : ℤ) = m + ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)))
          (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hS0 hS0
            (𝟙 S0.toOver) (dmStackProperIdentity S0 hS0) c0) := by
    intro S0 hS0 c0 M hM_rank
    dsimp only
    let L := stackFiniteLocallyFree_toEtale M
    have : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf S0.X.toSchPseudofunctor) L :=
      etaleModuleHasRank_one_isInvertible L
        (stackFiniteLocallyFree_toEtale_hasRank hS0.1 M 1 hM_rank)
    have hid : chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hS0 hS0
        (𝟙 S0.toOver) (dmStackProperIdentity S0 hS0) c0 = c0 :=
      LinearMap.congr_fun (chowProperPushforward_id K (m + ((0 : ℕ) : ℤ)) hS0).2 c0
    rw [hid]
    have hrec : ∀ {p q : ℤ} (hpq : p = q) (y : rationalChowGroup S0.X p),
        (@Eq.rec ℤ p (fun r _ => rationalChowGroup S0.X p →ₗ[ℚ] rationalChowGroup S0.X r)
          LinearMap.id q hpq) y =
          cast (congrArg (rationalChowGroup S0.X) hpq) y := by
      intro p q hpq y; subst hpq; rfl
    exact hrec (by simp : m + ((0 : ℕ) : ℤ) = m + ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) c0
  have hSuccStep : ∀ (n : ℕ)
      (S0 X Y : StackOver (Spec (CommRingCat.of K)))
      (hS0 : IsDeligneMumford S0.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S0 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S0)
      (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (ι : StackOver.Hom X Y) (hι : IsProperMorphismDMStacks hX hY ι)
      (j0n : StackOver.Hom S0 X) (hj0n : IsProperMorphismDMStacks hS0 hX j0n)
      (c0 : rationalChowGroup S0.X (m + ((0 : ℕ) : ℤ)))
      (cX : rationalChowGroup X.X (m + (n : ℤ)))
      (cY : rationalChowGroup Y.X (m + ((n + 1 : ℕ) : ℤ)))
      (M : StackFiniteLocallyFreeModule Y.X)
      (hM_rank : ∀ x (t : x.base), (M.pullback x).rank t = 1),
      let L := stackFiniteLocallyFree_toEtale M
      letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L :=
        etaleModuleHasRank_one_isInvertible L
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 M 1 hM_rank)
      let M' := stackFiniteLocallyFree_pullback ι.left M
      let hM'_rank : ∀ x (t : x.base), (M'.pullback x).rank t = 1 :=
        fun x t => hM_rank ((Pseudofunctor.CoGrothendieck.map ι.left).obj x) t
      let L' := stackFiniteLocallyFree_toEtale M'
      letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L' :=
        etaleModuleHasRank_one_isInvertible L'
          (stackFiniteLocallyFree_toEtale_hasRank hX.1 M' 1 hM'_rank)
      (firstChernChowOperation Y hY L (m + ((n + 1 : ℕ) : ℤ)) cY =
        cast (congrArg (rationalChowGroup Y.X)
            (by push_cast; omega : m + (n : ℤ) = m + ((n + 1 : ℕ) : ℤ) - 1))
          (chowProperPushforward K (m + (n : ℤ)) hX hY ι hι cX)) →
      (firstChernChowOperationIter X hX L' n (m + (n : ℤ)) cX =
        cast (congrArg (rationalChowGroup X.X)
            (by omega : m + ((0 : ℕ) : ℤ) = m + (n : ℤ) - (n : ℤ)))
          (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hS0 hX j0n hj0n c0)) →
      firstChernChowOperationIter Y hY L (n + 1) (m + ((n + 1 : ℕ) : ℤ)) cY =
        cast (congrArg (rationalChowGroup Y.X)
            (by push_cast; omega : m + ((0 : ℕ) : ℤ) = m + ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)))
          (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hS0 hY
            ((show S0.toOver ⟶ X.toOver from j0n) ≫ ι)
            (dmStackProperComposition hS0 hX hY j0n ι hj0n hι) c0) := by
    intro n S0 X Y hS0 hX hY ι hι j0n hj0n c0 cX cY M hM_rank
    dsimp only
    intro hcap hih
    let L := stackFiniteLocallyFree_toEtale M
    have : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L :=
      etaleModuleHasRank_one_isInvertible L
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 M 1 hM_rank)
    let M' := stackFiniteLocallyFree_pullback ι.left M
    have hM'_rank : ∀ x (t : x.base), (M'.pullback x).rank t = 1 :=
      fun x t => hM_rank ((Pseudofunctor.CoGrothendieck.map ι.left).obj x) t
    let L' := stackFiniteLocallyFree_toEtale M'
    have : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L' :=
      etaleModuleHasRank_one_isInvertible L'
        (stackFiniteLocallyFree_toEtale_hasRank hX.1 M' 1 hM'_rank)
    let pL := rationalSectionPullbackTarget ι.left hX.1 hY.1 L
    have : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) pL :=
      isInvertible_rationalSectionPullbackTarget _ _ _ L inferInstance
    obtain ⟨eL'⟩ := stackFiniteLocallyFree_toEtale_pullback_iso ι.left hY.1 hX.1 M
    have hproj := firstChernChowOperationIter_properPushforward hX hY ι hι L n (m + (n : ℤ)) cX
    have hcongr := LinearMap.congr_fun
      (firstChernChowOperationIter_iso_congr X hX pL L' eL' n (m + (n : ℤ))) cX
    let j0s : StackOver.Hom S0 Y := (show S0.toOver ⟶ X.toOver from j0n) ≫ ι
    have hj0s : IsProperMorphismDMStacks hS0 hY j0s :=
      dmStackProperComposition hS0 hX hY j0n ι hj0n hι
    have hcompPush : chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hS0 hY j0s hj0s c0 =
        chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hX hY ι hι
          (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hS0 hX j0n hj0n c0) := by
      have hc := chowProperPushforward_comp_eq_of_iso hS0 hX hY j0n ι j0s hj0n hι hj0s
        ⟨Iso.refl _⟩ (m + ((0 : ℕ) : ℤ))
      exact LinearMap.congr_fun hc c0
    have hdeg1 : m + ((n + 1 : ℕ) : ℤ) - 1 - (n : ℤ) =
        m + ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) := by push_cast; omega
    have hdeg2 : m + (n : ℤ) = m + ((n + 1 : ℕ) : ℤ) - 1 := by push_cast; omega
    have hdeg3 : m + (n : ℤ) - (n : ℤ) =
        m + ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) := by push_cast; omega
    have hdeg4 : m + ((0 : ℕ) : ℤ) = m + (n : ℤ) - (n : ℤ) := by omega
    have hdeg5 : m + ((0 : ℕ) : ℤ) =
        m + ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) := by push_cast; omega
    let pushIota : ∀ d : ℤ, rationalChowGroup X.X d →ₗ[ℚ] rationalChowGroup Y.X d :=
      fun d => chowProperPushforward K d hX hY ι hι
    have hstep1 := hiter_peel hY L n (m + ((n + 1 : ℕ) : ℤ)) cY
    have hstep2 : firstChernChowOperationIter Y hY L n (m + ((n + 1 : ℕ) : ℤ) - 1)
          (firstChernChowOperation Y hY L (m + ((n + 1 : ℕ) : ℤ)) cY) =
        firstChernChowOperationIter Y hY L n (m + ((n + 1 : ℕ) : ℤ) - 1)
          (cast (congrArg (rationalChowGroup Y.X) hdeg2) (pushIota (m + (n : ℤ)) cX)) :=
      congrArg (firstChernChowOperationIter Y hY L n (m + ((n + 1 : ℕ) : ℤ) - 1)) hcap
    have hstep3 := hcastIter hY L n hdeg2 (pushIota (m + (n : ℤ)) cX)
    have hstep4 : firstChernChowOperationIter Y hY L n (m + (n : ℤ))
          (pushIota (m + (n : ℤ)) cX) =
        pushIota (m + (n : ℤ) - (n : ℤ)) (firstChernChowOperationIter X hX L' n (m + (n : ℤ)) cX) :=
      hproj.symm.trans (congrArg (pushIota (m + (n : ℤ) - (n : ℤ))) hcongr)
    have hstep5 : pushIota (m + (n : ℤ) - (n : ℤ))
          (firstChernChowOperationIter X hX L' n (m + (n : ℤ)) cX) =
        cast (congrArg (rationalChowGroup Y.X) hdeg4)
          (pushIota (m + ((0 : ℕ) : ℤ))
            (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hS0 hX j0n hj0n c0)) :=
      (congrArg (pushIota (m + (n : ℤ) - (n : ℤ))) hih).trans
        (hcastPush hX hY ι hι hdeg4
          (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hS0 hX j0n hj0n c0))
    calc firstChernChowOperationIter Y hY L (n + 1) (m + ((n + 1 : ℕ) : ℤ)) cY
        = cast (congrArg (rationalChowGroup Y.X) hdeg1)
            (firstChernChowOperationIter Y hY L n (m + ((n + 1 : ℕ) : ℤ) - 1)
              (firstChernChowOperation Y hY L (m + ((n + 1 : ℕ) : ℤ)) cY)) := hstep1
      _ = cast (congrArg (rationalChowGroup Y.X) hdeg1)
            (cast (congrArg (rationalChowGroup Y.X) (congrArg (fun z => z - (n : ℤ)) hdeg2))
              (firstChernChowOperationIter Y hY L n (m + (n : ℤ))
                (pushIota (m + (n : ℤ)) cX))) :=
          congrArg (cast (congrArg (rationalChowGroup Y.X) hdeg1)) (hstep2.trans hstep3)
      _ = cast (congrArg (rationalChowGroup Y.X) hdeg3)
            (firstChernChowOperationIter Y hY L n (m + (n : ℤ))
              (pushIota (m + (n : ℤ)) cX)) :=
          hcastMerge (congrArg (fun z => z - (n : ℤ)) hdeg2) hdeg1 _
      _ = cast (congrArg (rationalChowGroup Y.X) hdeg3)
            (cast (congrArg (rationalChowGroup Y.X) hdeg4)
              (pushIota (m + ((0 : ℕ) : ℤ))
                (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hS0 hX j0n hj0n c0))) :=
          congrArg (cast (congrArg (rationalChowGroup Y.X) hdeg3)) (hstep4.trans hstep5)
      _ = cast (congrArg (rationalChowGroup Y.X) hdeg5)
            (pushIota (m + ((0 : ℕ) : ℤ))
              (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hS0 hX j0n hj0n c0)) :=
          hcastMerge hdeg4 hdeg3 _
      _ = cast (congrArg (rationalChowGroup Y.X) hdeg5)
            (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hS0 hY j0s hj0s c0) :=
          congrArg (cast (congrArg (rationalChowGroup Y.X) hdeg5)) hcompPush.symm
  -- Abstract induction over an opaque tower of stacks `SP : ℕ → StackOver _` so `isDefEq` never unfolds `Proj`.
  have hAbstractInd : ∀ (SP : ℕ → StackOver (Spec (CommRingCat.of K)))
      (hSP : ∀ n, IsDeligneMumford (SP n).X ∧ dmFiniteTypeProperStacks.IsSeparatedStack (SP n) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (SP n))
      (π : ∀ n, StackOver.Hom (SP n) SV)
      (ι : ∀ n, StackOver.Hom (SP n) (SP (n + 1)))
      (hι_proper : ∀ n, IsProperMorphismDMStacks (hSP n) (hSP (n + 1)) (ι n))
      (hι_comp : ∀ n, (show (SP n).toOver ⟶ SV.toOver from ι n ≫ π (n + 1)) = π n)
      (c : ∀ n, rationalChowGroup (SP n).X (m + (n : ℤ)))
      (P : ∀ n, StackFiniteLocallyFreeModule (SP n).X → Prop)
      (_hP_pull : ∀ n M, P (n + 1) M → P n (stackFiniteLocallyFree_pullback (ι n).left M))
      (_hP_cap : ∀ n M (hM_rank : ∀ x (t : x.base), (M.pullback x).rank t = 1), P (n + 1) M →
        let L := stackFiniteLocallyFree_toEtale M
        letI : TauCeti.SheafOfModules.IsInvertible
            (R := structureSheaf (SP (n + 1)).X.toSchPseudofunctor) L :=
          etaleModuleHasRank_one_isInvertible L
            (stackFiniteLocallyFree_toEtale_hasRank (hSP (n + 1)).1 M 1 hM_rank)
        firstChernChowOperation (SP (n + 1)) (hSP (n + 1)) L (m + ((n + 1 : ℕ) : ℤ)) (c (n + 1)) =
          cast (congrArg (rationalChowGroup (SP (n + 1)).X)
              (by push_cast; omega : m + (n : ℤ) = m + ((n + 1 : ℕ) : ℤ) - 1))
            (chowProperPushforward K (m + (n : ℤ)) (hSP n) (hSP (n + 1)) (ι n) (hι_proper n) (c n)))
      (n : ℕ),
      ∃ (j0 : StackOver.Hom (SP 0) (SP n))
        (hj0_proper : IsProperMorphismDMStacks (hSP 0) (hSP n) j0),
        (show (SP 0).toOver ⟶ SV.toOver from j0 ≫ π n) = π 0 ∧
        ∀ (M : StackFiniteLocallyFreeModule (SP n).X)
          (hM_rank : ∀ x (t : x.base), (M.pullback x).rank t = 1),
          P n M →
          let L := stackFiniteLocallyFree_toEtale M
          letI : TauCeti.SheafOfModules.IsInvertible
              (R := structureSheaf (SP n).X.toSchPseudofunctor) L :=
            etaleModuleHasRank_one_isInvertible L
              (stackFiniteLocallyFree_toEtale_hasRank (hSP n).1 M 1 hM_rank)
          firstChernChowOperationIter (SP n) (hSP n) L n (m + (n : ℤ)) (c n) =
            cast (congrArg (rationalChowGroup (SP n).X)
                (by omega : m + ((0 : ℕ) : ℤ) = m + (n : ℤ) - (n : ℤ)))
              (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) (hSP 0) (hSP n) j0 hj0_proper (c 0)) := by
    intro SP hSP π ι hι_proper hι_comp c P hP_pull hP_cap n
    induction n with
    | zero =>
      refine ⟨𝟙 (SP 0).toOver, dmStackProperIdentity (SP 0) (hSP 0),
        Category.id_comp (show (SP 0).toOver ⟶ SV.toOver from π 0), ?_⟩
      intro M hM_rank _
      exact hZeroStep (SP 0) (hSP 0) (c 0) M hM_rank
    | succ n ih =>
      obtain ⟨j0n, hj0n_proper, hj0n_comp, hihn⟩ := ih
      let j0s : StackOver.Hom (SP 0) (SP (n + 1)) :=
        (show (SP 0).toOver ⟶ (SP n).toOver from j0n) ≫ ι n
      have hj0s_proper : IsProperMorphismDMStacks (hSP 0) (hSP (n + 1)) j0s :=
        dmStackProperComposition (hSP 0) (hSP n) (hSP (n + 1)) j0n (ι n)
          hj0n_proper (hι_proper n)
      have hj0s_comp : (show (SP 0).toOver ⟶ SV.toOver from j0s ≫ π (n + 1)) = π 0 :=
        (Category.assoc (W := (SP 0).toOver) (X := (SP n).toOver)
          (Y := (SP (n + 1)).toOver) (Z := SV.toOver) j0n (ι n) (π (n + 1))).trans
          ((congrArg (fun f : (SP n).toOver ⟶ SV.toOver =>
            (show (SP 0).toOver ⟶ (SP n).toOver from j0n) ≫ f) (hι_comp n)).trans hj0n_comp)
      refine ⟨j0s, hj0s_proper, hj0s_comp, ?_⟩
      intro M hM_rank hPM
      let M' := stackFiniteLocallyFree_pullback (ι n).left M
      have hM'_rank : ∀ x (t : x.base), (M'.pullback x).rank t = 1 :=
        fun x t => hM_rank ((Pseudofunctor.CoGrothendieck.map (ι n).left).obj x) t
      exact hSuccStep n (SP 0) (SP n) (SP (n + 1)) (hSP 0) (hSP n) (hSP (n + 1))
        (ι n) (hι_proper n) j0n hj0n_proper (c 0) (c n) (c (n + 1))
        M hM_rank (hP_cap n M hM_rank hPM) (hihn M' hM'_rank (hP_pull n M hPM))
  let P_O1 : ∀ n, StackFiniteLocallyFreeModule (SPk n).X → Prop := fun n M =>
    Nonempty ((M.pullback (⟨Pk n, ⟨⟨𝟙 (Pk n)⟩⟩⟩ :
      (SPk n).X.toSchPseudofunctor.CoGrothendieck)).obj ≅
      AlgebraicGeometry.Proj.twistingSheaf
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n) 1)
  have hP_pull : ∀ n M, P_O1 (n + 1) M → P_O1 n (stackFiniteLocallyFree_pullback (ιk n).left M) := by
    intro n M ⟨eM0⟩
    let M' := stackFiniteLocallyFree_pullback (ιk n).left M
    let ptSrc : (SPk n).X.toSchPseudofunctor.CoGrothendieck := ⟨Pk n, ⟨⟨𝟙 (Pk n)⟩⟩⟩
    let ptImg : (SPk (n + 1)).X.toSchPseudofunctor.CoGrothendieck :=
      (Pseudofunctor.CoGrothendieck.map (ιk n).left).obj ptSrc
    let ptId : (SPk (n + 1)).X.toSchPseudofunctor.CoGrothendieck := ⟨Pk (n + 1), ⟨⟨𝟙 (Pk (n + 1))⟩⟩⟩
    have hImg_fiber : ptImg.fiber = ⟨⟨ιk_sch n⟩⟩ := by
      have hleft : (ιk n).left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ιk_sch n)) :=
        StackOver.ofAlgSpaceMap_left _
      change ((ιk n).left.app ⟨Opposite.op (Pk n)⟩).toFunctor.obj ⟨⟨𝟙 (Pk n)⟩⟩ = ⟨⟨ιk_sch n⟩⟩
      rw [hleft]
      exact congrArg (fun f => (⟨⟨f⟩⟩ : ULift.{u + 1} (Discrete (Pk n ⟶ Pk (n + 1)))))
        (Category.id_comp (ιk_sch n))
    let arr : ptImg ⟶ ptId :=
      { base := ιk_sch n
        fiber := Discrete.eqToHom (by
          have h1 : ptImg.fiber.down.as = ιk_sch n :=
            congrArg (fun z : ULift.{u + 1} (Discrete (Pk n ⟶ Pk (n + 1))) => z.down.as)
              hImg_fiber
          change ptImg.fiber.down.as = ιk_sch n ≫ 𝟙 (Pk (n + 1))
          rw [Category.comp_id, h1]) }
    let eTrans : (FiniteLocallyFreeSheaf.pullback (ιk_sch n)).obj (M.pullback ptId) ≅
        M.pullback ptImg := stackFiniteLocallyFree_trans M arr
    let ePull : (Scheme.Modules.pullback (ιk_sch n)).obj
          (AlgebraicGeometry.Proj.twistingSheaf
            (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) (n + 1)) 1) ≅
        AlgebraicGeometry.Proj.twistingSheaf
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n) 1 :=
      AlgebraicGeometry.Proj.pullbackTwistingSheafIso (Fk n) (hFkirrel n)
        (fun i : Fin (n + 2) => (MvPolynomial.X i : MvPolynomial (Fin (n + 2)) Γ(V.left, ⊤)))
        (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one Γ(V.left, ⊤) (n + 1))
        (Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top Γ(V.left, ⊤) (n + 1)) 1
    exact ⟨(ObjectProperty.ι _).mapIso eTrans.symm ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ιk_sch n) (M.pullback ptId)) ≪≫
      (Scheme.Modules.pullback (ιk_sch n)).mapIso eM0 ≪≫ ePull⟩
  have hP_cap : ∀ n M (hM_rank : ∀ x (t : x.base), (M.pullback x).rank t = 1), P_O1 (n + 1) M →
      let L := stackFiniteLocallyFree_toEtale M
      letI : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf (SPk (n + 1)).X.toSchPseudofunctor) L :=
        etaleModuleHasRank_one_isInvertible L
          (stackFiniteLocallyFree_toEtale_hasRank (hSPk (n + 1)).1 M 1 hM_rank)
      firstChernChowOperation (SPk (n + 1)) (hSPk (n + 1)) L (m + ((n + 1 : ℕ) : ℤ)) (WPk_class (n + 1)) =
        cast (congrArg (rationalChowGroup (SPk (n + 1)).X)
            (by push_cast; omega : m + (n : ℤ) = m + ((n + 1 : ℕ) : ℤ) - 1))
          (chowProperPushforward K (m + (n : ℤ)) (hSPk n) (hSPk (n + 1)) (ιk n) (hιk_proper n)
            (WPk_class n)) := fun n M hM_rank eM =>
    segreZero_projSpace_hyperplane_cap_aux V hVint hVaff hV_lft m hm n
      (hSPk n) (hSPk (n + 1)) (Fk n) rfl (hFkirrel n) (ιk n)
      (StackOver.ofAlgSpaceMap_left _) (hιk_proper n) (WPk_obj n) (hWPk_top n) (hWPk_dim n)
      (WPk_obj (n + 1)) (hWPk_top (n + 1)) (hWPk_dim (n + 1)) M hM_rank eM
  obtain ⟨j0k, hj0k_proper, hj0k_comp, hMainK⟩ :=
    hAbstractInd SPk hSPk πk ιk hιk_proper hιk_comp WPk_class P_O1 hP_pull hP_cap k
  exact ⟨hSPk k, hSPk 0, WPk_obj k, hWPk_top k, hWPk_dim k, WPk_obj 0, hWPk_top 0, hWPk_dim 0,
    j0k, hj0k_proper, hπ0_proper, hj0k_comp, hBase0, hMainK⟩

end HodgeAtoms.Stack
