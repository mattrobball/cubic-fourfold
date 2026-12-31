module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_gen_affine_framed.common
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_rank_one_cover_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial

public section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Projective-space stack setup over an affine integral scheme `V`: for every `n : ℕ`,
`Stack(ℙ^n_V)` is separated, finite type, and Deligne–Mumford over `K`, carries a whole integral
closed substack of dimension `m + n`, and the projection `π₀ : Stack(ℙ^0_V) ⟶ Stack(V)` is a
proper isomorphism pushing `[ℙ^0_V]` forward to `[V]`. -/
theorem segreZero_projSpace_setup_aux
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
    (hVdim_eq : topologicalKrullDim V.left = WithBot.some (Int.toNat m : ℕ∞)) :
    letI : ∀ n : ℕ, GradedAlgebra
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n) :=
      fun _ => MvPolynomial.gradedAlgebra
    let Pk : ℕ → Scheme.{u} := fun n =>
      AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n)
    let fPk : ∀ n : ℕ, Pk n ⟶ Spec (CommRingCat.of K) := fun n =>
      AlgebraicGeometry.Proj.toSpecCoeff
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n) ≫
        V.left.isoSpec.inv ≫ V.hom
    let SV := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom))
    let SPk : ℕ → StackOver (Spec (CommRingCat.of K)) := fun n =>
      StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (fPk n)))
    let π0 : StackOver.Hom (SPk 0) SV :=
      StackOver.ofAlgSpaceMap (Over.homMk
        (AlgSpace.ofScheme.map
          (AlgebraicGeometry.Proj.toSpecCoeff
              (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0) ≫
            V.left.isoSpec.inv))
        (by
          change AlgSpace.ofScheme.map _ ≫ AlgSpace.ofScheme.map V.hom =
            AlgSpace.ofScheme.map (fPk 0)
          rw [← AlgSpace.ofScheme.map_comp, Category.assoc]))
    ∃ (hSPk : ∀ n : ℕ, IsDeligneMumford (SPk n).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (SPk n) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (SPk n))
      (WPk : ∀ n : ℕ, IntegralClosedSubstack (SPk n))
      (hWPk_top : ∀ n : ℕ, (WPk n).W.objects.prop = ⊤)
      (hWPk_dim : ∀ n : ℕ, (WPk n).dimension = WithBot.some (Int.toNat (m + (n : ℤ)) : ℕ∞))
      (hπ0_proper : IsProperMorphismDMStacks (hSPk 0) hTV π0),
      cast (congrArg (rationalChowGroup SV.X) (by simp : m + ((0 : ℕ) : ℤ) = m))
          (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) (hSPk 0) hTV π0 hπ0_proper
            ((rationalChowQuotientComparison (SPk 0) (hSPk 0) (m + ((0 : ℕ) : ℤ))).exists.choose
              (Submodule.Quotient.mk (Finsupp.single ⟨WPk 0, hWPk_dim 0, by omega⟩ (1 : ℚ))))) =
        (rationalChowQuotientComparison SV hTV m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ))) := by
  classical
  have : IsDomain Γ(V.left, ⊤) := inferInstance
  let : ∀ n : ℕ, GradedAlgebra
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n) :=
    fun _ => MvPolynomial.gradedAlgebra
  let SV := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom))
  let Pk : ℕ → Scheme.{u} := fun n =>
    AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n)
  let fPk : ∀ n : ℕ, Pk n ⟶ Spec (CommRingCat.of K) := fun n =>
    AlgebraicGeometry.Proj.toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n) ≫
      V.left.isoSpec.inv ≫ V.hom
  let SPk : ℕ → StackOver (Spec (CommRingCat.of K)) := fun n =>
    StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (fPk n)))
  let π0 : StackOver.Hom (SPk 0) SV :=
    StackOver.ofAlgSpaceMap (Over.homMk
      (AlgSpace.ofScheme.map
        (AlgebraicGeometry.Proj.toSpecCoeff
            (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0) ≫
          V.left.isoSpec.inv))
      (by
        change AlgSpace.ofScheme.map _ ≫ AlgSpace.ofScheme.map V.hom =
          AlgSpace.ofScheme.map (fPk 0)
        rw [← AlgSpace.ofScheme.map_comp, Category.assoc]))
  have hPk_int : ∀ n : ℕ, AlgebraicGeometry.IsIntegral (Pk n) :=
    fun n => Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj Γ(V.left, ⊤) n
  have htoSpec_proper : ∀ n : ℕ, AlgebraicGeometry.IsProper
      (AlgebraicGeometry.Proj.toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n)) := by
    intro n
    have : Algebra.FiniteType Γ(V.left, ⊤) (MvPolynomial (Fin (n + 1)) Γ(V.left, ⊤)) :=
      inferInstance
    have : Algebra.IsIntegral Γ(V.left, ⊤)
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n 0) := by
      refine ⟨fun x => ?_⟩
      have hr : (x.1 : MvPolynomial (Fin (n + 1)) Γ(V.left, ⊤)) =
          MvPolynomial.C (MvPolynomial.constantCoeff x.1) :=
        MvPolynomial.IsHomogeneous.eq_C_constantCoeff x.2
      have heq : x = algebraMap Γ(V.left, ⊤)
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n 0)
          (MvPolynomial.constantCoeff x.1) := by
        apply Subtype.ext
        simpa [SetLike.GradeZero.coe_algebraMap] using hr
      rw [heq]
      exact isIntegral_algebraMap
    exact AlgebraicGeometry.Proj.isProper_toSpecCoeff
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n)
  have hSPk : ∀ n : ℕ,
      IsDeligneMumford (SPk n).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (SPk n) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (SPk n) := by
    intro n
    have : AlgebraicGeometry.IsProper
        (AlgebraicGeometry.Proj.toSpecCoeff
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n)) :=
      htoSpec_proper n
    have : IsAffine V.left := hVaff
    have : IsSeparated V.hom := inferInstance
    have : IsSeparated V.left.isoSpec.inv := inferInstance
    have : IsSeparated (AlgebraicGeometry.Proj.toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n)) := inferInstance
    have hsep : IsSeparated (fPk n) := inferInstance
    have hlft : LocallyOfFiniteType (fPk n) := inferInstance
    have hqc : QuasiCompact (fPk n) := inferInstance
    exact @schemeStackOver_dm_ft (Spec (CommRingCat.of K)) (Over.mk (fPk n)) hsep hlft hqc
  have hPk_dim : ∀ n : ℕ,
      topologicalKrullDim (Pk n) = WithBot.some (Int.toNat (m + (n : ℤ)) : ℕ∞) := by
    intro n
    have : AlgebraicGeometry.IsIntegral (Pk n) := hPk_int n
    have : AlgebraicGeometry.IsProper
        (AlgebraicGeometry.Proj.toSpecCoeff
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n)) :=
      htoSpec_proper n
    have : LocallyOfFiniteType (fPk n) := inferInstance
    let i0 : Fin (n + 1) := 0
    let eRing := Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv Γ(V.left, ⊤) n i0
    let ι0 := AlgebraicGeometry.Proj.awayι
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n)
      (MvPolynomial.X i0)
      (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one Γ(V.left, ⊤) n i0) one_pos
    have : IsDomain (MvPolynomial {j : Fin (n + 1) // j ≠ i0} Γ(V.left, ⊤)) := inferInstance
    have : Nonempty (Spec (CommRingCat.of
        (HomogeneousLocalization.Away
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n)
          (MvPolynomial.X i0)))) := by
      have : Nontrivial (HomogeneousLocalization.Away
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n)
          (MvPolynomial.X i0)) :=
        eRing.symm.toEquiv.nontrivial
      infer_instance
    have hopen0 : Topology.IsOpenEmbedding ι0.base :=
      (inferInstance : IsOpenImmersion ι0).base_open
    have h1 :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
        (fPk n) hopen0
    rw [← h1]
    have h2 : topologicalKrullDim (Spec (CommRingCat.of
        (HomogeneousLocalization.Away
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n)
          (MvPolynomial.X i0)))) =
        ringKrullDim (HomogeneousLocalization.Away
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) n)
          (MvPolynomial.X i0)) :=
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
    rw [h2, ← ringKrullDim_eq_of_ringEquiv eRing]
    have hNoethR : IsNoetherianRing Γ(V.left, ⊤) := by
      let φ : CommRingCat.of K ⟶ Γ(V.left, ⊤) :=
        (Scheme.Spec.preimage (V.left.isoSpec.inv ≫ V.hom)).unop
      have hφ : LocallyOfFiniteType (Spec.map φ) := by
        have hspec : Spec.map φ = V.left.isoSpec.inv ≫ V.hom :=
          Scheme.Spec.map_preimage (V.left.isoSpec.inv ≫ V.hom)
        rw [hspec]
        infer_instance
      let : Algebra K Γ(V.left, ⊤) := φ.hom.toAlgebra
      have : Algebra.FiniteType K Γ(V.left, ⊤) :=
        (AlgebraicGeometry.LocallyOfFiniteType.SpecMap_iff φ).mp hφ
      exact Algebra.FiniteType.isNoetherianRing K Γ(V.left, ⊤)
    have := hNoethR
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
    have hcard : Nat.card {j : Fin (n + 1) // j ≠ i0} = n := by
      simp [Fintype.card_subtype_compl]
    rw [hcard]
    have hRdim : ringKrullDim Γ(V.left, ⊤) = topologicalKrullDim V.left := by
      rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _]
      exact V.left.isoSpec.hom.homeomorph.symm.isHomeomorph.topologicalKrullDim_eq
    rw [hRdim, hVdim_eq]
    have hm_nat : Int.toNat (m + (n : ℤ)) = Int.toNat m + n := by omega
    rw [hm_nat]
    push_cast
    rfl
  have hWPk : ∀ n : ℕ,
      ∃ (W : IntegralClosedSubstack (SPk n)),
        W.W.objects.prop = ⊤ ∧
        W.dimension = WithBot.some (Int.toNat (m + (n : ℤ)) : ℕ∞) := by
    intro n
    have : AlgebraicGeometry.IsIntegral (Pk n) := hPk_int n
    have : AlgebraicGeometry.IsClosedImmersion (𝟙 (Pk n)) := inferInstance
    obtain ⟨W, eW, hW_krull, heW⟩ :=
      exists_integralClosedSubstack_of_closedSubscheme (K := K) (T := Pk n) (hT := fPk n)
        (hSPk n) (𝟙 (Pk n))
    have hWtop : W.W.objects.prop = ⊤ := by
      funext T x
      apply propext
      constructor
      · intro _; trivial
      · intro _
        have hx := ((eW.inv.left.app T).toFunctor.obj x).property
        have heW' : eW.inv.left.vcomp (W.W.inclusionOver (SPk n)).left =
            schemeStackMap (𝟙 (Pk n)) := heW
        have hobj : ((eW.inv.left.app T).toFunctor.obj x).obj = x := by
          have h := congrArg (fun f => (f.app T).toFunctor.obj x) heW'
          exact (show ((eW.inv.left.app T).toFunctor.obj x).obj =
              ((eW.inv.left.vcomp (W.W.inclusionOver (SPk n)).left).app T).toFunctor.obj x
              from rfl).trans
            (h.trans (by
              rcases x with ⟨⟨x⟩⟩
              exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (T.as.unop ⟶ Pk n))))
                (Category.comp_id x)))
        rw [← hobj]
        exact hx
    exact ⟨W, hWtop, hW_krull.trans (hPk_dim n)⟩
  let WPk_obj : ∀ n : ℕ, IntegralClosedSubstack (SPk n) := fun n => (hWPk n).choose
  have hWPk_top : ∀ n : ℕ, (WPk_obj n).W.objects.prop = ⊤ := fun n => (hWPk n).choose_spec.1
  have hWPk_dim : ∀ n : ℕ,
      (WPk_obj n).dimension = WithBot.some (Int.toNat (m + (n : ℤ)) : ℕ∞) :=
    fun n => (hWPk n).choose_spec.2
  let π0_sch : Pk 0 ⟶ V.left :=
    AlgebraicGeometry.Proj.toSpecCoeff
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0) ≫ V.left.isoSpec.inv
  have htoSpec0_iso : IsIso (AlgebraicGeometry.Proj.toSpecCoeff
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0)) := by
    let i0 : Fin 1 := 0
    let ι0 := AlgebraicGeometry.Proj.awayι
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0)
      (MvPolynomial.X i0)
      (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one Γ(V.left, ⊤) 0 i0) one_pos
    have htop0 : AlgebraicGeometry.Proj.basicOpen
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0)
        (MvPolynomial.X i0) = ⊤ := by
      have hsup := Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top Γ(V.left, ⊤) 0
      rw [← hsup]
      refine le_antisymm ?_ (iSup_le fun j => ?_)
      · exact le_iSup (fun j : Fin 1 =>
          AlgebraicGeometry.Proj.basicOpen
            (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0)
            (MvPolynomial.X j)) i0
      · have hji : j = i0 := Fin.ext (by omega)
        rw [hji]
    have hrange0 : ι0.opensRange = ⊤ := by
      rw [AlgebraicGeometry.Proj.opensRange_awayι
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0)
        (MvPolynomial.X i0)
        (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one Γ(V.left, ⊤) 0 i0) one_pos, htop0]
    have hι0_iso : IsIso ι0 :=
      (isIso_iff_isOpenImmersion_and_surjective ι0).mpr
        ⟨inferInstance, ⟨fun x => by
          have : x ∈ ι0.opensRange := by rw [hrange0]; trivial
          exact this⟩⟩
    let eRing0 := Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv Γ(V.left, ⊤) 0 i0
    have : IsEmpty {j : Fin 1 // j ≠ i0} := ⟨fun ⟨j, hj⟩ => hj (Fin.ext (by omega))⟩
    let eConst0 : MvPolynomial {j : Fin 1 // j ≠ i0} Γ(V.left, ⊤) ≃+* Γ(V.left, ⊤) :=
      MvPolynomial.isEmptyRingEquiv Γ(V.left, ⊤) {j : Fin 1 // j ≠ i0}
    have hcomp : ι0 ≫ AlgebraicGeometry.Proj.toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0) =
        Spec.map (CommRingCat.ofHom
          (algebraMap Γ(V.left, ⊤)
            (HomogeneousLocalization.Away
              (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0)
              (MvPolynomial.X i0)))) :=
      AlgebraicGeometry.Proj.awayι_toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0)
        (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one Γ(V.left, ⊤) 0 i0) one_pos
    have hbij : Function.Bijective (algebraMap Γ(V.left, ⊤)
        (HomogeneousLocalization.Away
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0)
          (MvPolynomial.X i0))) := by
      have heq : (algebraMap Γ(V.left, ⊤)
          (HomogeneousLocalization.Away
            (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0)
            (MvPolynomial.X i0))) =
          (eRing0.toRingHom.comp eConst0.symm.toRingHom) :=
        RingHom.ext fun r =>
          (Stacks.AlgebraicGeometry.ProjPolyChart.chartHom_C Γ(V.left, ⊤) 0 i0 r).symm
      rw [heq]
      exact eRing0.bijective.comp eConst0.symm.bijective
    have hRingIso : IsIso (CommRingCat.ofHom
        (algebraMap Γ(V.left, ⊤)
          (HomogeneousLocalization.Away
            (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0)
            (MvPolynomial.X i0)))) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hbij
    have : IsIso (ι0 ≫ AlgebraicGeometry.Proj.toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0)) := by
      rw [hcomp]
      infer_instance
    exact IsIso.of_isIso_comp_left ι0 _
  have : IsIso (AlgebraicGeometry.Proj.toSpecCoeff
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) 0)) := htoSpec0_iso
  have : IsIso π0_sch := inferInstance
  have hπ0_proper : IsProperMorphismDMStacks (hSPk 0) hTV π0 :=
    segreZero_repFin_proper_of_scheme_aux (X := Over.mk (fPk 0)) (Y := V) (hSPk 0) hTV π0_sch
      π0 (StackOver.ofAlgSpaceMap_left _)
  let π0_inv : StackOver.Hom SV (SPk 0) :=
    StackOver.ofAlgSpaceMap (Over.homMk (AlgSpace.ofScheme.map (inv π0_sch)) (by
      change AlgSpace.ofScheme.map (inv π0_sch) ≫ AlgSpace.ofScheme.map (fPk 0) =
        AlgSpace.ofScheme.map V.hom
      rw [← AlgSpace.ofScheme.map_comp]
      congr 1
      change inv π0_sch ≫ π0_sch ≫ V.hom = V.hom
      rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]))
  have hπ0_inv_proper : IsProperMorphismDMStacks hTV (hSPk 0) π0_inv :=
    segreZero_repFin_proper_of_scheme_aux (X := V) (Y := Over.mk (fPk 0)) hTV (hSPk 0)
      (inv π0_sch) π0_inv (StackOver.ofAlgSpaceMap_left _)
  have hπ0_comp_inv : (show (SPk 0).X.toSchPseudofunctor ⟶ SV.X.toSchPseudofunctor from π0.left) ≫
      (show SV.X.toSchPseudofunctor ⟶ (SPk 0).X.toSchPseudofunctor from π0_inv.left) =
      𝟙 (SPk 0).X.toSchPseudofunctor := by
    change π0.left.vcomp π0_inv.left = Pseudofunctor.StrongTrans.id _
    rw [StackOver.ofAlgSpaceMap_left, StackOver.ofAlgSpaceMap_left]
    refine (ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj (Pk 0))
      (B := AlgSpace.ofScheme.obj V.left) (C := AlgSpace.ofScheme.obj (Pk 0))
      (AlgSpace.ofScheme.map π0_sch).hom (AlgSpace.ofScheme.map (inv π0_sch)).hom).symm.trans ?_
    have hcomp1 : (AlgSpace.ofScheme.map π0_sch).hom ≫ (AlgSpace.ofScheme.map (inv π0_sch)).hom =
        (AlgSpace.ofScheme.map (𝟙 (Pk 0))).hom := by
      change (AlgSpace.ofScheme.map π0_sch ≫ AlgSpace.ofScheme.map (inv π0_sch)).hom = _
      rw [← AlgSpace.ofScheme.map_comp, IsIso.hom_inv_id]
    rw [hcomp1]
    exact (strongTrans_id_ofPresheafHom_algSpace (A := AlgSpace.ofScheme.obj (Pk 0))).symm
  have hπ0_inv_comp : (show SV.X.toSchPseudofunctor ⟶ (SPk 0).X.toSchPseudofunctor from π0_inv.left) ≫
      (show (SPk 0).X.toSchPseudofunctor ⟶ SV.X.toSchPseudofunctor from π0.left) =
      𝟙 SV.X.toSchPseudofunctor := by
    change π0_inv.left.vcomp π0.left = Pseudofunctor.StrongTrans.id _
    rw [StackOver.ofAlgSpaceMap_left, StackOver.ofAlgSpaceMap_left]
    refine (ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj V.left)
      (B := AlgSpace.ofScheme.obj (Pk 0)) (C := AlgSpace.ofScheme.obj V.left)
      (AlgSpace.ofScheme.map (inv π0_sch)).hom (AlgSpace.ofScheme.map π0_sch).hom).symm.trans ?_
    have hcomp1 : (AlgSpace.ofScheme.map (inv π0_sch)).hom ≫ (AlgSpace.ofScheme.map π0_sch).hom =
        (AlgSpace.ofScheme.map (𝟙 V.left)).hom := by
      change (AlgSpace.ofScheme.map (inv π0_sch) ≫ AlgSpace.ofScheme.map π0_sch).hom = _
      rw [← AlgSpace.ofScheme.map_comp, IsIso.inv_hom_id]
    rw [hcomp1]
    exact (strongTrans_id_ofPresheafHom_algSpace (A := AlgSpace.ofScheme.obj V.left)).symm
  have hπ0_equiv : π0.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    exact (CategoryTheory.Equivalence.mk
      (π0.left.app (.mk (Opposite.op T))).toFunctor
      (π0_inv.left.app (.mk (Opposite.op T))).toFunctor
      (eqToIso (by
        have h := congrArg (fun f => (f.app (.mk (Opposite.op T))).toFunctor) hπ0_comp_inv
        exact h.symm))
      (eqToIso (by
        have h := congrArg (fun f => (f.app (.mk (Opposite.op T))).toFunctor) hπ0_inv_comp
        exact h))).isEquivalence_functor
  have hπ0_inv_equiv : π0_inv.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    exact (CategoryTheory.Equivalence.mk
      (π0_inv.left.app (.mk (Opposite.op T))).toFunctor
      (π0.left.app (.mk (Opposite.op T))).toFunctor
      (eqToIso (by
        have h := congrArg (fun f => (f.app (.mk (Opposite.op T))).toFunctor) hπ0_inv_comp
        exact h.symm))
      (eqToIso (by
        have h := congrArg (fun f => (f.app (.mk (Opposite.op T))).toFunctor) hπ0_comp_inv
        exact h))).isEquivalence_functor
  have hBase0 :
      cast (congrArg (rationalChowGroup SV.X) (by simp : m + ((0 : ℕ) : ℤ) = m))
          (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) (hSPk 0) hTV π0 hπ0_proper
            ((rationalChowQuotientComparison (SPk 0) (hSPk 0) (m + ((0 : ℕ) : ℤ))).exists.choose
              (Submodule.Quotient.mk (Finsupp.single ⟨WPk_obj 0, hWPk_dim 0, by omega⟩ (1 : ℚ))))) =
        (rationalChowQuotientComparison SV hTV m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ))) := by
    have hWVdim0 : WV.dimension = WithBot.some (Int.toNat (m + ((0 : ℕ) : ℤ)) : ℕ∞) := by
      simpa using hWVdim
    have hpush0 := segreZero_wholeClass_pushforward_of_equiv_aux hTV (hSPk 0)
      π0 hπ0_equiv hπ0_proper π0_inv hπ0_inv_equiv hπ0_inv_proper
      ⟨eqToIso hπ0_comp_inv⟩ (m + ((0 : ℕ) : ℤ)) (by omega)
      (WPk_obj 0) (hWPk_top 0) (hWPk_dim 0) WV hWVtop hWVdim0
    rw [hpush0]
    have hcastComp : ∀ {a b : ℤ} (h : a = b)
        (d : {Z : IntegralClosedSubstack SV //
          Z.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a}),
        cast (congrArg (rationalChowGroup SV.X) h)
          ((rationalChowQuotientComparison SV hTV a).exists.choose
            (Submodule.Quotient.mk (Finsupp.single d (1 : ℚ)))) =
        (rationalChowQuotientComparison SV hTV b).exists.choose
          (Submodule.Quotient.mk (Finsupp.single
            ⟨d.1, by rw [← h]; exact d.2.1, by rw [← h]; exact d.2.2⟩ (1 : ℚ))) := by
      intro a b h d; cases h; rfl
    exact hcastComp (by simp : m + ((0 : ℕ) : ℤ) = m) ⟨WV, hWVdim0, by omega⟩
  exact ⟨hSPk, WPk_obj, hWPk_top, hWPk_dim, hπ0_proper, hBase0⟩

end HodgeAtoms.Stack
