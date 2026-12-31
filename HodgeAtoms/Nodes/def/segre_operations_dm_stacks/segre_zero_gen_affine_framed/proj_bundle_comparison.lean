module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_gen_affine_framed.common
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_generator_pullback_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_basis_o1
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_concrete_rep
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_yoneda_naturality
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback.api.rational_chow_flat_pullback_def
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Framed projective-bundle comparison on an affine integral scheme `V`: given a rank-`(r' + 1)`
Cartesian bundle `gF` on `SV = Stack(V)` whose dual pullback to `V` admits a global basis, the top
Segre operation `S_{r'}(gF)([WV])` transports along a proper fiberwise equivalence
`φ : Stack(ℙ^{r'}_V) ⟶ P(gF)` over `SV` to `(p ∘ φ)_* (c₁(M)^r' ∩ [ℙ^{r'}_V])` for a Cartesian
line bundle `M` on `Stack(ℙ^{r'}_V)` whose scheme realization is isomorphic to `𝒪(1)`. -/
theorem segreZero_projBundle_equiv_projSpace_aux
    {K : Type u} [Field K]
    (V : Over (Spec (CommRingCat.of K))) (_hVint : IsIntegral V.left) (hVaff : IsAffine V.left)
    (_hV_lft : LocallyOfFiniteType V.hom)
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
    (r' : ℕ)
    (gF : StackFiniteLocallyFreeModule
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom))).X)
    (hgF : ∀ (x : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom))).X.toSchPseudofunctor.CoGrothendieck)
        (t : x.base), (gF.pullback x).rank t = r' + 1)
    (hb : Nonempty (Module.Basis (Fin (r' + 1)) Γ(V.left, ⊤)
      Γ(((gF.pullback (⟨V.left, ⟨⟨𝟙 V.left⟩⟩⟩ :
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom))).X.toSchPseudofunctor.CoGrothendieck)).dual).obj, ⊤)))
    (hSPr : letI := MvPolynomial.gradedAlgebra (σ := Fin (r' + 1)) (R := Γ(V.left, ⊤))
      let Pr := AlgebraicGeometry.Proj
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) r')
      let fPr : Pr ⟶ Spec (CommRingCat.of K) :=
        AlgebraicGeometry.Proj.toSpecCoeff
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) r') ≫
        V.left.isoSpec.inv ≫ V.hom
      IsDeligneMumford (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPr))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPr))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPr))))
    (WPr : letI := MvPolynomial.gradedAlgebra (σ := Fin (r' + 1)) (R := Γ(V.left, ⊤))
      let Pr := AlgebraicGeometry.Proj
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) r')
      let fPr : Pr ⟶ Spec (CommRingCat.of K) :=
        AlgebraicGeometry.Proj.toSpecCoeff
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) r') ≫
        V.left.isoSpec.inv ≫ V.hom
      IntegralClosedSubstack (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPr))))
    (hWPr_top : WPr.W.objects.prop = ⊤)
    (hWPr_dim : WPr.dimension = WithBot.some (Int.toNat (m + (r' : ℤ)) : ℕ∞)) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (r' + 1)) (R := Γ(V.left, ⊤))
    let Pr := AlgebraicGeometry.Proj
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) r')
    let fPr : Pr ⟶ Spec (CommRingCat.of K) :=
      AlgebraicGeometry.Proj.toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) r') ≫
      V.left.isoSpec.inv ≫ V.hom
    let SV := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom))
    let SPr := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPr))
    let πr : StackOver.Hom SPr SV :=
      StackOver.ofAlgSpaceMap (Over.homMk
        (AlgSpace.ofScheme.map
          (AlgebraicGeometry.Proj.toSpecCoeff
              (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) r') ≫
            V.left.isoSpec.inv))
        (by
          change AlgSpace.ofScheme.map _ ≫ AlgSpace.ofScheme.map V.hom = AlgSpace.ofScheme.map fPr
          rw [← AlgSpace.ofScheme.map_comp, Category.assoc]))
    let F_et := stackFiniteLocallyFree_toEtale gF
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hTV.1 gF (r' + 1) hgF
    let P := stackProjectiveBundleStack SV hTV.1 F_et hF_et
    let p := stackProjectiveBundleProj SV hTV.1 F_et hF_et
    let hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hTV.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hTV.1 hTV.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hTV.1 hTV.2.2 F_et hF_et⟩
    let hpProper : IsProperMorphismDMStacks hP hTV p :=
      stackProjectiveBundle_isProper hTV F_et hF_et
    ∃ (φ : StackOver.Hom SPr P) (hφ_proper : IsProperMorphismDMStacks hSPr hP φ)
      (M : StackFiniteLocallyFreeModule SPr.X)
      (hM_rank : ∀ x (t : x.base), (M.pullback x).rank t = 1),
      Nonempty (((show SPr.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor from φ.left) ≫
          (show P.X.toSchPseudofunctor ⟶ SV.X.toSchPseudofunctor from p.left)) ≅
        (show SPr.X.toSchPseudofunctor ⟶ SV.X.toSchPseudofunctor from πr.left)) ∧
      Nonempty ((M.pullback (⟨Pr, ⟨⟨𝟙 Pr⟩⟩⟩ : SPr.X.toSchPseudofunctor.CoGrothendieck)).obj ≅
        AlgebraicGeometry.Proj.twistingSheaf
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V.left, ⊤) r') 1) ∧
      (let L := stackFiniteLocallyFree_toEtale M
       letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf SPr.X.toSchPseudofunctor) L :=
         etaleModuleHasRank_one_isInvertible L
           (stackFiniteLocallyFree_toEtale_hasRank hSPr.1 M 1 hM_rank)
       cast (congrArg (rationalChowGroup SV.X)
           (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m))
         ((segreOperationsDMStacks SV hTV gF (r' + 1) hgF).1 r' m
           ((rationalChowQuotientComparison SV hTV m).exists.choose
             (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ))))) =
       cast (congrArg (rationalChowGroup SV.X) (by omega : m + (r' : ℤ) - (r' : ℤ) = m))
         (chowProperPushforward K (m + (r' : ℤ) - (r' : ℤ)) hP hTV p hpProper
           (chowProperPushforward K (m + (r' : ℤ) - (r' : ℤ)) hSPr hP φ hφ_proper
             (firstChernChowOperationIter SPr hSPr L r' (m + (r' : ℤ))
               ((rationalChowQuotientComparison SPr hSPr (m + (r' : ℤ))).exists.choose
                 (Submodule.Quotient.mk (Finsupp.single ⟨WPr, hWPr_dim, by omega⟩ (1 : ℚ)))))))) := by
  classical
  have : IsAffine V.left := hVaff
  let R := Γ(V.left, ⊤)
  let 𝒜r := Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading R r'
  let ℬr := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r' + 1))) R
  let Pr := AlgebraicGeometry.Proj 𝒜r
  let πr_sch : Pr ⟶ V.left := AlgebraicGeometry.Proj.toSpecCoeff 𝒜r ≫ V.left.isoSpec.inv
  let fPr : Pr ⟶ Spec (CommRingCat.of K) :=
    AlgebraicGeometry.Proj.toSpecCoeff 𝒜r ≫ V.left.isoSpec.inv ≫ V.hom
  let SV := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map V.hom))
  let SPr := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPr))
  let πr : StackOver.Hom SPr SV :=
    StackOver.ofAlgSpaceMap (Over.homMk
      (AlgSpace.ofScheme.map πr_sch)
      (by
        change AlgSpace.ofScheme.map πr_sch ≫ AlgSpace.ofScheme.map V.hom = AlgSpace.ofScheme.map fPr
        rw [← AlgSpace.ofScheme.map_comp, Category.assoc]))
  let F_et := stackFiniteLocallyFree_toEtale gF
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hTV.1 gF (r' + 1) hgF
  let P := stackProjectiveBundleStack SV hTV.1 F_et hF_et
  let p := stackProjectiveBundleProj SV hTV.1 F_et hF_et
  let hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
    ⟨stackProjectiveBundle_isDeligneMumford hTV.1 F_et hF_et,
      HodgeAtoms.stackProjectiveBundle_isSeparated hTV.1 hTV.2.1 F_et hF_et,
      stackProjectiveBundle_isFiniteType hTV.1 hTV.2.2 F_et hF_et⟩
  let hpProper : IsProperMorphismDMStacks hP hTV p :=
    stackProjectiveBundle_isProper hTV F_et hF_et
  let hpFlat : IsFlatMorphismDMStacks p.left := stackProjectiveBundle_isFlat hTV.1 F_et hF_et
  let hpRelDim : IsPureRelativeDimensionDMStacks p.left r' :=
    stackProjectiveBundle_isPureRelativeDimension hTV.1 F_et (Nat.succ_pos r') hF_et
  -- Step 1: Build the concrete chart representation `R₀` for `P = P(gF)` over `SV = schemeStack V.left`.
  let xV_hom : StackInGroupoids.Hom (schemeStack V.left) SV.X :=
    𝟙 SV.X.toSchPseudofunctor
  let X := SV.X.toSchPseudofunctor
  let E_yon := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X V.left
  let xObj := E_yon.functor.obj xV_hom
  let tObj : X.CoGrothendieck := ⟨V.left, xObj⟩
  let M_dual : FiniteLocallyFreeSheaf V.left := projectiveBundleTestDual hTV.1 F_et hF_et tObj
  have : M_dual.obj.IsQuasicoherent := projectiveBundleTestDual_quasiCoherent hTV.1 F_et hF_et tObj
  let Q : Scheme.{u} := M_dual.obj.projectiveBundle
  let Qπ : Q ⟶ V.left := M_dual.obj.projectiveBundleπ
  -- Step 2: Transport the dual basis `hb` to `Γ(M_dual.obj, ⊤)` and form `cmp : Pr ≅ Q` over `V.left`.
  obtain ⟨b_raw⟩ := hb
  have htObj_eq : tObj = (⟨V.left, ⟨⟨𝟙 V.left⟩⟩⟩ : X.CoGrothendieck) := rfl
  let eTest : projectiveBundleTestModule hTV.1 F_et hF_et (projectiveBundlePoint tObj) ≅
      gF.pullback tObj :=
    stackProjectiveBundle_testModuleIsoPullbackCompatible SV hTV.1 gF hgF tObj
  let eDual : (gF.pullback tObj).dual ≅ M_dual :=
    FiniteLocallyFreeSheaf.dualFunctor.mapIso eTest.op
  let eSec : Γ(((gF.pullback (⟨V.left, ⟨⟨𝟙 V.left⟩⟩⟩ : X.CoGrothendieck)).dual).obj, ⊤) ≃ₗ[R]
      Γ(M_dual.obj, ⊤) :=
    { toFun := (eDual.hom.hom.val.app (Opposite.op ⊤)).hom
      invFun := (eDual.inv.hom.val.app (Opposite.op ⊤)).hom
      map_add' := map_add (eDual.hom.hom.val.app (Opposite.op ⊤)).hom
      map_smul' := map_smul (eDual.hom.hom.val.app (Opposite.op ⊤)).hom
      left_inv := fun s =>
        congrArg (fun f => f.hom s)
          (congrArg (fun η => η.hom.val.app (Opposite.op ⊤)) eDual.hom_inv_id)
      right_inv := fun s =>
        congrArg (fun f => f.hom s)
          (congrArg (fun η => η.hom.val.app (Opposite.op ⊤)) eDual.inv_hom_id) }
  let b_dual : Module.Basis (ULift.{u} (Fin (r' + 1))) R Γ(M_dual.obj, ⊤) :=
    (b_raw.reindex Equiv.ulift.symm).map eSec
  -- Build graded ring isomorphism between `ℬr` (indexed by `ULift (Fin (r' + 1))`) and `𝒜r`.
  let renF : MvPolynomial (ULift.{u} (Fin (r' + 1))) R ≃ₐ[R] MvPolynomial (Fin (r' + 1)) R :=
    MvPolynomial.renameEquiv R Equiv.ulift
  let fRen : ℬr →+*ᵍ 𝒜r :=
    { toRingHom := renF.toAlgHom.toRingHom
      map_mem := by
        intro d p hp
        change MvPolynomial.IsHomogeneous (MvPolynomial.rename Equiv.ulift p) d
        exact MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Equiv.ulift) hp }
  let gRen : 𝒜r →+*ᵍ ℬr :=
    { toRingHom := renF.symm.toAlgHom.toRingHom
      map_mem := by
        intro d p hp
        change MvPolynomial.IsHomogeneous (MvPolynomial.rename Equiv.ulift.symm p) d
        exact MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Equiv.ulift.symm) hp }
  have hfgRen : Function.RightInverse gRen fRen := fun p => renF.apply_symm_apply p
  have hgfRen : Function.LeftInverse gRen fRen := fun p => renF.symm_apply_apply p
  let e₀ : Pr ≅ AlgebraicGeometry.Proj ℬr :=
    AlgebraicGeometry.Proj.mapIso fRen gRen hfgRen hgfRen
  let e₁ : AlgebraicGeometry.Proj ℬr ≅ Q :=
    HodgeAtoms.affineBundleBasisComparison V.left M_dual.obj (ULift.{u} (Fin (r' + 1))) b_dual
  let cmp : Pr ≅ Q := e₀ ≪≫ e₁
  have hcmp_proj : cmp.hom ≫ Qπ = πr_sch := by
    have he₁_proj : e₁.hom ≫ Qπ = AlgebraicGeometry.Proj.toSpecCoeff ℬr ≫ V.left.isoSpec.inv := by
      rw [HodgeAtoms.affineBundleBasisComparison_hom_comp_projectiveBundleπ,
        AlgebraicGeometry.IsAffineOpen.isoSpec_inv_ι,
        AlgebraicGeometry.IsAffineOpen.fromSpec_top]
    have he₀_proj : e₀.hom ≫ AlgebraicGeometry.Proj.toSpecCoeff ℬr =
        AlgebraicGeometry.Proj.toSpecCoeff 𝒜r := by
      rw [AlgebraicGeometry.Proj.mapIso_hom]
      refine AlgebraicGeometry.Proj.map_toSpecCoeff _ fRen _ fun r => ?_
      apply Subtype.ext
      change MvPolynomial.rename Equiv.ulift (MvPolynomial.C r) = MvPolynomial.C r
      exact MvPolynomial.rename_C Equiv.ulift r
    change (e₀.hom ≫ e₁.hom) ≫ Qπ = AlgebraicGeometry.Proj.toSpecCoeff 𝒜r ≫ V.left.isoSpec.inv
    rw [Category.assoc, he₁_proj, ← Category.assoc, he₀_proj]
  have heCmp_O1 : Nonempty ((Scheme.Modules.pullback cmp.hom).obj
      (schemeTautologicalO1 ⟨M_dual.obj, inferInstance⟩).obj ≅
      AlgebraicGeometry.Proj.twistingSheaf 𝒜r 1) := by
    obtain ⟨e1_O1⟩ := HodgeAtoms.affineBundleBasisComparison_pullback_schemeTautologicalO1
      M_dual.obj (ULift.{u} (Fin (r' + 1))) b_dual
    have hX_mem : ∀ i : ULift.{u} (Fin (r' + 1)),
        (MvPolynomial.X i : MvPolynomial (ULift.{u} (Fin (r' + 1))) R) ∈ ℬr 1 :=
      fun i => MvPolynomial.isHomogeneous_X R i
    have hX_cov : ⨆ i : ULift.{u} (Fin (r' + 1)),
        AlgebraicGeometry.Proj.basicOpen ℬr (MvPolynomial.X i) = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      have hx : e₀.inv x ∈ ⨆ j : Fin (r' + 1),
          AlgebraicGeometry.Proj.basicOpen 𝒜r (MvPolynomial.X j) := by
        rw [Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top R r']
        trivial
      obtain ⟨j, hj⟩ : ∃ j : Fin (r' + 1),
          e₀.inv x ∈ AlgebraicGeometry.Proj.basicOpen 𝒜r (MvPolynomial.X j) := by
        simpa using hx
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨ULift.up j, ?_⟩
      intro hmem
      apply hj
      have hg_X : gRen (MvPolynomial.X j) = MvPolynomial.X (ULift.up j) := by
        change MvPolynomial.rename Equiv.ulift.symm (MvPolynomial.X j) = MvPolynomial.X (ULift.up j)
        exact MvPolynomial.rename_X Equiv.ulift.symm j
      rw [AlgebraicGeometry.Proj.mapIso_inv]
      change gRen (MvPolynomial.X j) ∈ x.asHomogeneousIdeal
      rw [hg_X]
      exact hmem
    have he0_O1 : (Scheme.Modules.pullback e₀.hom).obj (AlgebraicGeometry.Proj.twistingSheaf ℬr 1) ≅
        AlgebraicGeometry.Proj.twistingSheaf 𝒜r 1 := by
      rw [AlgebraicGeometry.Proj.mapIso_hom]
      exact AlgebraicGeometry.Proj.pullbackTwistingSheafIso fRen _
        (fun i : ULift.{u} (Fin (r' + 1)) => MvPolynomial.X i) hX_mem hX_cov 1
    exact ⟨((Scheme.Modules.pullbackComp e₀.hom e₁.hom).app _).symm ≪≫
      (Scheme.Modules.pullback e₀.hom).mapIso e1_O1 ≪≫ he0_O1⟩
  -- Step 3: Build the proper fiberwise equivalence `φ : StackOver.Hom SPr P` and its quasi-inverse `φ_inv`.
  obtain ⟨hAlg, equiv, hEquiv, hFormula⟩ :=
    stack_projective_bundle_chart_concrete_rep SV hTV.1 F_et hF_et xV_hom
  obtain ⟨nat, _hNatId, _hNatComp, hProj⟩ :=
    stack_projective_bundle_chart_yoneda_naturality SV hTV.1 F_et hF_et xV_hom equiv hEquiv hFormula
  let R₀ : SpaceRep p.left xV_hom :=
    { space := yoneda.obj Q
      isAlgebraicSpace := hAlg
      equiv := equiv
      isEquivalence := hEquiv
      naturality := nat }
  have hR₀_base : R₀.toBase = yoneda.map Qπ := by
    ext b q
    exact hProj b (ULift.up (Discrete.mk q))
  let fCmp : SPr.X.toSchPseudofunctor ⟶ (schemeStack Q).toSchPseudofunctor :=
    schemeStackMap cmp.hom
  let φ₀ : (schemeStack Q).toSchPseudofunctor ⟶ P.X.toSchPseudofunctor :=
    R₀.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left xV_hom
  let φ_left : StackInGroupoids.Hom SPr.X P.X := fCmp ≫ φ₀
  have hφp_iso : Nonempty (((show SPr.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor from φ_left) ≫
      (show P.X.toSchPseudofunctor ⟶ SV.X.toSchPseudofunctor from p.left)) ≅
      (show SPr.X.toSchPseudofunctor ⟶ SV.X.toSchPseudofunctor from πr.left)) := by
    let eMid : φ₀ ≫ (show P.X.toSchPseudofunctor ⟶ SV.X.toSchPseudofunctor from p.left) ≅
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map Qπ) :=
      CategoryTheory.Bicategory.associator R₀.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left xV_hom) p.left ≪≫
        CategoryTheory.Bicategory.whiskerLeftIso R₀.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.iso p.left xV_hom) ≪≫
        (CategoryTheory.Bicategory.associator R₀.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left xV_hom) xV_hom).symm ≪≫
        CategoryTheory.Bicategory.whiskerRightIso
          (SpaceRep.bicategoricalEquivalenceToBase R₀) xV_hom ≪≫
        CategoryTheory.Bicategory.rightUnitor (HodgeAtoms.Stack.ofPresheafHom R₀.toBase) ≪≫
        eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hR₀_base)
    have hcomp_eq : (fCmp ≫
        (show (schemeStack Q).toSchPseudofunctor ⟶ SV.X.toSchPseudofunctor from
          HodgeAtoms.Stack.ofPresheafHom (yoneda.map Qπ))) = πr.left := by
      have hleft : πr.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map πr_sch) :=
        StackOver.ofAlgSpaceMap_left _
      rw [hleft]
      refine (ofPresheafHom_comp_algSpace
        (A := AlgSpace.ofScheme.obj Pr) (B := AlgSpace.ofScheme.obj Q)
        (C := AlgSpace.ofScheme.obj V.left) (yoneda.map cmp.hom) (yoneda.map Qπ)).symm.trans ?_
      exact congrArg HodgeAtoms.Stack.ofPresheafHom
        ((yoneda.map_comp cmp.hom Qπ).symm.trans (congrArg yoneda.map hcmp_proj))
    exact ⟨CategoryTheory.Bicategory.associator fCmp φ₀ p.left ≪≫
      CategoryTheory.Bicategory.whiskerLeftIso fCmp eMid ≪≫
      eqToIso hcomp_eq⟩
  let φ : StackOver.Hom SPr P := StackOver.Hom.mk' φ_left (by
    intro T x
    obtain ⟨eφp⟩ := hφp_iso
    have hp_str : P.str ((φ_left.app (.mk (Opposite.op T))).toFunctor.obj x) =
        SV.str ((p.left.app (.mk (Opposite.op T))).toFunctor.obj
          ((φ_left.app (.mk (Opposite.op T))).toFunctor.obj x)) := by
      have hcomm : p.left.vcomp SV.toBase = P.toBase := CategoryTheory.Over.w p
      dsimp [StackOver.str]
      rw [← hcomm]
      rfl
    have hπr_str : SV.str ((πr.left.app (.mk (Opposite.op T))).toFunctor.obj x) = SPr.str x := by
      have hcomm : πr.left.vcomp SV.toBase = SPr.toBase := CategoryTheory.Over.w πr
      dsimp [StackOver.str]
      rw [← hcomm]
      rfl
    have heq_obj : (p.left.app (.mk (Opposite.op T))).toFunctor.obj
          ((φ_left.app (.mk (Opposite.op T))).toFunctor.obj x) =
        (πr.left.app (.mk (Opposite.op T))).toFunctor.obj x := by
      have hhom := (eφp.hom.as.app (.mk (Opposite.op T))).toNatTrans.app x
      exact ULift.ext (Discrete.ext (Discrete.eq_of_hom hhom))
    rw [hp_str, heq_obj, hπr_str])
  have hφ_equiv : φ.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    have hDiscEq : ∀ {α : Type u} {a b : ULift.{u + 1} (Discrete α)}
        (p q : @Quiver.Hom _ (CategoryTheory.uliftCategory (C := Discrete α)).toQuiver a b),
        p = q := fun _ _ => Subsingleton.elim _ _
    have h1 : ((schemeStackMap cmp.hom).app (.mk (Opposite.op T))).toFunctor.IsEquivalence := by
      refine (CategoryTheory.Equivalence.mk
        ((schemeStackMap cmp.hom).app (.mk (Opposite.op T))).toFunctor
        ((schemeStackMap cmp.inv).app (.mk (Opposite.op T))).toFunctor
        (NatIso.ofComponents (fun z => eqToIso (by
          rcases z with ⟨⟨f⟩⟩
          exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (T ⟶ Pr))))
            (by dsimp [schemeStackMap, ofPresheafHom, Pseudofunctor.ofPresheafMap]; rw [Category.assoc, cmp.hom_inv_id, Category.comp_id])))
          (fun _ => hDiscEq _ _))
        (NatIso.ofComponents (fun z => eqToIso (by
          rcases z with ⟨⟨f⟩⟩
          exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (T ⟶ Q))))
            (by dsimp [schemeStackMap, ofPresheafHom, Pseudofunctor.ofPresheafMap]; rw [Category.assoc, cmp.inv_hom_id, Category.comp_id])))
          (fun _ => hDiscEq _ _))).isEquivalence_functor
    have hBicEquivApp : ∀ {A B : SchPseudofunctor.{u}} (E : A ≌ B)
        (b : LocallyDiscrete Scheme.{u}ᵒᵖ), (E.hom.app b).toFunctor.IsEquivalence := by
      intro A B E b
      exact (CategoryTheory.Equivalence.mk (E.hom.app b).toFunctor (E.inv.app b).toFunctor
        (NatIso.ofComponents
          (fun z =>
            { hom := (E.unit.hom.as.app b).toNatTrans.app z
              inv := (E.unit.inv.as.app b).toNatTrans.app z
              hom_inv_id := congrArg (fun η => (η.as.app b).toNatTrans.app z) E.unit.hom_inv_id
              inv_hom_id := congrArg (fun η => (η.as.app b).toNatTrans.app z) E.unit.inv_hom_id })
          (fun f => (E.unit.hom.as.app b).toNatTrans.naturality f))
        (NatIso.ofComponents
          (fun z =>
            { hom := (E.counit.hom.as.app b).toNatTrans.app z
              inv := (E.counit.inv.as.app b).toNatTrans.app z
              hom_inv_id := congrArg (fun η => (η.as.app b).toNatTrans.app z) E.counit.hom_inv_id
              inv_hom_id := congrArg (fun η => (η.as.app b).toNatTrans.app z) E.counit.inv_hom_id })
          (fun f => (E.counit.hom.as.app b).toNatTrans.naturality f))).isEquivalence_functor
    have hCompEquiv : ∀ {A B C : SchPseudofunctor.{u}} (f : A ⟶ B) (g : B ⟶ C)
        (b : LocallyDiscrete Scheme.{u}ᵒᵖ),
        (f.app b).toFunctor.IsEquivalence → (g.app b).toFunctor.IsEquivalence →
        ((f ≫ g).app b).toFunctor.IsEquivalence := fun f g b hf hg => by
      haveI := hf; haveI := hg
      exact ((f.app b).toFunctor.asEquivalence.trans
        (g.app b).toFunctor.asEquivalence).isEquivalence_functor
    have h2 : (R₀.bicategoricalEquivalence.hom.app (.mk (Opposite.op T))).toFunctor.IsEquivalence :=
      hBicEquivApp R₀.bicategoricalEquivalence (.mk (Opposite.op T))
    have h3 : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left xV_hom).app
        (.mk (Opposite.op T))).toFunctor.IsEquivalence :=
      @TauCeti.Stack.twoFiberProduct.isEquivalence_fst_app.{u + 1, u}
        _ _ _ _ _ p.left xV_hom (.mk (Opposite.op T))
        CategoryTheory.Equivalence.refl.isEquivalence_functor
    exact hCompEquiv fCmp φ₀ (.mk (Opposite.op T)) h1
      (hCompEquiv R₀.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left xV_hom)
        (.mk (Opposite.op T)) h2 h3)
  have hφ_proper : IsProperMorphismDMStacks hSPr hP φ :=
    (equiv_isProper_flat_pureDimensionZero hSPr hP φ hφ_equiv).1
  have hφ_app_equiv : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (φ.left.app b).toFunctor.IsEquivalence :=
    fun ⟨b⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff φ.left).mp hφ_equiv b.unop
  letI := hφ_app_equiv
  let E_eq := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence φ.left
  let φ_inv : StackOver.Hom P SPr := StackOver.Hom.mk' E_eq.inv (by
    intro T y
    have hcou := (E_eq.counit.hom.as.app (.mk (Opposite.op T))).toNatTrans.app y
    have hφ_str : P.str ((φ.left.app (.mk (Opposite.op T))).toFunctor.obj
        ((E_eq.inv.app (.mk (Opposite.op T))).toFunctor.obj y)) =
        SPr.str ((E_eq.inv.app (.mk (Opposite.op T))).toFunctor.obj y) := by
      have hcomm : φ.left.vcomp P.toBase = SPr.toBase := CategoryTheory.Over.w φ
      dsimp [StackOver.str]
      rw [← hcomm]
      rfl
    have hP_iso : P.str ((φ.left.app (.mk (Opposite.op T))).toFunctor.obj
        ((E_eq.inv.app (.mk (Opposite.op T))).toFunctor.obj y)) = P.str y := by
      dsimp [StackOver.str]
      exact Discrete.eq_of_hom ((P.toBase.app (.mk (Opposite.op T))).toFunctor.map hcou)
    exact hφ_str.symm.trans hP_iso)
  have hφ_inv_equiv : φ_inv.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    exact (φ.left.app (.mk (Opposite.op T))).toFunctor.asEquivalence.symm.isEquivalence_functor
  have hφ_inv_proper : IsProperMorphismDMStacks hP hSPr φ_inv :=
    (equiv_isProper_flat_pureDimensionZero hP hSPr φ_inv hφ_inv_equiv).1
  -- Step 4: Flat pullback of `[WV]` along `p` equals `[Z]` with `Z.W.objects.prop = ⊤`, and `φ_* [WPr] = [Z]`.
  obtain ⟨Z, hZ, hmr, hcompZ, _, hflat, _⟩ :=
    segreZero_generator_pullback_cycle SV hTV (Nat.succ_pos r') gF hgF m ⟨WV, hWVdim, hm⟩
  have hZ_top : Z.W.objects.prop = ⊤ := by
    obtain ⟨fPts, hfPts_cont, hfPts_mk⟩ :=
      exists_continuous_points_map_mk (X := WPr.W.toStack) (Y := P.X)
        ((WPr.W.inclusionOver SPr).left.vcomp φ.left)
    have hfPts_surj : Function.Surjective fPts := by
      intro q
      obtain ⟨b, rfl⟩ := Quot.exists_rep q
      have := hφ_app_equiv (.mk (Opposite.op b.S))
      let y₀ := (φ.left.app (.mk (Opposite.op b.S))).toFunctor.objPreimage b.x
      let iY := (φ.left.app (.mk (Opposite.op b.S))).toFunctor.objObjPreimageIso b.x
      let a : StackFieldPoint WPr.W.toStack.toSchPseudofunctor :=
        ⟨b.S, b.isSpecOfField, ⟨y₀, by rw [hWPr_top]; trivial⟩⟩
      refine ⟨Quot.mk _ a, (hfPts_mk a).trans ?_⟩
      exact (Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 b.S, 𝟙 b.S,
        ⟨(P.X.toSchPseudofunctor.map (𝟙 b.S).op.toLoc).toFunctor.mapIso iY.symm⟩⟩).symm
    have hIrred_univ : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology P.X) Set.univ := by
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points WPr.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology WPr.W.toStack
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points P.X) :=
        dmFiniteTypeProperStacks.pointsTopology P.X
      haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points WPr.W.toStack) := WPr.irreducible
      have h1 : IsIrreducible (fPts '' Set.univ) :=
        (IrreducibleSpace.isIrreducible_univ
          (dmFiniteTypeProperStacks.points WPr.W.toStack)).image fPts hfPts_cont.continuousOn
      rwa [Set.image_univ, hfPts_surj.range_eq] at h1
    obtain ⟨Ztop, hZtop_fp⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible P hP
      Set.univ (@isClosed_univ _ (dmFiniteTypeProperStacks.pointsTopology P.X)) hIrred_univ
    have hZtop_eq_top : Ztop.W.objects.prop = ⊤ := by
      have hmap := IntegralClosedSubstack.map_mem_of_fieldPoints WPr
        ((WPr.W.inclusionOver SPr).left.vcomp φ.left) Ztop.W (fun a => by
          exact (hZtop_fp ⟨a.S, a.isSpecOfField, _⟩).mpr (Set.mem_univ _))
      funext T y
      apply propext
      constructor
      · intro _; trivial
      · intro _
        have := hφ_app_equiv T
        let y₀ := (φ.left.app T).toFunctor.objPreimage y
        let iY := (φ.left.app T).toFunctor.objObjPreimageIso y
        have hmem₀ : Ztop.W.objects.prop T ((φ.left.app T).toFunctor.obj y₀) :=
          hmap T ⟨y₀, by rw [hWPr_top]; trivial⟩
        exact (Ztop.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T).of_iso iY hmem₀
    have hZ_le_Ztop : Z.W ≤ Ztop.W := fun T x _ => by
      change Ztop.W.objects.prop T x
      rw [hZtop_eq_top]; trivial
    have hZtop_inv : IsContainedInInverseImage p.left WV.W Ztop.W :=
      (isContainedInInverseImage_iff p.left WV.W Ztop.W).mpr fun T x _ => by
        change WV.W.objects.prop T _; rw [hWVtop]; trivial
    have hZtop_le_Z : Ztop.W ≤ Z.W := hcompZ.2 Ztop hZtop_inv hZ_le_Ztop
    funext T y
    apply propext
    exact ⟨fun _ => trivial, fun _ => hZtop_le_Z T y (by
      change Ztop.W.objects.prop T y; rw [hZtop_eq_top]; trivial)⟩
  have hZdim_eq : Z.dimension = WithBot.some (Int.toNat (m + (r' : ℤ)) : ℕ∞) := by
    simpa [Nat.add_sub_cancel] using hZ
  have hFlat_eq : rationalChowFlatPullback hP hTV p hpFlat r' hpRelDim m
        ((rationalChowQuotientComparison SV hTV m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ)))) =
      (rationalChowQuotientComparison P hP (m + (r' : ℤ))).exists.choose
        (Submodule.Quotient.mk (Finsupp.single ⟨Z, hZdim_eq, by omega⟩ (1 : ℚ))) := by
    rw [rationalChowFlatPullback_def, LinearMap.comp_apply, LinearMap.comp_apply]
    have hsymm : ((rationalChowQuotientComparison SV hTV m).exists.choose.symm.toLinearMap)
        ((rationalChowQuotientComparison SV hTV m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ)))) =
        Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ)) :=
      (rationalChowQuotientComparison SV hTV m).exists.choose.symm_apply_apply _
    rw [hsymm, FlatPullback_mkQ, Submodule.mapQ_apply]
    exact congrArg (rationalChowQuotientComparison P hP (m + (r' : ℤ))).exists.choose
      (congrArg Submodule.Quotient.mk hflat)
  have hPush_WPr : chowProperPushforward K (m + (r' : ℤ)) hSPr hP φ hφ_proper
        ((rationalChowQuotientComparison SPr hSPr (m + (r' : ℤ))).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WPr, hWPr_dim, by omega⟩ (1 : ℚ)))) =
      (rationalChowQuotientComparison P hP (m + (r' : ℤ))).exists.choose
        (Submodule.Quotient.mk (Finsupp.single ⟨Z, hZdim_eq, by omega⟩ (1 : ℚ))) :=
    segreZero_wholeClass_pushforward_of_equiv_aux hP hSPr φ hφ_equiv hφ_proper
      φ_inv hφ_inv_equiv hφ_inv_proper ⟨E_eq.unit.symm⟩
      (m + (r' : ℤ)) (by omega) WPr hWPr_top hWPr_dim Z hZ_top hZdim_eq
  -- Step 5: Pull back `taut.twisting` along `φ`, identify its pullback at `id_Pr` with `𝒪_{Pr}(1)`,
  -- and transport `S_{r'}(gF)([WV])`.
  let taut := stackTautologicalLineSubbundle SV hTV.1 gF hgF
  let M : StackFiniteLocallyFreeModule SPr.X := stackFiniteLocallyFree_pullback φ.left taut.twisting
  have hM_rank : ∀ x (t : x.base), (M.pullback x).rank t = 1 :=
    fun x t => taut.twisting_rank_eq ((Pseudofunctor.CoGrothendieck.map φ.left).obj x) t
  have heM : Nonempty ((M.pullback (⟨Pr, ⟨⟨𝟙 Pr⟩⟩⟩ : SPr.X.toSchPseudofunctor.CoGrothendieck)).obj ≅
      AlgebraicGeometry.Proj.twistingSheaf 𝒜r 1) := by
    obtain ⟨eCmp⟩ := heCmp_O1
    let ptPr : SPr.X.toSchPseudofunctor.CoGrothendieck := ⟨Pr, ⟨⟨𝟙 Pr⟩⟩⟩
    let yPr : P.X.toSchPseudofunctor.CoGrothendieck :=
      (Pseudofunctor.CoGrothendieck.map φ.left).obj ptPr
    -- Unfold `yPr.fiber` via `hFormula` at `b = op Pr` and `p_cmp = ⟨⟨𝟙 Pr ≫ cmp.hom⟩⟩`.
    let bPr : Scheme.{u}ᵒᵖ := Opposite.op Pr
    let p_cmp : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Q)).obj ⟨bPr⟩ :=
      ((schemeStackMap cmp.hom).app ⟨bPr⟩).toFunctor.obj ⟨⟨𝟙 Pr⟩⟩
    have hpt_eq : CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q) bPr p_cmp =
        cmp.hom := Category.id_comp cmp.hom
    let ptQ : Pr ⟶ Q :=
      CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q) bPr p_cmp
    let sndObj : (schemeStack V.left).toSchPseudofunctor.obj ⟨bPr⟩ :=
      (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V.left) bPr).symm
        (ptQ ≫ Qπ)
    let xb : X.obj ⟨bPr⟩ := (xV_hom.app ⟨bPr⟩).toFunctor.obj sndObj
    let ap : (⟨Pr, xb⟩ : X.CoGrothendieck) ⟶ tObj :=
      { base := ptQ ≫ Qπ
        fiber := ((E_yon.unitIso.hom.app xV_hom).as.app ⟨bPr⟩).toNatTrans.app sndObj }
    let sp : (stackProjectiveBundleSections hTV.1 F_et hF_et).obj (Opposite.op ⟨Pr, xb⟩) :=
      ⟨(projectiveBundleTestMap_isPullback hTV.1 F_et hF_et ap).lift ptQ (𝟙 Pr)
          (Category.id_comp _).symm,
        (projectiveBundleTestMap_isPullback hTV.1 F_et hF_et ap).lift_snd ptQ (𝟙 Pr) _⟩
    have hyPr_fiber : yPr.fiber = ⟨xb, ULift.up (Discrete.mk sp)⟩ := by
      have h1 : (R₀.bicategoricalEquivalence.hom.app ⟨bPr⟩).toFunctor.obj p_cmp =
          ⟨⟨xb, ULift.up (Discrete.mk sp)⟩, sndObj, Iso.refl _⟩ :=
        (SpaceRep.bicategoricalEquivalence_hom_app_obj R₀ bPr p_cmp).trans (hFormula bPr p_cmp)
      change ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left xV_hom).app ⟨bPr⟩).toFunctor.obj
          ((R₀.bicategoricalEquivalence.hom.app ⟨bPr⟩).toFunctor.obj p_cmp) = _
      rw [h1]
      rfl
    let yPr' : P.X.toSchPseudofunctor.CoGrothendieck := ⟨Pr, ⟨xb, ULift.up (Discrete.mk sp)⟩⟩
    have hCongrLine : ∀ {a b : P.X.toSchPseudofunctor.obj ⟨bPr⟩} (_hab : a = b),
        (tautologicalLineObj SV hTV.1 F_et hF_et ⟨Pr, a⟩).dual =
          (tautologicalLineObj SV hTV.1 F_et hF_et ⟨Pr, b⟩).dual := by
      intro a b hab; subst hab; rfl
    have hyPr_dual_eq : (tautologicalLineObj SV hTV.1 F_et hF_et yPr).dual =
        (tautologicalLineObj SV hTV.1 F_et hF_et yPr').dual :=
      hCongrLine hyPr_fiber
    -- Now compute `tautologicalLineObj SV hTV.1 F_et hF_et yPr'` via `schemeTautologicalLineBaseChange`.
    have hs_comp : (stackProjTestSection SV hTV.1 F_et hF_et yPr').1 ≫
        projectiveBundleTestMap hTV.1 F_et hF_et ap = cmp.hom := by
      have hlift : sp.1 ≫ projectiveBundleTestMap hTV.1 F_et hF_et ap = ptQ :=
        (projectiveBundleTestMap_isPullback hTV.1 F_et hF_et ap).lift_fst ptQ (𝟙 Pr) _
      exact hlift.trans hpt_eq
    let D_tObj : QuasicoherentSheaf V.left :=
      ⟨M_dual.obj, projectiveBundleTestDual_quasiCoherent hTV.1 F_et hF_et tObj⟩
    let D_xb : QuasicoherentSheaf Pr :=
      ⟨(projectiveBundleTestDual hTV.1 F_et hF_et ⟨Pr, xb⟩).obj,
        projectiveBundleTestDual_quasiCoherent hTV.1 F_et hF_et ⟨Pr, xb⟩⟩
    let eBC : (FiniteLocallyFreeSheaf.pullback (projectiveBundleTestMap hTV.1 F_et hF_et ap)).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D_tObj)) ≅
        (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D_xb) :=
      schemeTautologicalLineBaseChange ap.base D_tObj D_xb
        (projectiveBundleTestDualIso hTV.1 F_et hF_et ap)
    let O1_Q : FiniteLocallyFreeSheaf Q :=
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D_tObj)
    have hLine_eq_dual : (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D_tObj) =
        O1_Q.dual := by
      apply ObjectProperty.FullSubcategory.ext
      exact InvertibleSheaf.dual_obj (schemeTautologicalO1 D_tObj)
    let eLine : tautologicalLineObj SV hTV.1 F_et hF_et yPr' ≅
        ((FiniteLocallyFreeSheaf.pullback cmp.hom).obj O1_Q).dual :=
      (FiniteLocallyFreeSheaf.pullback (stackProjTestSection SV hTV.1 F_et hF_et yPr').1).mapIso
          eBC.symm ≪≫
        (FiniteLocallyFreeSheaf.pullbackComp
          (stackProjTestSection SV hTV.1 F_et hF_et yPr').1
          (projectiveBundleTestMap hTV.1 F_et hF_et ap)).app _ ≪≫
        finiteLocallyFreePullbackCongr hs_comp _ ≪≫
        (FiniteLocallyFreeSheaf.pullback cmp.hom).mapIso (eqToIso hLine_eq_dual) ≪≫
        FiniteLocallyFreeSheaf.pullbackDualIso cmp.hom O1_Q
    let eTw : M.pullback ptPr ≅ (FiniteLocallyFreeSheaf.pullback cmp.hom).obj O1_Q :=
      eqToIso (taut.twisting_pullback_eq yPr) ≪≫
        eqToIso hyPr_dual_eq ≪≫
        FiniteLocallyFreeSheaf.dualFunctor.mapIso eLine.op.symm ≪≫
        (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback cmp.hom).obj O1_Q)).symm
    exact ⟨(ObjectProperty.ι _).mapIso eTw ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj cmp.hom O1_Q) ≪≫ eCmp⟩
  -- Assemble the Segre operation transport equality.
  refine ⟨φ, hφ_proper, M, hM_rank, hφp_iso, heM, ?_⟩
  dsimp only
  let L := stackFiniteLocallyFree_toEtale M
  have : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf SPr.X.toSchPseudofunctor) L :=
    etaleModuleHasRank_one_isInvertible L
      (stackFiniteLocallyFree_toEtale_hasRank hSPr.1 M 1 hM_rank)
  let L_taut := stackFiniteLocallyFree_toEtale taut.twisting
  have : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L_taut :=
    etaleModuleHasRank_one_isInvertible L_taut
      (stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.twisting 1 taut.twisting_rank_eq)
  let pL := rationalSectionPullbackTarget φ.left hSPr.1 hP.1 L_taut
  have : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf SPr.X.toSchPseudofunctor) pL :=
    isInvertible_rationalSectionPullbackTarget _ _ _ L_taut inferInstance
  obtain ⟨eL⟩ := stackFiniteLocallyFree_toEtale_pullback_iso φ.left hP.1 hSPr.1 taut.twisting
  have hSY := projectiveBundlePullbackSY SV hTV gF r' hgF m r'
    ((rationalChowQuotientComparison SV hTV m).exists.choose
      (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ))))
  have hcastMerge : ∀ {a b c : ℤ} (h₁ : a = b) (h₂ : b = c) (x : rationalChowGroup SV.X a),
      cast (congrArg (rationalChowGroup SV.X) h₂) (cast (congrArg (rationalChowGroup SV.X) h₁) x) =
        cast (congrArg (rationalChowGroup SV.X) (h₁.trans h₂)) x := by
    intro a b c h₁ h₂ x; cases h₁; cases h₂; rfl
  have hproj := firstChernChowOperationIter_properPushforward hSPr hP φ hφ_proper L_taut r'
    (m + (r' : ℤ))
    ((rationalChowQuotientComparison SPr hSPr (m + (r' : ℤ))).exists.choose
      (Submodule.Quotient.mk (Finsupp.single ⟨WPr, hWPr_dim, by omega⟩ (1 : ℚ))))
  have hcongr := LinearMap.congr_fun
    (firstChernChowOperationIter_iso_congr SPr hSPr pL L eL r' (m + (r' : ℤ)))
    ((rationalChowQuotientComparison SPr hSPr (m + (r' : ℤ))).exists.choose
      (Submodule.Quotient.mk (Finsupp.single ⟨WPr, hWPr_dim, by omega⟩ (1 : ℚ))))
  rw [hSY, hcastMerge (by push_cast; omega) (by push_cast; omega), hFlat_eq, ← hPush_WPr,
    ← hproj, hcongr]

end HodgeAtoms.Stack
