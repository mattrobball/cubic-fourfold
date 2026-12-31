module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalLine
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalIsomorphism
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_pullbackAdditive
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveBundle__trivialDual_isIso
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Oka.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.RingTheory.RegularLocalRing.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import TauCeti.Topology.Sheaves.Presheaf


public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory TopologicalSpace Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open HodgeAtoms.Stack
open scoped DirectSum

namespace HodgeAtoms

namespace ChernOpOne

lemma isIso_app_of_iso {X Z : Scheme.{0}} (e : X ≅ Z) (V : Z.Opens) :
    IsIso (e.hom.app V) :=
  e.hom.isIso_app V fun x _ => ⟨e.inv x, by
    rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl⟩

lemma projectiveBundleπ_isIso_of_invertible
    (Y : Scheme.{0}) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) :
    let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y 1 :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFixedRankOne Y).obj L
    let B : FiniteLocallyFreeSheaf Y := ⟨E.obj.obj, E.obj.property⟩
    let D : QuasicoherentSheaf Y := Stack.dualQuasicoherent B
    let F : Y.Modules := D.obj
    haveI : F.IsQuasicoherent := D.property
    IsIso F.projectiveBundleπ := by
  classical
  intro E B D F
  have : SheafOfModules.isInvertible Y L.obj := L.property
  have : F.IsQuasicoherent := D.property
  let p : F.projectiveBundle ⟶ Y := F.projectiveBundleπ
  have hB_eq : B.obj = L.obj := by
    change ((InvertibleSheaf.toFixedRankOne Y).obj L).obj.obj = L.obj
    rw [InvertibleSheaf.toFixedRankOne_obj_obj]
    rfl
  have hp_iso : IsIso p := by
    have hTriv := fun y : Y => Scheme.Modules.exists_mem_trivialization L.obj y
    choose U tU hyU using hTriv
    let 𝒰 : Y.OpenCover := Y.openCoverOfIsOpenCover (fun y : Y => U y)
      (TopologicalSpace.IsOpenCover.mk (by
        rw [eq_top_iff]
        intro y _
        exact Opens.mem_iSup.mpr ⟨y, hyU y⟩))
    rw [← MorphismProperty.isomorphisms.iff,
      IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme) 𝒰]
    intro y
    rw [MorphismProperty.isomorphisms.iff]
    let Uy : Scheme.{0} := (U y).toScheme
    let ιy : Uy ⟶ Y := (U y).ι
    -- Trivialize `B|_{U y} ≅ O_{U y}` using `tU y`.
    let O_Uy : InvertibleSheaf Uy := InvertibleSheaf.trivial Uy
    let B_Uy : FiniteLocallyFreeSheaf Uy := (InvertibleSheaf.toFiniteLocallyFree Uy).obj O_Uy
    let ODual_Uy : QuasicoherentSheaf Uy := Stack.dualQuasicoherent B_Uy
    let F_Uy : Uy.Modules := ODual_Uy.obj
    have : F_Uy.IsQuasicoherent := ODual_Uy.property
    let eB : (FiniteLocallyFreeSheaf.pullback ιy).obj B ≅ B_Uy :=
      ObjectProperty.isoMk _
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ιy B) ≪≫
         (Scheme.Modules.pullback ιy).mapIso (eqToIso hB_eq) ≪≫
         ((Scheme.Modules.restrictFunctorIsoPullback ιy).app L.obj).symm ≪≫
         Scheme.Modules.restrictIsoFreeOfOverIsoFree L.obj (U y) (tU y).symm ≪≫
         eqToIso (InvertibleSheaf.trivial_obj Uy).symm)
    let eD : (Scheme.Modules.pullback ιy).obj D.obj ≅ F_Uy :=
      Stack.dualPullbackIsoOfIso ιy B B_Uy eB
    have hpb := Stack.projectiveBundleMap_ofIso_isPullback ιy D.obj F_Uy eD
    have : IsIso F_Uy.projectiveBundleπ :=
      Stack.projectiveBundleπ_trivialDual_isIso Uy
    have hIsoPb : IsIso (pullback.snd p ιy) := by
      let eP : F_Uy.projectiveBundle ≅ pullback p ιy :=
        hpb.isoPullback
      have htri : eP.hom ≫ pullback.snd p ιy = F_Uy.projectiveBundleπ :=
        hpb.isoPullback_hom_snd
      have : IsIso (eP.hom ≫ pullback.snd p ιy) := htri ▸ inferInstance
      exact IsIso.of_isIso_comp_left eP.hom (pullback.snd p ιy)
    exact hIsoPb
  exact hp_iso

lemma relProj_basicOpen_eq_top
    (Y : Scheme.{0}) (D : QuasicoherentSheaf Y)
    (U : Y.Opens) (hU : IsAffineOpen U)
    (tD : _root_.SheafOfModules.free (R := Y.ringCatSheaf.over U) PUnit ≅ D.obj.over U) :
    let F : Y.Modules := D.obj
    let A := (gradedSymmetricAlgebra Y).obj D
    let deg1 : F ⟶ A.obj.X 1 :=
      ((gradedSymmetricAlgebraDegreeOneIso Y).inv.app D).hom ≫
        eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj A 1)
    let d0 : Γ(F, U) := Scheme.Modules.trivializationGenerator F tD
    let a0 : Γ(A.obj.X 1, U) := deg1.app U d0
    let f0 : ⨁ n, Γ(A.obj.X n, U) := DirectSum.of _ 1 a0
    Proj.basicOpen (A.obj.gradedSectionsGrading U) f0 = ⊤ := by
  classical
  intro F A deg1 d0 a0 f0
  have hSpan : Submodule.span Γ(Y, U) ({d0} : Set Γ(F, U)) = ⊤ := by
    rw [eq_top_iff]
    intro s _
    let r : Γ(Y, U) :=
      Scheme.Modules.trivializationCoordinate F tD (𝟙 U) s
    have hs : s = r • d0 := by
      have h := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        F tD (𝟙 U) s
      simpa [r, d0] using h
    rw [hs]
    exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
  rw [eq_top_iff]
  intro 𝔭 _
  by_contra hmem
  have hf0_in : f0 ∈ 𝔭.asHomogeneousIdeal := by
    change ¬ (f0 ∉ 𝔭.asHomogeneousIdeal) at hmem
    exact not_not.mp hmem
  have hDeg1 : ∀ b : Γ(A.obj.X 1, U), DirectSum.of _ 1 b ∈ 𝔭.asHomogeneousIdeal := by
    intro b
    let deg1Inv : A.obj.X 1 ⟶ F :=
      eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj A 1).symm ≫
        ((gradedSymmetricAlgebraDegreeOneIso Y).hom.app D).hom
    let s : Γ(F, U) := deg1Inv.app U b
    have hs_eq : deg1.app U s = b := by
      have hcomp : deg1Inv ≫ deg1 = 𝟙 (A.obj.X 1) := by
        have hih : ((gradedSymmetricAlgebraDegreeOneIso Y).hom.app D).hom ≫
            ((gradedSymmetricAlgebraDegreeOneIso Y).inv.app D).hom = 𝟙 _ :=
          congrArg (fun f => f.hom)
            ((gradedSymmetricAlgebraDegreeOneIso Y).hom_inv_id_app D)
        exact (Category.assoc _ _ _).trans
          ((congrArg (eqToHom _ ≫ ·) ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ eqToHom _) hih).trans (Category.id_comp _)))).trans
            ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))
      have happ := congrArg (fun φ => Scheme.Modules.Hom.app φ U b) hcomp
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at happ
      exact happ
    obtain ⟨r, hr⟩ : ∃ r : Γ(Y, U), s = r • d0 := by
      have hmemS : s ∈ Submodule.span Γ(Y, U) ({d0} : Set Γ(F, U)) := by
        rw [hSpan]; trivial
      rw [Submodule.mem_span_singleton] at hmemS
      obtain ⟨r, hr⟩ := hmemS
      exact ⟨r, hr.symm⟩
    have hb_eq : b = r • a0 := by
      rw [← hs_eq, hr, Scheme.Modules.Hom.app_smul]
    have hof_eq : DirectSum.of (fun n => Γ(A.obj.X n, U)) 1 b =
        algebraMap Γ(Y, U) (⨁ n, Γ(A.obj.X n, U)) r * f0 := by
      rw [hb_eq, ← Algebra.smul_def]
      exact map_smul (DirectSum.lof Γ(Y, U) ℕ (fun n => Γ(A.obj.X n, U)) 1) r a0
    rw [hof_eq]
    exact 𝔭.asHomogeneousIdeal.toIdeal.mul_mem_left _ hf0_in
  have hDiffAll : ∀ g : ⨁ n, Γ(A.obj.X n, U),
      ∃ c ∈ A.obj.gradedSectionsGrading U 0, g - c ∈ 𝔭.asHomogeneousIdeal.toIdeal := by
    intro g
    have hgen := TauCeti.AlgebraicGeometry.adjoin_gradedSectionsGrading_one_gradedSymmetricAlgebra_eq_top
      D hU
    have hmemAdj : g ∈ Algebra.adjoin Γ(Y, U) (A.obj.gradedSectionsGrading U 1 : Set _) := by
      rw [hgen]; trivial
    induction hmemAdj using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := DirectSum.mem_summand.mp hx
      exact ⟨0, zero_mem _, by rw [sub_zero]; exact hDeg1 b⟩
    | algebraMap r =>
      refine ⟨algebraMap Γ(Y, U) (⨁ n, Γ(A.obj.X n, U)) r, ?_, ?_⟩
      · rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (SetLike.GradedOne.one_mem)
      · rw [sub_self]
        exact 𝔭.asHomogeneousIdeal.toIdeal.zero_mem
    | add u v _ _ hu hv =>
      obtain ⟨c₁, hc₁, hu'⟩ := hu
      obtain ⟨c₂, hc₂, hv'⟩ := hv
      refine ⟨c₁ + c₂, add_mem hc₁ hc₂, ?_⟩
      have hadd : (u + v) - (c₁ + c₂) = (u - c₁) + (v - c₂) := by abel
      rw [hadd]
      exact 𝔭.asHomogeneousIdeal.toIdeal.add_mem hu' hv'
    | mul u v _ _ hu hv =>
      obtain ⟨c₁, hc₁, hu'⟩ := hu
      obtain ⟨c₂, hc₂, hv'⟩ := hv
      refine ⟨c₁ * c₂, ?_, ?_⟩
      · simpa only [zero_add] using SetLike.GradedMul.mul_mem hc₁ hc₂
      · have hmul : u * v - c₁ * c₂ = (u - c₁) * v + c₁ * (v - c₂) := by ring
        rw [hmul]
        exact 𝔭.asHomogeneousIdeal.toIdeal.add_mem
          (𝔭.asHomogeneousIdeal.toIdeal.mul_mem_right _ hu')
          (𝔭.asHomogeneousIdeal.toIdeal.mul_mem_left _ hv')
  have hIrr : HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U) ≤
      𝔭.asHomogeneousIdeal := by
    intro g hg
    obtain ⟨c, hc, hDiff⟩ := hDiffAll g
    have hProjMem : GradedRing.proj (A.obj.gradedSectionsGrading U) 0 (g - c) ∈
        𝔭.asHomogeneousIdeal.toIdeal :=
      𝔭.asHomogeneousIdeal.2 0 hDiff
    have hg0 : GradedRing.proj (A.obj.gradedSectionsGrading U) 0 g = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff _ g).mp hg
    have hc0 : GradedRing.proj (A.obj.gradedSectionsGrading U) 0 c = c := by
      change (DirectSum.decompose (A.obj.gradedSectionsGrading U) c 0 : _) = c
      rw [DirectSum.decompose_of_mem_same (A.obj.gradedSectionsGrading U) hc]
    rw [map_sub, hg0, hc0, zero_sub] at hProjMem
    have hcMem : c ∈ 𝔭.asHomogeneousIdeal.toIdeal := by
      simpa using 𝔭.asHomogeneousIdeal.toIdeal.neg_mem hProjMem
    have hgEq : g = (g - c) + c := by abel
    rw [hgEq]
    exact 𝔭.asHomogeneousIdeal.toIdeal.add_mem hDiff hcMem
  exact 𝔭.not_irrelevant_le hIrr

lemma relProj_deg1_map_isIso
    (Y : Scheme.{0}) (D : QuasicoherentSheaf Y)
    (hF_inv : SheafOfModules.isInvertible Y D.obj)
    (hpRel_iso : IsIso ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase) :
    let F : Y.Modules := D.obj
    let A := (gradedSymmetricAlgebra Y).obj D
    let pRel : A.obj.relativeProj ⟶ Y := A.obj.relativeProjToBase
    let deg1 : F ⟶ A.obj.X 1 :=
      ((gradedSymmetricAlgebraDegreeOneIso Y).inv.app D).hom ≫
        eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj A 1)
    let ψ : F ⟶ (Scheme.Modules.pushforward pRel).obj (A.obj.relativeProjTwistingSheaf 1) :=
      deg1 ≫ A.obj.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl
    IsIso ψ := by
  classical
  intro F A pRel deg1 ψ
  have : F.IsQuasicoherent := D.property
  have hψ_iso : IsIso ψ := by
        have hCover : ∀ y : Y, ∃ (U : Y.Opens) (hU : IsAffineOpen U),
            y ∈ U ∧ Nonempty (_root_.SheafOfModules.free (R := Y.ringCatSheaf.over U) PUnit ≅
              F.over U) := by
          intro y
          obtain ⟨V, tV, hyV⟩ := Scheme.Modules.exists_mem_trivialization F y
          obtain ⟨U, hU, hyU, hUV⟩ :=
            (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens Y)) hyV
          refine ⟨U, hU, hyU, ⟨?_⟩⟩
          let iUV : U ⟶ V := homOfLE hUV
          exact (TauCeti.SheafOfModules.overMapFreePUnitIso (R := Y.ringCatSheaf) iUV).symm ≪≫
            (_root_.SheafOfModules.overMap Y.ringCatSheaf iUV).mapIso tV ≪≫
            (_root_.SheafOfModules.overFunctorMap Y.ringCatSheaf iUV).app F
        choose U hUaff hyU hTrivU using hCover
        have hO1rel_inv : SheafOfModules.isInvertible A.obj.relativeProj
            (A.obj.relativeProjTwistingSheaf 1) :=
          A.obj.isInvertible_relativeProjTwistingSheaf
            (Stack.gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1
        have : (A.obj.relativeProjTwistingSheaf 1).IsQuasicoherent :=
          TauCeti.AlgebraicGeometry.SheafOfModules.isQuasicoherent_of_isInvertible
        have : ((Scheme.Modules.pushforward pRel).obj
            (A.obj.relativeProjTwistingSheaf 1)).IsQuasicoherent := inferInstance
        refine Scheme.Modules.Hom.isIso_of_bijective_app ψ hUaff (by
          rw [eq_top_iff]
          intro y _
          exact Opens.mem_iSup.mpr ⟨y, hyU y⟩) fun y => ?_
        let Uy : Y.AffineZariskiSite := ⟨U y, hUaff y⟩
        let tD := (hTrivU y).some
        let d0 : Γ(F, U y) := Scheme.Modules.trivializationGenerator F tD
        let a0 : Γ(A.obj.X 1, U y) := deg1.app (U y) d0
        let f0 : ⨁ n, Γ(A.obj.X n, U y) := DirectSum.of _ 1 a0
        have hf0_mem : f0 ∈ A.obj.gradedSectionsGrading (U y) 1 :=
          A.obj.of_mem_gradedSectionsGrading 1 a0
        have hBasicTop : Proj.basicOpen (A.obj.gradedSectionsGrading (U y)) f0 = ⊤ :=
          relProj_basicOpen_eq_top Y D (U y) (hUaff y) tD
        let ιChart : Proj (A.obj.gradedSectionsGrading (U y)) ⟶ A.obj.relativeProj :=
          A.obj.relativeProjCover.f Uy
        have : IsOpenImmersion ιChart := A.obj.relativeProjCover.map_prop Uy
        have hιChart_range : ιChart.opensRange = pRel ⁻¹ᵁ (U y) :=
          (A.obj.relativeProjToBase_preimage Uy).symm
        let eChart : Proj (A.obj.gradedSectionsGrading (U y)) ≅ (U y).toScheme := by
          let e1 : Proj (A.obj.gradedSectionsGrading (U y)) ≅ (pRel ⁻¹ᵁ U y).toScheme :=
            ιChart.isoOpensRange ≪≫ Scheme.isoOfEq _ hιChart_range
          let pRes : (pRel ⁻¹ᵁ U y).toScheme ⟶ (U y).toScheme := pRel ∣_ (U y)
          have : IsIso pRes := inferInstance
          exact e1 ≪≫ asIso pRes
        have heChart_comp : eChart.hom ≫ (U y).ι = ιChart ≫ pRel := by
          dsimp only [eChart]
          rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc]
          change ιChart.isoOpensRange.hom ≫ (Scheme.isoOfEq _ hιChart_range).hom ≫
            (pRel ∣_ U y) ≫ (U y).ι = ιChart ≫ pRel
          rw [morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc, Scheme.Hom.isoOpensRange_hom_ι_assoc]
        -- `πUy` is bijective and `(ιChart ≫ pRel).app (U y)`-semilinear.
        let πUy := ((A.obj.relativeProjTwistingSheafGlueData 1).π Uy).app (pRel ⁻¹ᵁ U y)
        have hπUy_bij : Function.Bijective πUy :=
          (A.obj.relativeProjTwistingSheafGlueData 1).bijective_π_app
            (A.obj.bijective_relativeProjTwistingSheafGlueData_map_app 1)
            (A.obj.relativeProjToBase_preimage Uy).le
        let chartPre : (Proj (A.obj.gradedSectionsGrading (U y))).Opens :=
          ιChart ⁻¹ᵁ (pRel ⁻¹ᵁ U y)
        have hChartPre_le : chartPre ≤ Proj.basicOpen (A.obj.gradedSectionsGrading (U y)) f0 := by
          rw [hBasicTop]; exact le_top
        -- `(ιChart ≫ pRel).app (U y) : Γ(Y, U y) → Γ(Proj, chartPre)` is bijective!
        have hRingBij : Function.Bijective ((ιChart ≫ pRel).app (U y)) := by
          have hAppEq : (ιChart ≫ pRel).app (U y) =
              (eChart.hom ≫ (U y).ι).app (U y) ≫
                (Proj (A.obj.gradedSectionsGrading (U y))).presheaf.map
                  (eqToHom (by rw [heChart_comp])).op := by
            generalize h : eChart.hom ≫ (U y).ι = g at heChart_comp ⊢
            subst heChart_comp
            rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
          have hUι : IsIso ((U y).ι.app (U y)) := by
            have hIm : (U y).ι ''ᵁ ((U y).ι ⁻¹ᵁ U y) = U y := by
              ext x
              constructor
              · rintro ⟨z, hz, rfl⟩; exact hz
              · intro hx; exact ⟨⟨x, hx⟩, hx, rfl⟩
            have hEq : (U y).ι.app (U y) = Y.presheaf.map (eqToHom hIm).op := by
              simp [Scheme.Hom.app_eq_appLE]
              congr 1
            rw [hEq]
            exact Functor.map_isIso Y.presheaf (eqToHom hIm).op
          have hEChart : IsIso (eChart.hom.app ((U y).ι ⁻¹ᵁ U y)) :=
            isIso_app_of_iso eChart ((U y).ι ⁻¹ᵁ U y)
          have hCompIso : IsIso ((eChart.hom ≫ (U y).ι).app (U y)) := by
            rw [Scheme.Hom.comp_app]
            exact @IsIso.comp_isIso _ _ _ _ _ _ _ hUι hEChart
          have : IsIso ((ιChart ≫ pRel).app (U y)) := by
            rw [hAppEq]
            exact @IsIso.comp_isIso _ _ _ _ _ _ _ hCompIso inferInstance
          exact ConcreteCategory.bijective_of_isIso _
        let e2 := Proj.twistingSheaf.chartSectionsLinearEquiv 1 f0 hf0_mem chartPre hChartPre_le
        let Ψ : Γ(Y, U y) ≃ Γ(F, U y) :=
          (Scheme.Modules.trivializationCoordinate F tD (𝟙 (U y))).toEquiv.symm
        have hCompEq : ∀ r : Γ(Y, U y),
            πUy (ψ.app (U y) (Ψ r)) = e2 ((ιChart ≫ pRel).app (U y) r) := by
          intro r
          have hΨ : Ψ r = r • d0 := by
            have h := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
              F tD (𝟙 (U y)) (Ψ r)
            simpa [Ψ, d0] using h
          have hArg : ψ.app (U y) (Ψ r) =
              (A.obj.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app (U y) (r • a0) := by
            rw [hΨ]
            change (A.obj.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app (U y)
              (deg1.app (U y) (r • d0)) = _
            rw [Scheme.Modules.Hom.app_smul]
          rw [hArg]
          refine (CommMon.π_app_relativeProjToTwistingSheaf_app A.obj rfl Uy (r • a0)).trans ?_
          refine Proj.twistingSheaf.ext fun x => ?_
          have hv : (((ιChart ≫ pRel).app (U y) r).val x).val =
              Localization.mk (algebraMap Γ(Y, U y) (⨁ n, Γ(A.obj.X n, U y)) r) 1 := by
            rw [Scheme.Hom.app_eq_appLE]
            exact Proj.val_appLE_apply (hUaff y) _ _
              (A.obj.relativeProjCover_f_relativeProjToBase Uy) le_rfl r x
          have hof : (DirectSum.of (fun n => Γ(A.obj.X n, U y)) 1 (r • a0) :
                ⨁ n, Γ(A.obj.X n, U y)) =
              algebraMap Γ(Y, U y) (⨁ n, Γ(A.obj.X n, U y)) r * f0 := by
            rw [← Algebra.smul_def]
            dsimp only [f0]
            rw [← DirectSum.lof_eq_of Γ(Y, U y), ← DirectSum.lof_eq_of Γ(Y, U y),
              LinearMap.map_smul]
          let rProj : Γ(Proj (A.obj.gradedSectionsGrading (U y)), chartPre) :=
            (ιChart ≫ pRel).app (U y) r
          have h1 : (e2 rProj).val x =
              (rProj • Proj.twistingSheaf.chartGenerator 1 f0 hf0_mem chartPre hChartPre_le).val x :=
            congrArg (fun t => t.val x)
              (Proj.twistingSheaf.chartSectionsLinearEquiv_apply 1 f0 hf0_mem chartPre hChartPre_le
                rProj)
          have h2 : (rProj •
                Proj.twistingSheaf.chartGenerator 1 f0 hf0_mem chartPre hChartPre_le).val x =
              (rProj.val x).val *
                (Proj.twistingSheaf.chartGenerator 1 f0 hf0_mem chartPre hChartPre_le).val x :=
            Proj.twistingSheaf.smul_apply rProj
              (Proj.twistingSheaf.chartGenerator 1 f0 hf0_mem chartPre hChartPre_le) x
          have h3 : (Proj.twistingSheaf.chartGenerator 1 f0 hf0_mem chartPre hChartPre_le).val x =
              Localization.mk f0 1 := by
            have h30 := Proj.twistingSheaf.chartGenerator_apply 1 f0 hf0_mem chartPre hChartPre_le x
            refine h30.trans ?_
            congr 1
            simp
          exact (Proj.toTwistingSheaf_apply_apply ..).trans
            ((congrArg (Localization.mk · 1) hof).trans
              ((congrArg (Localization.mk _ ·) (one_mul 1).symm).trans
                ((Localization.mk_mul ..).symm.trans
                  ((congrArg₂ (· * ·) hv.symm h3.symm).trans
                    (h2.symm.trans h1.symm)))))
        have hBijComp : Function.Bijective (πUy ∘ ψ.app (U y) ∘ Ψ) := by
          have hFun : (πUy ∘ ψ.app (U y) ∘ Ψ) = e2 ∘ (ιChart ≫ pRel).app (U y) := funext hCompEq
          rw [hFun]
          exact e2.bijective.comp hRingBij
        exact (Function.Bijective.of_comp_iff _ Ψ.bijective).mp
          ((Function.Bijective.of_comp_iff' hπUy_bij _).mp hBijComp)
  exact hψ_iso

lemma relProjDegreeOneQuotient_isIso
    (Y : Scheme.{0}) (D : QuasicoherentSheaf Y)
    (hF_inv : SheafOfModules.isInvertible Y D.obj)
    (hpRel_iso : IsIso ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase) :
    IsIso (Stack.relProjDegreeOneQuotient D) := by
  -- The native rank-one theorem already applies without a projection hypothesis.
  clear hpRel_iso
  rw [Stack.relProjDegreeOneQuotient_def]
  exact @ProjectiveBundles.projectiveBundle.isIso_universalQuotient_of_isInvertible Y D.obj hF_inv

lemma invertible_doubleDual_iso (P : Scheme.{0}) (M : InvertibleSheaf P) :
    Nonempty (M.obj ≅ M.dual.dual.obj) := by
  refine ⟨((Scheme.Modules.isFiniteLocallyFree P).ι.mapIso
    (FiniteLocallyFreeSheaf.evalIso ((InvertibleSheaf.toFiniteLocallyFree P).obj M))) ≪≫
    eqToIso ?_⟩
  change M.obj.dual.dual = M.dual.dual.obj
  rw [InvertibleSheaf.dual_obj, InvertibleSheaf.dual_obj]

lemma pullback_O1_iso_of_invertible
    (Y : Scheme.{0}) (D : QuasicoherentSheaf Y)
    (hD_inv : SheafOfModules.isInvertible Y D.obj)
    (hpRel_iso : IsIso ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase) :
    let F : Y.Modules := D.obj
    haveI : F.IsQuasicoherent := D.property
    Nonempty ((Scheme.Modules.pullback F.projectiveBundleπ).obj D.obj ≅
      (Stack.schemeTautologicalO1 D).obj) := by
  intro F
  have : F.IsQuasicoherent := D.property
  let A := (gradedSymmetricAlgebra Y).obj D
  let e := Stack.projectiveBundleIsoRelativeProj D
  let he := Stack.projectiveBundleIsoRelativeProj_toBase D
  let O1rel : InvertibleSheaf A.obj.relativeProj :=
    ⟨A.obj.relativeProjTwistingSheaf 1,
      A.obj.isInvertible_relativeProjTwistingSheaf
        (Stack.gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩
  have : IsIso (Stack.relProjDegreeOneQuotient D) :=
    relProjDegreeOneQuotient_isIso Y D hD_inv hpRel_iso
  let iso1 : (Scheme.Modules.pullback F.projectiveBundleπ).obj D.obj ≅
      (Scheme.Modules.pullback (e.hom ≫ A.obj.relativeProjToBase)).obj D.obj :=
    (Scheme.Modules.pullbackCongr he.symm).app D.obj
  let iso2 : (Scheme.Modules.pullback (e.hom ≫ A.obj.relativeProjToBase)).obj D.obj ≅
      (Scheme.Modules.pullback e.hom).obj
        ((Scheme.Modules.pullback A.obj.relativeProjToBase).obj D.obj) :=
    ((Scheme.Modules.pullbackComp e.hom A.obj.relativeProjToBase).app D.obj).symm
  let iso3 : (Scheme.Modules.pullback e.hom).obj
        ((Scheme.Modules.pullback A.obj.relativeProjToBase).obj D.obj) ≅
      (Scheme.Modules.pullback e.hom).obj (A.obj.relativeProjTwistingSheaf 1) :=
    (Scheme.Modules.pullback e.hom).mapIso (asIso (Stack.relProjDegreeOneQuotient D))
  let iso4 : (Scheme.Modules.pullback e.hom).obj (A.obj.relativeProjTwistingSheaf 1) ≅
      (Stack.schemeTautologicalO1 D).obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj e.hom O1rel).symm
  exact ⟨iso1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4⟩

lemma pullback_dual_iso_O1_of_invertible
    (Y : Scheme.{0}) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) :
    let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y 1 :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFixedRankOne Y).obj L
    let B : FiniteLocallyFreeSheaf Y := ⟨E.obj.obj, E.obj.property⟩
    let D : QuasicoherentSheaf Y := Stack.dualQuasicoherent B
    let F : Y.Modules := D.obj
    haveI : F.IsQuasicoherent := D.property
    Nonempty ((Scheme.Modules.pullback F.projectiveBundleπ).obj L.dual.obj ≅
      (Stack.schemeTautologicalLine D).dual.obj) := by
  intro E B D F
  have : F.IsQuasicoherent := D.property
  let p : F.projectiveBundle ⟶ Y := F.projectiveBundleπ
  have hB_eq : B.obj = L.obj := by
    change ((InvertibleSheaf.toFixedRankOne Y).obj L).obj.obj = L.obj
    rw [InvertibleSheaf.toFixedRankOne_obj_obj]
    rfl
  have hD_eq : D.obj = L.dual.obj := by
    change B.obj.dual = L.dual.obj
    rw [hB_eq, InvertibleSheaf.dual_obj]
  have hp_iso : IsIso p := projectiveBundleπ_isIso_of_invertible Y L
  have hpRel_iso : IsIso ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase := by
    have heq := Stack.projectiveBundleIsoRelativeProj_toBase D
    have : IsIso ((Stack.projectiveBundleIsoRelativeProj D).hom ≫
        ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase) := heq ▸ hp_iso
    exact IsIso.of_isIso_comp_left (Stack.projectiveBundleIsoRelativeProj D).hom _
  have hF_inv : SheafOfModules.isInvertible Y D.obj := hD_eq ▸ L.dual.property
  obtain ⟨eO1⟩ := pullback_O1_iso_of_invertible Y D hF_inv hpRel_iso
  obtain ⟨eDouble⟩ := invertible_doubleDual_iso F.projectiveBundle (Stack.schemeTautologicalO1 D)
  exact ⟨(Scheme.Modules.pullback p).mapIso (eqToIso hD_eq.symm) ≪≫ eO1 ≪≫ eDouble⟩

end ChernOpOne

end HodgeAtoms
end
