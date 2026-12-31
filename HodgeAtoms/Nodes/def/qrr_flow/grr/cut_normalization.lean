module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.normalized_resolution
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.matched_flow
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_geometry
import HodgeAtoms.Nodes.«def».qrr_flow.grr.section_character
import HodgeAtoms.Nodes.«def».qrr_flow.symmetry
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».qrr_flow.grr.universal_atlas
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.etale_target_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.generated_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.generated_finite
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pretriangulated MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.Stack

namespace HodgeAtoms
open HodgeAtoms.Stack


open Stack SchemeEtaleZariski
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
set_option backward.isDefEq.respectTransparency false
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

set_option cleanup.letToHave false


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback
set_option backward.isDefEq.respectTransparency false

/-- Normalization on a cut expresses the glued index by the two resolved
branch indices and the character at the right attaching marking. -/
theorem qrrFlowGRRCutNormalization (Y : SmoothProjectiveComplexVariety)
    {nG nL nR : ℕ} {βG βL βR : H₂(Y)}
    {Q : StackOver (Spec (.of ℂ))} (hQ : IsSeparatedDMFiniteType Q)
    (fL : StackOver.Hom Q (stableMapDMRealization Y nL βL))
    (fR : StackOver.Hom Q (stableMapDMRealization Y nR βR))
    (fG : StackOver.Hom Q (stableMapDMRealization Y nG βG))
    (pfG : IsProperMorphismDMStacks hQ (stableMapDMRealization_dm Y nG βG) fG)
    {i : Fin nL} {j : Fin nR} {e : OneNodeMarks i j ≃ Fin nG}
    (cut : OneNodeCutGluing Y i j e fL fR fG)
    (D : StackFiniteLocallyFreeModule (schemeStack Y.scheme))
    (d : ℕ) (hd : ∀ x t, (D.pullback x).rank t = d)
    (V : FiniteLocallyFreeSheaf Y.scheme)
    (iso : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale D) ≅ (normalChartEtaleModule Y.scheme).obj V.obj) :
    let F := (normalChartEtaleModule Y.scheme).obj V.obj
    let hF := zariskiEtaleModule_isFiniteLocallyFree Y.scheme V
    let b := schemeStackMap (WidePullback.π (fun _ : Fin nR => Y.over.hom) j)
    let ev := (evaluationProductMorphism Y nR βR).left
    let U := stackFiniteLocallyFree_pullback ev (stackFiniteLocallyFree_pullback b D)
    let hU := stackFiniteLocallyFree_pullback_rank ev _ d (stackFiniteLocallyFree_pullback_rank b D d hd)
    ∃ (UL : StableMapUniversalCurve Y nL βL) (UR : StableMapUniversalCurve Y nR βR)
      (P : StableMapIndexResolution UL (stableMapDMRealization_dm Y nL βL).1 F)
      (T : StableMapIndexResolution UR (stableMapDMRealization_dm Y nR βR).1 F),
      ∀ (k : ℕ) (m : ℤ) (x : rationalChowGroup Q.X m),
        chowProperPushforward ℂ (m - (k : ℤ)) hQ (stableMapDMRealization_dm Y nG βG) fG pfG
          ((dmStackChernCharacter Q hQ).1 (stackFiniteLocallyFree_pullback fL.left P.EA)
              P.rankA (stackFiniteLocallyFree_pullback_rank fL.left P.EA P.rankA P.rank_A) k m x -
            (dmStackChernCharacter Q hQ).1 (stackFiniteLocallyFree_pullback fL.left P.EB)
              P.rankB (stackFiniteLocallyFree_pullback_rank fL.left P.EB P.rankB P.rank_B) k m x +
            (dmStackChernCharacter Q hQ).1 (stackFiniteLocallyFree_pullback fR.left T.EA)
              T.rankA (stackFiniteLocallyFree_pullback_rank fR.left T.EA T.rankA T.rank_A) k m x -
            (dmStackChernCharacter Q hQ).1 (stackFiniteLocallyFree_pullback fR.left T.EB)
              T.rankB (stackFiniteLocallyFree_pullback_rank fR.left T.EB T.rankB T.rank_B) k m x -
            (dmStackChernCharacter Q hQ).1 (stackFiniteLocallyFree_pullback fR.left U)
              d (stackFiniteLocallyFree_pullback_rank fR.left U d hU) k m x) =
          stableMapIndexChernCharacter nG βG F hF k m
            (chowProperPushforward ℂ m hQ (stableMapDMRealization_dm Y nG βG) fG pfG x) := by
  intro F hF b ev U hU
  obtain ⟨UG,AG,etG,surG⟩ := qrrFlowGRRUniversalAtlas Y nG βG
  obtain ⟨UL,AL,etL,surL⟩ := qrrFlowGRRUniversalAtlas Y nL βL
  obtain ⟨UR,AR,etR,surR⟩ := qrrFlowGRRUniversalAtlas Y nR βR
  obtain ⟨C,L,R,π,hC,data,hL,hR,l,r,σ,πL,πR,el,er,es,evG,uG,sqG,cG,uL,sqL,cL,
    uR,sqR,cR,ei,a₁,a₂,f,g,square,epi⟩ :=
    qrrFlowGRRCutGeometry Y hQ fL fR fG cut UG UL UR
  obtain ⟨P,T,h⟩ := qrrFlowGRRNormalizedResolution π hC hQ data hL hR l r σ πL πR el er es
    evG UG AG etG surG fG pfG sqG cG UL AL etL surL fL sqL cL UR AR etR surR fR sqR cR
    F hF D d hd iso square
  refine ⟨UL,UR,P,T,?_⟩
  have hm := (stableMapDMRealization_dm Y nR βR).1
  have ht := schemeStack_isDeligneMumford (schemePower Y.over nR).left
  have hy := schemeStack_isDeligneMumford Y.scheme
  obtain ⟨a⟩ := qrrFlowGRRBundleComp hm ht hy ev b _ rfl D
  obtain ⟨c⟩ := stackFiniteLocallyFree_toEtale_pullback_iso (ev.vcomp b) hy hm D
  obtain ⟨p⟩ := stackFiniteLocallyFree_toEtale_pullback_iso fR.left hm hQ.1 U
  obtain ⟨q⟩ := nonempty_iso_pullback_toEtale_of_twoIso hQ.1 hm hy fR.left (ev.vcomp b)
    (σ.vcomp evG) ei D (stackFiniteLocallyFree_toEtale U) ⟨c ≪≫ a.symm⟩
  intro k m x
  have he := dmStackChernCharacter_eq_of_toEtale_iso Q hQ
    (stackFiniteLocallyFree_pullback fR.left U) (stackFiniteLocallyFree_pullback (σ.vcomp evG) D)
    d (stackFiniteLocallyFree_pullback_rank fR.left U d hU)
    (stackFiniteLocallyFree_pullback_rank (σ.vcomp evG) D d hd) (p.symm ≪≫ q) k
  rw [he]
  exact h k m x

end HodgeAtoms
