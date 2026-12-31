module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pairing_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.finite_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_line_pullbacks
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_lambda_chow_bridge
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.LineBundle.Pullback

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
local notation "Alg(" U ")" => (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom U))))

/-- The pullback of the hyperplane line `O(1)` along a scheme map `c : Z → P^n` inducing a test
map `u : Rep(Z) → M` over `p : M → P^n` has rank one, an invertible étale realization agreeing
with the two-step pullback of `O(1)` along `u` and `p`, and identity fibre the scheme pullback
of the identity fibre of `O(1)`. -/
theorem bigJFixed_test_line {M : StackOver S} (hM : IsSeparatedDMFiniteType M)
    (n : ℕ) (p : StackOver.Hom M (projStack ℂ n))
    (Z : Over S) [IsProjective Z.hom] (u : StackOver.Hom Rep(Z) M)
    (c : Z ⟶ Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ))
    (hc : schemeStackMap c.left = u.left.vcomp p.left) :
    let L := stackFiniteLocallyFree_toEtale (stackProjSpaceO1 ℂ n)
    let N := rationalSectionPullbackTarget p.left hM.1 (projStack_dm ℂ n).1 L
    ∃ (B : StackFiniteLocallyFreeModule Alg(Z).X) (D : InvertibleSheaf Z.left),
      (∀ (x : Alg(Z).X.toSchPseudofunctor.CoGrothendieck) (a : x.base), (B.pullback x).rank a = 1) ∧
      TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Alg(Z).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale B) ∧
      Nonempty (stackFiniteLocallyFree_toEtale B ≅ rationalSectionPullbackTarget u.left (schemeStackOver_dm_ft Z).1 hM.1 N) ∧
      Nonempty ((B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ D.obj) ∧
      Nonempty (D.obj ≅ (Scheme.Modules.pullback c.left).obj ((stackProjSpaceO1 ℂ n).pullback
        ⟨AlgebraicGeometry.ProjectiveSpace n ℂ, ⟨⟨𝟙 _⟩⟩⟩).obj) := by
  intro L N
  let Bmod : StackFiniteLocallyFreeModule Alg(Z).X :=
    stackFiniteLocallyFree_pullback (schemeStackMap c.left) (stackProjSpaceO1 ℂ n)
  have hRank : ∀ (x : Alg(Z).X.toSchPseudofunctor.CoGrothendieck) (a : x.base),
      (Bmod.pullback x).rank a = 1 :=
    stackFiniteLocallyFree_pullback_rank (schemeStackMap c.left) (stackProjSpaceO1 ℂ n) 1
      (stackProjSpaceO1_rank n)
  let idPn : (schemeStack (AlgebraicGeometry.ProjectiveSpace n ℂ)).toSchPseudofunctor.CoGrothendieck :=
    ⟨AlgebraicGeometry.ProjectiveSpace n ℂ, ⟨⟨𝟙 _⟩⟩⟩
  let LY : InvertibleSheaf (AlgebraicGeometry.ProjectiveSpace n ℂ) :=
    ⟨((stackProjSpaceO1 ℂ n).pullback idPn).obj,
      (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one
        ((stackProjSpaceO1 ℂ n).pullback idPn)).mpr (stackProjSpaceO1_rank n idPn)⟩
  let D : InvertibleSheaf Z.left := (InvertibleSheaf.pullback c.left).obj LY
  have hInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Alg(Z).X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale Bmod) :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank (schemeStackOver_dm_ft Z).1 Bmod 1 hRank)
  have hIso : Nonempty (stackFiniteLocallyFree_toEtale Bmod ≅
      rationalSectionPullbackTarget u.left (schemeStackOver_dm_ft Z).1 hM.1 N) := by
    obtain ⟨e1⟩ := stackFiniteLocallyFree_toEtale_pullback_iso p.left
      (projStack_dm ℂ n).1 hM.1 (stackProjSpaceO1 ℂ n)
    obtain ⟨e2⟩ := stackFiniteLocallyFree_toEtale_pullback_iso u.left hM.1
      (schemeStackOver_dm_ft Z).1 (stackFiniteLocallyFree_pullback p.left (stackProjSpaceO1 ℂ n))
    obtain ⟨eCarr⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso u.left p.left
      (schemeStackMap c.left) (eqToIso hc.symm) (stackProjSpaceO1 ℂ n)
    let e3 := stackFiniteLocallyFree_toEtaleIso_of_carrierIso eCarr
    let ePull := rationalSectionPullbackTarget_mapIso u.left (schemeStackOver_dm_ft Z).1 hM.1
      e1.symm
    exact ⟨e3.symm ≪≫ e2.symm ≪≫ ePull⟩
  have hD1 : Nonempty ((Bmod.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ D.obj) :=
    Stack.stackFiniteLocallyFree_pullback_schemeStackMap_id_iso c.left (stackProjSpaceO1 ℂ n) LY
      (Iso.refl _)
  have hD2 : Nonempty (D.obj ≅ (Scheme.Modules.pullback c.left).obj
      ((stackProjSpaceO1 ℂ n).pullback
        ⟨AlgebraicGeometry.ProjectiveSpace n ℂ, ⟨⟨𝟙 _⟩⟩⟩).obj) :=
    ⟨eqToIso (InvertibleSheaf.pullback_obj_obj c.left LY)⟩
  exact ⟨Bmod, D, hRank, hInv, hIso, hD1, hD2⟩

end HodgeAtoms
