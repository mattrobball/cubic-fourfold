module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eval_affine
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison_gen.api
import HodgeAtoms.Nodes.def.stack_layer.represented_global_sections_evaluation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spec_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.rank_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_frame
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
open TauCeti.SheafOfModules (ringCatSheaf)

/-- For a section on an étale chart it suffices to test generation on
affine refinements admitting simultaneous frames of two given lines. -/
theorem bigJFixed_frame_test {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (M N : SheafOfModules (structureSheaf Q.toSchPseudofunctor))
    (hM : EtaleModuleHasRank M 1) (hN : EtaleModuleHasRank N 1)
    (U : AlgebraicSpaceEtaleObject Q.toSchPseudofunctor) :
    let R := ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor)
    let G := fun (P : SheafOfModules.{1} R) (W : AlgebraicSpaceEtaleObject Q.toSchPseudofunctor) =>
      ∃ m : P.val.obj (op W), ∀ V (i : V ⟶ W), Function.Bijective
        (fun r : R.obj.obj (op V) => r • P.val.restrictₛₗ i.op m)
    let F := SheafOfModules.restrictScalars (structureSheafComparison Q).hom
    ∀ (L : SheafOfModules.{1} R) (s : L.val.obj (op U)),
      (∀ (A : CommRingCat.{0}) (v : StackInGroupoids.Hom (schemeStack (Spec A)) Q)
        (hv : IsRepresentableWith (HoldsViaSome @Etale) v),
        let W : AlgebraicSpaceEtaleObject Q.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj (Spec A),v,hv⟩
        ∀ i : W ⟶ U, G (F.obj M) W → G (F.obj N) W →
          Function.Bijective (fun r : R.obj.obj (op W) => r • L.val.map i.op s)) →
      ∀ V (f : V ⟶ U), Function.Bijective (fun r : R.obj.obj (op V) => r • L.val.map f.op s) := by
  intro R G F L s h
  obtain ⟨q,hq,eq⟩ := hM.exists_frames
  obtain ⟨p,hp,ep⟩ := hN.exists_frames
  have aux : ∀ (P : SheafOfModules.{1} R) V W, (W ⟶ V) → G P V → G P W := by
    rintro P V W g ⟨m,hm⟩
    refine ⟨P.val.map g.op m, ?_⟩
    intro D i
    change Function.Bijective (fun r : R.obj.obj (op D) =>
      r • P.val.map i.op (P.val.map g.op m))
    rw [← PresheafOfModules.map_comp_apply, ← op_comp]
    exact hm D (i ≫ g)
  apply bigJFixed_section_frame L U s
  intro V f
  obtain ⟨S,hS,hb⟩ := HodgeAtoms.bigJFixed_spec_cover hQ q.coversTop p.coversTop V
  refine ⟨S,hS,?_⟩
  intro W i hi
  obtain ⟨A,v,hv,rfl,⟨j,⟨a⟩⟩,⟨k,⟨b⟩⟩⟩ := hb i hi
  exact h A v hv (i ≫ f)
    (aux _ _ _ a (bigJFixed_rank_cover (structureSheafComparison Q) M q eq j))
    (aux _ _ _ b (bigJFixed_rank_cover (structureSheafComparison Q) N p ep k))
end HodgeAtoms.Stack
