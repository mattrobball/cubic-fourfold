module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pairing_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.finite_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_line_pullbacks
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_lambda_chow_bridge
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.def.chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prod_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_lift
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
local notation "Alg(" U ")" => (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom U))))

/-- The comparison 2-cell of a Cartesian square, read from bottom to top. -/
theorem bigJFixed_square_cell {A B C D : StackInGroupoids.{0}}
    {a : StackInGroupoids.Hom A B} {b : StackInGroupoids.Hom A C}
    {c : StackInGroupoids.Hom B D} {d : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian a b c d) :
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (b.vcomp d) (a.vcomp c)) := by
  obtain ⟨⟨_, _, _, Q, u, v, w, _⟩, hQ, hu, hv⟩ := h
  change Q = A.toSchPseudofunctor at hQ
  subst Q
  change HEq u a at hu
  change HEq v b at hv
  rw [eq_of_heq hu, eq_of_heq hv] at w
  exact ⟨w.symm⟩

/-- A comparison to the product sends flat lifts to the covering degree times flat lifts. -/
theorem bigJFixed_cover_push {M G : StackOver S}
    (hM : IsSeparatedDMFiniteType M) (hG : IsSeparatedDMFiniteType G)
    (B : Over S) (n : ℕ)
    (g : B ⟶ Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ))
    [IsFinite g.left] [Flat g.left] (d : ℕ)
    (hg : Stacks.Morphisms.IsFiniteLocallyFreeOfRank g.left d)
    (ρ : StackOver.Hom M G) (b : StackOver.Hom M Rep(B))
    (hs : IsTwoCartesian ρ.left b.left G.toBase Rep(B).toBase)
    (hρ : IsFlatMorphismDMStacks ρ.left) (dρ : IsPureRelativeDimensionDMStacks ρ.left n)
    (k : ℤ) (x : rationalChowGroup G.X k) (m : ℤ) (hm : k + n = m) :
  let P := StackOver.twoFibreProduct (toBaseHomL (projStack ℂ n)) (toBaseHomL G)
  let p := StackOver.twoFibreProductFst (toBaseHomL (projStack ℂ n)) (toBaseHomL G)
  let q := StackOver.twoFibreProductSnd (toBaseHomL (projStack ℂ n)) (toBaseHomL G)
  let hP : IsSeparatedDMFiniteType P := twoFibreProduct_dmFiniteType hG (baseStackL_dm ℂ)
    (projStack_dm ℂ n) (toBaseHomL G) (toBaseHomL (projStack ℂ n))
  let hq := projProductPr_flat_pureL ℂ n G hG
  ∃ (f : StackOver.Hom M P) (hf : IsProperMorphismDMStacks hM hP f),
    Nonempty ((show M.X.toSchPseudofunctor ⟶ G.X.toSchPseudofunctor from ρ.left) ≅ f.left.vcomp q.left) ∧
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (f.left.vcomp p.left) (b.left.vcomp (schemeStackMap g.left))) ∧
    chowProperPushforward ℂ m hM hP f hf
      (rationalChowReindex hm (rationalChowFlatPullback hM hG ρ hρ n dρ k x)) =
      (d : ℚ) • rationalChowReindex hm (rationalChowFlatPullback hP hG q hq.1 n hq.2 k x) := by
  intro P p q hP hq
  obtain ⟨f, hsq, he⟩ := bigJFixed_prod_compare B n g ρ b hs
  obtain ⟨hf, hy⟩ := bigJFixed_cover_lift hM hP hG g.left d hg b.left p.left f hsq
    ρ q he n hρ dρ hq.1 hq.2
  refine ⟨f, hf, he, bigJFixed_square_cell hsq, ?_⟩
  rw [chowProperPushforward_reindex hM hP f hf, hy, map_smul]

/-- Transport an identification with the direct pullback to the iterated pullback. -/
theorem bigJFixed_pull_comp {M P C : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hP : IsDeligneMumford P) (hC : IsDeligneMumford C)
    (f : StackInGroupoids.Hom M P) (p : StackInGroupoids.Hom P C)
    (p₀ : StackInGroupoids.Hom M C)
    (cell : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (f.vcomp p) p₀))
    (V : StackFiniteLocallyFreeModule C)
    (N : SheafOfModules.{1} (structureSheaf M.toSchPseudofunctor))
    (e : N ≅ rationalSectionPullbackTarget p₀ hM hC (stackFiniteLocallyFree_toEtale V)) :
    Nonempty (N ≅ rationalSectionPullbackTarget f hM hP
      (rationalSectionPullbackTarget p hP hC (stackFiniteLocallyFree_toEtale V))) := by
  obtain ⟨eP⟩ := stackFiniteLocallyFree_toEtale_pullback_iso p hC hP V
  let ef := rationalSectionPullbackTarget_mapIso f hM hP eP
  obtain ⟨eM⟩ := stackFiniteLocallyFree_toEtale_pullback_iso f hP hM (stackFiniteLocallyFree_pullback p V)
  obtain ⟨ec⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso f p p₀ (Classical.choice cell) V
  obtain ⟨et⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso ec
  obtain ⟨e₀⟩ := stackFiniteLocallyFree_toEtale_pullback_iso p₀ hC hM V
  exact ⟨e ≪≫ e₀ ≪≫ et.symm ≪≫ eM.symm ≪≫ ef.symm⟩

/-- Over a finite flat cover of projective space, capping a flat lift by
the pulled-back hyperplane computes the covering degree in top power. -/
theorem bigJFixed_cover_computation {M G : StackOver S}
    (hM : IsSeparatedDMFiniteType M) (hG : IsSeparatedDMFiniteType G)
    (B : Over S) (n : ℕ)
    (g : B ⟶ Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ))
    [IsFinite g.left] [Flat g.left] (d : ℕ)
    (hg : Stacks.Morphisms.IsFiniteLocallyFreeOfRank g.left d)
    (ρ : StackOver.Hom M G) (b : StackOver.Hom M Rep(B))
    (hs : IsTwoCartesian ρ.left b.left G.toBase Rep(B).toBase)
    (hρ : IsFlatMorphismDMStacks ρ.left) (dρ : IsPureRelativeDimensionDMStacks ρ.left n)
    (hp : IsProperMorphismDMStacks hM hG ρ)
    (N : SheafOfModules.{1} (structureSheaf M.X.toSchPseudofunctor))
    [hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor) N]
    (p₀ : StackInGroupoids.Hom M.X (projStack ℂ n).X)
    (hp₀ : p₀ = b.left.vcomp (schemeStackMap g.left))
    (e : N ≅ rationalSectionPullbackTarget p₀ hM.1
      (projStack_dm ℂ n).1 (stackFiniteLocallyFree_toEtale (stackProjSpaceO1 ℂ n)))
    (k : ℤ) (x : rationalChowGroup G.X k) (m : ℤ) (hm : k + n = m)
    (r : ℕ) (hr : r ≤ n) (t : ℤ) (ht : m - r = t) :
    chowProperPushforward ℂ t hM hG ρ hp (rationalChowReindex ht
      (firstChernChowOperationIter M hM N r m
        (rationalChowReindex hm (rationalChowFlatPullback hM hG ρ hρ n dρ k x)))) =
      if h : r = n then (d : ℚ) • rationalChowReindex (by omega : k = t) x else 0 := by
  let P := StackOver.twoFibreProduct (toBaseHomL (projStack ℂ n)) (toBaseHomL G)
  let p := StackOver.twoFibreProductFst (toBaseHomL (projStack ℂ n)) (toBaseHomL G)
  let q := StackOver.twoFibreProductSnd (toBaseHomL (projStack ℂ n)) (toBaseHomL G)
  let hP : IsSeparatedDMFiniteType P := twoFibreProduct_dmFiniteType hG (baseStackL_dm ℂ)
    (projStack_dm ℂ n) (toBaseHomL G) (toBaseHomL (projStack ℂ n))
  obtain ⟨f, hf, he, hcell, hpush⟩ :=
    bigJFixed_cover_push hM hG B n g d hg ρ b hs hρ dρ k x m hm
  have cell : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (f.left.vcomp p.left) p₀) := by
    rw [hp₀]
    exact hcell
  have hei := bigJFixed_pull_comp hM.1 hP.1 (projStack_dm ℂ n).1
    f.left p.left p₀ cell (stackProjSpaceO1 ℂ n) N e
  let y := rationalChowReindex hm (rationalChowFlatPullback hM hG ρ hρ n dρ k x)
  have h := bigJFixed_cover_cap G hG k x n hM f hf ρ hp he N (Classical.choice hei) d m hm y hpush r hr t ht
  exact h
end HodgeAtoms
