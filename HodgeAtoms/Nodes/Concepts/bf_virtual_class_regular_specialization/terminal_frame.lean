module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_local
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_criterion
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.exists_through
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.closed_substack
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_line_comparison
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.globalTwoTermPresentation.with_dual.api

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fixed_presentation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.point_transport

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.identified_terms

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frame
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frame.api

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_independent

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_independent

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks


/-- At a chart with terminal point, the pulled cone test can be made with
the specified chart arrow on every member of a covering sieve. -/
theorem regularSpecialization_terminalFrame
    {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
    (geometry' : F.ConeHypotheses hX' hB' p' r₁ r₀)
    (compatible : E.IsBaseChangeCompatible F g.left i.left e)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ P.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre P.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))))
    (V₁' : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r₁
      (stackFiniteLocallyFree_pullback g.left M₁))
    (Good : ∀ (c : RelativeConeEmbeddingChart p'.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → (stackFiniteLocallyFree_pullback g.left M₁).carrier.val.obj (op c.point)), Prop)
        (frame : ∀ c n w s, Good c n w s → IsPulledConormalFrame g.left i.left e
          hX.1 hX'.1 hB.1 hB'.1 E.presentation F.presentation P E.morphism M₁ b₁ c w s)
        (cover : ∀ x : X'.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
    (C : RelativeConeEmbeddingChart p'.left) (n : ℕ)
    (w : letI := C.isClosedImmersion; Fin n → Γ(C.i.conormal.obj, ⊤))
    (s : Fin n → (stackFiniteLocallyFree_pullback g.left M₁).carrier.val.obj (op C.point))
    (hc : IsPulledConormalFrame g.left i.left e hX.1 hX'.1 hB.1 hB'.1 E.presentation F.presentation
      P E.morphism M₁ b₁ C w s)
    (ht : IsTerminal C.point)
    (x : X'.X.toSchPseudofunctor.CoGrothendieck)
    (m : (stackFiniteLocallyFree_pullback g.left M₁).carrier.val.obj (op x)) (φ : x ⟶ C.point) :
    conePointSieve (stackFiniteLocallyFree_pullbackMap g.left δ) Good x m ∈ Scheme.fppfTopology x.base ↔
      ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
        ConePointEquationAt C w (stackFiniteLocallyFree_pullbackMap g.left δ) s
          (restrictPointMap x f ≫ φ)
          ((stackFiniteLocallyFree_pullback g.left M₁).carrier.val.map (restrictPointMap x f).op m) := by
  let One := fun (c : RelativeConeEmbeddingChart p'.left) (k : ℕ)
      (u : letI := c.isClosedImmersion; Fin k → Γ(c.i.conormal.obj, ⊤))
      (v : Fin k → (stackFiniteLocallyFree_pullback g.left M₁).carrier.val.obj (op c.point)) =>
    c = C ∧ k = n ∧ HEq u w ∧ HEq v s
  have self : One C n w s := ⟨rfl, rfl, HEq.rfl, HEq.rfl⟩
  refine (regularSpecialization_pulledIndependent hX hX' hB hB' p p' g i e E F geometry'
    compatible M₁ M₀ δ P b₀ b₁ hb V₁' Good frame cover One ?_ ?_ x m).trans ?_
  · rintro c k u v ⟨rfl, rfl, hu, hv⟩
    cases eq_of_heq hu
    cases eq_of_heq hv
    exact hc
  · intro y
    exact ⟨⊤, Scheme.fppfTopology.top_mem _, fun _ _ _ => ⟨C, n, w, s, self, ⟨ht.from _⟩⟩⟩
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    intro T f hf
    obtain ⟨c, k, u, v, ho, ψ, hψ⟩ := (conePointSieve_apply (N₀ := stackFiniteLocallyFree_pullback g.left M₀)
      (N := stackFiniteLocallyFree_pullback g.left M₁) (δ := stackFiniteLocallyFree_pullbackMap g.left δ)
      (Good := One) (x := x) (m := m) f).mp hf
    obtain ⟨rfl, rfl, hu, hv⟩ := ho
    cases eq_of_heq hu
    cases eq_of_heq hv
    rwa [ht.hom_ext ψ (restrictPointMap x f ≫ φ)] at hψ
  · rintro ⟨R, hR, h⟩
    refine Scheme.fppfTopology.superset_covering ?_ hR
    intro T f hf
    exact (conePointSieve_apply (N₀ := stackFiniteLocallyFree_pullback g.left M₀)
      (N := stackFiniteLocallyFree_pullback g.left M₁) (δ := stackFiniteLocallyFree_pullbackMap g.left δ)
      (Good := One) (x := x) (m := m) f).mpr ⟨C, n, w, s, self, _, h f hf⟩

end HodgeAtoms.Stack
