module

public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.embedding_chart_cover
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.free_refinement
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.representative_neighborhood
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_cover_representative_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

/-- For a map from a Deligne–Mumford stack to an algebraic stack locally of finite type after every scheme base change, fix a cotangent presentation and a derived arrow into it with a global two-term locally free presentation. Given a finite locally free module identifying on the étale site with the dual of the negative term, every point maps fppf locally to the point of an embedding chart with affine ambient scheme admitting a conormal frame for this arrow and identification. -/
theorem exists_isConormalFrame_affine (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (hLft : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) S),
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (A : RelativeDmCotangentPresentation p)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS) (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.neg.dual) (x : X.toSchPseudofunctor.CoGrothendieck) :
    ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
      ∃ (c : RelativeConeEmbeddingChart p) (n : ℕ)
        (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (s : Fin n → N.carrier.val.obj (op c.point)),
        IsConormalFrame hX hS A P.differential (P.iso.hom ≫ m) N dualIso c w s ∧
          IsAffine c.P ∧
          Nonempty (restrictPoint x f ⟶ c.point) := by
  let R : Sieve x.base :=
    { arrows := fun _ f => ∃ c : RelativeConeEmbeddingChart p,
        HasConormalRepresentative hX hS A P.differential (P.iso.hom ≫ m) c ∧
        IsAffine c.P ∧
        Nonempty (restrictPoint x f ⟶ c.point)
      downward_closed := by
        rintro T T' f ⟨c, hc, haff, ⟨φ⟩⟩ g
        obtain ⟨σ, _⟩ := exists_restrictPoint_lift (restrictPointMap x (g ≫ f)) f g rfl
        exact ⟨c, hc, haff, ⟨σ ≫ φ⟩⟩ }
  refine ⟨R, ?_, ?_⟩
  · obtain ⟨S₀, hS₀, lift⟩ := exists_embeddingChartPointCover (p := p) hX hS hLft x
    refine Scheme.fppfTopology.transitive hS₀ R ?_
    intro T f hf
    obtain ⟨c, ⟨φ⟩⟩ := lift f hf
    obtain ⟨S₁, hS₁, rep⟩ := exists_conormalRepresentativeCover_affine hX hS A P m c
    refine Scheme.fppfTopology.superset_covering ?_ (Scheme.fppfTopology.pullback_stable φ.base hS₁)
    intro V g hg
    obtain ⟨c', hc', haff', ⟨ψ⟩⟩ := rep (g ≫ φ.base) hg
    let θ := restrictPointMap (restrictPoint x f) g
    obtain ⟨σ, _⟩ := exists_restrictPoint_section (θ ≫ restrictPointMap x f)
    obtain ⟨τ, _⟩ := exists_restrictPoint_lift (θ ≫ φ) (g ≫ φ.base) (𝟙 V) (Category.id_comp _)
    exact ⟨c', hc', haff', ⟨σ ≫ τ ≫ ψ⟩⟩
  · rintro T f ⟨c, hc, haff, hφ⟩
    obtain ⟨n, w, s, h⟩ := exists_conormalFrameSections hX hS A P.differential
      (P.iso.hom ≫ m) N dualIso c hc
    exact ⟨c, n, w, s, h, haff, hφ⟩

end HodgeAtoms.Stack
