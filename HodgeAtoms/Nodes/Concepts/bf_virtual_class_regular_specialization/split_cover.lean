module

public meta import HodgeAtoms.Blueprint.Attr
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.split_frame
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

/-- Affine charts with both terms split cover the source for the fppf topology. -/
theorem regularSpecialization_splitCover (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (hLft : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) S),
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (A : RelativeDmCotangentPresentation p)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS) (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.neg.dual) (x : X.toSchPseudofunctor.CoGrothendieck) :
    let Good := fun (c : RelativeConeEmbeddingChart p) (n : ℕ)
      (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
      (s : Fin n → N.carrier.val.obj (op c.point)) =>
      IsConormalFrame hX hS A P.differential (P.iso.hom ≫ m) N dualIso c w s ∧ IsAffine c.U ∧ IsAffine c.P ∧
          (let Z := (normalSheafChartEtaleObject c).object
           let R := structureSheafCommRing X.toSchPseudofunctor
           ∃ (k : ℕ)
             (ι : Fin k → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ P.zero.over Z))
             (π : Fin k → (P.zero.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
             ∑ i, π i ≫ ι i = 𝟙 _)
    ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
      ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point) := by
  classical
  intro Good
  let R : Sieve x.base :=
    { arrows := fun _ f => ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point)
      downward_closed := by
        rintro T T' f ⟨c, n, w, s, hc, ⟨φ⟩⟩ g
        obtain ⟨σ, _⟩ := exists_restrictPoint_lift (restrictPointMap x (g ≫ f)) f g rfl
        exact ⟨c, n, w, s, hc, ⟨σ ≫ φ⟩⟩ }
  refine ⟨R, ?_, fun _ _ h => h⟩
  obtain ⟨S₀, hS₀, lift⟩ := exists_embeddingChartPointCover (p := p) hX hS hLft x
  refine Scheme.fppfTopology.transitive hS₀ R ?_
  intro T f hf
  obtain ⟨c, ⟨φ⟩⟩ := lift f hf
  choose b θ hu hp he hx frame split using regularSpecialization_splitFrame hX hS A P m N dualIso c
  have cov := HodgeAtoms.ofArrows_mem_fppfTopology_of_etale _ he (fun x => ⟨x, hx x⟩)
  refine Scheme.fppfTopology.superset_covering ?_ (Scheme.fppfTopology.pullback_stable φ.base cov)
  intro V g hg
  obtain ⟨y, h, hh⟩ := Sieve.ofArrows.exists hg
  let α := restrictPointMap (restrictPoint x f) g
  obtain ⟨σ, _⟩ := exists_restrictPoint_section (α ≫ restrictPointMap x f)
  obtain ⟨τ, _⟩ := exists_restrictPoint_lift (α ≫ φ) (θ y).base h hh.symm
  obtain ⟨ρ, _⟩ := exists_restrictPoint_section (θ y)
  obtain ⟨n, w, s, hs⟩ := frame y
  exact ⟨b y, n, w, s, ⟨hs, hu y, hp y, split y⟩, ⟨σ ≫ τ ≫ ρ⟩⟩

end HodgeAtoms.Stack
