module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective_public.relativeProjectiveCarrier
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.pushforwardTwist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.symmetricTwist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.genus_zero_globally_generated_acyclic
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.at_worst_nodal_spec_iff
import StacksFrontier.AlgebraicGeometry.SemistableReduction.NodalBlowupChainSpecialFibre
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (AtWorstNodalOfRelativeDimensionOne)
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.HilbertGraph

universe u

/-- Vanishing of a cohomology group passes along an isomorphism of modules. -/
theorem subsingleton_cohomology_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (i : ℕ)
    (h : Subsingleton (Cohomology N i)) : Subsingleton (Cohomology M i) := by
  have h' : Subsingleton ((cohomologyFunctor X i).obj N) := h
  exact ((cohomologyFunctor X i).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton

/-- If the base has only one point, the inclusion of the fibre is a homeomorphism. -/
theorem isHomeomorph_fiberι_of_subsingleton {Y Z : Scheme.{u}} (q : Y ⟶ Z) [Subsingleton Z]
    (z : Z) : IsHomeomorph (q.fiberι z) := by
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨(q.fiberι z).isEmbedding, fun y => ?_⟩
  have hy : y ∈ Set.range (q.fiberι z) := by
    rw [Scheme.Hom.range_fiberι]
    exact Subsingleton.elim _ _
  exact hy

/-- An at worst nodal scheme of relative dimension one over a field has dimension at most one. -/
theorem topologicalKrullDim_le_one_of_atWorstNodal {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) (h : AtWorstNodalOfRelativeDimensionOne q) :
    topologicalKrullDim Y ≤ 1 := by
  have hsub : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hne : Nonempty (Spec (.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
  obtain ⟨z⟩ := hne
  have h2 := Stacks.SemistableReduction.topologicalKrullDim_fiber_le_one_of_isAtWorstNodal q
    ((Stack.atWorstNodal_spec_iff q).mp h) z
  rw [← (isHomeomorph_fiberι_of_subsingleton q z).topologicalKrullDim_eq]
  exact h2.trans (le_of_eq Nat.cast_one)

/-- The fibres of an at worst nodal morphism of relative dimension one have dimension at most
one. -/
theorem topologicalKrullDim_fiber_le_one {X S : Scheme.{u}} (π : X ⟶ S)
    (h : AtWorstNodalOfRelativeDimensionOne π) (s : S) :
    topologicalKrullDim (π.fiber s) ≤ 1 :=
  topologicalKrullDim_le_one_of_atWorstNodal (k := S.residueField s)
    (π.fiberToSpecResidueField s)
    (MorphismProperty.pullback_snd (P := AtWorstNodalOfRelativeDimensionOne) π
      (S.fromSpecResidueField s) h)

/-- On a proper scheme of dimension at most one over a field with vanishing first cohomology of the
structure sheaf, every pullback of `𝒪(1)` from relative projective space along a morphism lying
over a point of the base has no higher cohomology. -/
theorem subsingleton_cohomology_pullback_relativeProjectiveO1 {k : Type u} [Field k]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) [IsProper c] (hdim : topologicalKrullDim C ≤ 1)
    (hgenus : Subsingleton (Cohomology (X := C) (SheafOfModules.unit C.ringCatSheaf) 1))
    (B : Scheme.{u}) (e : ℕ) (f : C ⟶ (relativeProjectiveE B e).left) (b : Spec (.of k) ⟶ B)
    (hf : f ≫ (relativeProjectiveE B e).hom = c ≫ b) (i : ℕ) (hi : 1 ≤ i) :
    Subsingleton (Cohomology
      ((Scheme.Modules.pullback f).obj (relativeProjectiveO1 B e).obj) i) := by
  have hsub : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨U, hU, hbU, -⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : B.Opens)) (x := b (IsLocalRing.closedPoint k)) trivial
  obtain ⟨j, hj, -, hrange, ⟨τ⟩⟩ := exists_projectiveChart B e ⟨U, hU⟩
  have hfj : Set.range f ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    have hy : (relativeProjectiveE B e).hom (f y) ∈ U := by
      have h1 : (relativeProjectiveE B e).hom (f y) = b (IsLocalRing.closedPoint k) :=
        (Scheme.Hom.comp_apply f _ y).symm.trans
          ((congrArg (fun g : C ⟶ B => g y) hf).trans ((Scheme.Hom.comp_apply c b y).trans
            (congrArg b (Subsingleton.elim _ _))))
      rw [h1]
      exact hbU
    have hy' : f y ∈ (relativeProjectiveE B e).hom ⁻¹ᵁ U := hy
    rw [hrange] at hy'
    exact hy'
  let g := IsOpenImmersion.lift j f hfj
  have hg : g ≫ j = f := IsOpenImmersion.lift_fac j f hfj
  let bas : Module.Basis (ULift.{u} (Fin (e + 1))) Γ(B, U) Γ(relativeProjectiveCarrier B e, U) :=
    TauCeti.SheafOfModules.freeBasis (R := B.sheaf) (ULift.{u} (Fin (e + 1))) (Opposite.op U)
  have hgen := exists_generatingSections_twistingSheaf Γ(B, U)
    Γ(relativeProjectiveCarrier B e, U) bas
  have hvan := (genus_zero_globally_generated_acyclic c hdim hgenus).2 g _ inferInstance hgen i hi
  exact subsingleton_cohomology_of_iso
    ((Scheme.Modules.pullbackCongr hg.symm).app _ ≪≫
      ((Scheme.Modules.pullbackComp g j).app _).symm ≪≫
      (Scheme.Modules.pullback g).mapIso
        (((Scheme.Modules.restrictFunctorIsoPullback j).app _).symm ≪≫ τ)) i hvan

/-- In a proper family with at worst nodal fibres and vanishing first cohomology of the structure
sheaf of each fibre, a pullback of `𝒪(1)` from relative projective space has no higher cohomology on
the fibres. -/
theorem subsingleton_cohomology_fiber_pullback_relativeProjectiveO1 {B X S : Scheme.{u}} (e : ℕ)
    (π : X ⟶ S) [IsProper π] (hnod : AtWorstNodalOfRelativeDimensionOne π) (x : S)
    (hgenus : Subsingleton (Cohomology (SheafOfModules.unit (π.fiber x).ringCatSheaf) 1))
    (p : X ⟶ (relativeProjectiveE B e).left) (s : S ⟶ B)
    (hp : p ≫ (relativeProjectiveE B e).hom = π ≫ s) (i : ℕ) (hi : 1 ≤ i) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (π.fiberι x)).obj
      ((Scheme.Modules.pullback p).obj (relativeProjectiveO1 B e).obj)) i) := by
  let c : π.fiber x ⟶ Spec (.of (S.residueField x)) := π.fiberToSpecResidueField x
  let b : Spec (.of (S.residueField x)) ⟶ S := S.fromSpecResidueField x
  have hc : IsProper c :=
    (inferInstance : IsProper (pullback.snd π (S.fromSpecResidueField x)))
  have h0 : π.fiberι x ≫ π = c ≫ b := π.fiber_fac x
  have hcomp : (π.fiberι x ≫ p) ≫ (relativeProjectiveE B e).hom = c ≫ b ≫ s := by
    rw [Category.assoc, hp, ← Category.assoc, h0, Category.assoc]
  have h := subsingleton_cohomology_pullback_relativeProjectiveO1 c
    (topologicalKrullDim_fiber_le_one π hnod x) hgenus B e (π.fiberι x ≫ p) (b ≫ s) hcomp i hi
  exact subsingleton_cohomology_of_iso
    ((Scheme.Modules.pullbackComp (π.fiberι x) p).app (relativeProjectiveO1 B e).obj) i h

end HodgeAtoms.HilbertGraph
