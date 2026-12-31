module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.geometric_complex_triangulation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Triangulated.Functor
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order

universe u

namespace HodgeAtoms

/-- For a smooth, proper, nonempty projective scheme over `ℂ`, the rational singular cohomology
of its analytic complex points vanishes in all sufficiently high degrees. The groups are the
actual objects of `TauCeti.singularCohomologyFunctor`, not caller-supplied vector spaces. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.betti_degree_support"]
theorem smoothProjectiveComplexBettiDegreeSupport
    (X : Over (Spec ↧ℂ))
    [IsProper X.hom] [IsProjective X.hom] [Smooth X.hom]
    (hX : Nonempty X.left) :
    ∃ N : ℕ, ∀ k : ℕ, N < k →
      Subsingleton ((TauCeti.singularCohomologyFunctor
        (ModuleCat.of ℚ (ULift.{u} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{u} ℚ)) k).obj
          (Opposite.op (TopCat.of (ComplexPoint X)))) := by
  classical
  -- Smooth over the reduced base `Spec ℂ` gives a reduced source.
  have : AlgebraicGeometry.IsReduced (Spec ↧ℂ) := inferInstance
  have : AlgebraicGeometry.IsReduced X.left := isReduced_of_smooth X.hom
  -- Projective over a field: finite Krull dimension, and nonempty so the dimension is a natural.
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have hnetop : topologicalKrullDim X.left ≠ ⊤ :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType X.hom
  have hnebot : topologicalKrullDim X.left ≠ ⊥ := by
    rw [topologicalKrullDim, krullDim_ne_bot_iff]
    obtain ⟨x⟩ := hX
    exact ⟨⟨closure ({x} : Set X.left), isIrreducible_singleton.closure, isClosed_closure⟩⟩
  let ninf : ℕ∞ := (topologicalKrullDim X.left).unbot hnebot
  have hninf : ninf ≠ ⊤ := by
    intro htop
    apply hnetop
    rw [← WithBot.coe_unbot (topologicalKrullDim X.left) hnebot]
    have : (topologicalKrullDim X.left).unbot hnebot = ninf := rfl
    rw [this, htop]
    exact WithBot.coe_top
  let d : ℕ := ninf.untop hninf
  have hd : topologicalKrullDim X.left = d := by
    rw [← WithBot.coe_unbot (topologicalKrullDim X.left) hnebot]
    have : (topologicalKrullDim X.left).unbot hnebot = (d : ℕ∞) := by
      rw [show (topologicalKrullDim X.left).unbot hnebot = ninf from rfl]
      exact (WithTop.coe_untop ninf hninf).symm
    rw [this]
    exact WithBot.coe_natCast d
  -- The finite triangulation has no cells past degree `2 * d`, so rational singular homology
  -- with coefficients `ULift.{u} ℚ` vanishes there. This is `projectiveHomologyBound` at universe `u`.
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  have hhom : ∀ n : ℕ, 2 * d < n →
      IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj R).obj
        (TopCat.of (ComplexPoint X))) := by
    intro n hn
    obtain ⟨N, K, hK, hcard, ⟨e⟩⟩ := finiteTriangulation X d hd
    obtain ⟨L, -, hLfin, hLcard, f, -⟩ :=
      exists_realization_homeomorph_geometricSimplicialComplex K hK
    let : LinearOrder ↥K.vertices := linearOrderOfSTO WellOrderingRel
    let := AbstractSimplicialComplex.realizationCWComplex L
    have := AbstractSimplicialComplex.finite_realizationCWComplex L
    have : IsEmpty (Topology.RelCWComplex.cell
        (Set.univ : Set (AbstractSimplicialComplex.Realization L)) n) := ⟨fun c => by
      obtain ⟨s, hs, hsc⟩ := hLcard (AbstractSimplicialComplex.realizationCellEquiv L n c).1
      have h1 := (AbstractSimplicialComplex.realizationCellEquiv L n c).2
      have h2 := hcard s hs
      omega⟩
    have hZ := TauCeti.isZero_singularHomology_of_isEmpty_cell
      (Set.univ : Set (AbstractSimplicialComplex.Realization L)) R n
    let g : ComplexPoint X ≃ₜ (Set.univ : Set (AbstractSimplicialComplex.Realization L)) :=
      e.symm.trans (f.symm.trans (Homeomorph.Set.univ _).symm)
    exact hZ.of_iso
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj R).mapIso
        (TopCat.isoOfHomeo g))
  -- `ULift.{u} ℚ` is an injective `ℚ`-module, so the Kronecker map identifies rational singular
  -- cohomology with homs out of rational singular homology. That hom-space is trivial above `2 d`.
  have : Module.Injective ℚ (ULift.{u} ℚ) := Module.injective_of_isSemisimpleRing ℚ _
  have : CategoryTheory.Injective R :=
    Module.injective_object_of_injective_module ℚ (ULift.{u} ℚ)
  refine ⟨2 * d, fun k hk => ?_⟩
  have hzero : IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℚ) k).obj R).obj
        (TopCat.of (ComplexPoint X))) := hhom k hk
  have : Subsingleton
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℚ) k).obj R).obj
        (TopCat.of (ComplexPoint X)) ⟶ R) := ⟨hzero.eq_of_src⟩
  let e := (TopCat.of (ComplexPoint X)).singularKroneckerEquiv (R := R) (M := R) ℚ k
  simp only [TauCeti.singularCohomologyFunctor_obj]
  exact ⟨fun a b => e.injective (Subsingleton.elim (e a) (e b))⟩

end HodgeAtoms

end
