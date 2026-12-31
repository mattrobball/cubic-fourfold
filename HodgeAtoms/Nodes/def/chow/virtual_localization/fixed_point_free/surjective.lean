module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.dominant_group_scheme_hom_surjective
import StacksFrontier.Topology.Dimension.DimensionLEOne
import StacksFrontier.AlgebraicGeometry.Modules.FreeSectionsBaseChange

public section

open CategoryTheory Limits AlgebraicGeometry MonObj MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- A homomorphism of group schemes over a field that is locally of finite type with compact
underlying spaces, with infinite irreducible source, finite kernel, and target of topological
Krull dimension at most one, is surjective on underlying schemes. -/
theorem surjective_of_infinite_of_finite_kernel {k : Type u} [Field k]
    {G H : Grp (Over (Spec (.of k)))}
    [LocallyOfFiniteType G.X.hom] [CompactSpace G.X.left]
    [LocallyOfFiniteType H.X.hom] [CompactSpace H.X.left]
    [IrreducibleSpace G.X.left] [IrreducibleSpace H.X.left]
    [Infinite G.X.left] (f : G ⟶ H) [Finite (kernel f).X.left]
    (hdim : topologicalKrullDim H.X.left ≤ 1) : Surjective f.hom.hom.left := by
  apply HodgeAtoms.groupSchemeHom_surjective_of_isDominant
  let p : G.X.left ⟶ H.X.left := f.hom.hom.left
  change IsDominant p
  rw [AlgebraicGeometry.isDominant_iff, denseRange_iff_closure_range]
  by_contra h
  have hr : IsIrreducible (Set.range p) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ G.X.left).image p p.continuous.continuousOn
  have hs := Stacks.Topology.Dimension.subsingleton_of_isIrreducible_of_ne_univ
    hdim isClosed_closure hr.closure h
  have hp := TauCeti.GroupScheme.isPullback_kernel_left f
  have surj : Function.Surjective (kernel.ι f).hom.hom.left := by
    intro x
    obtain ⟨w⟩ := (IrreducibleSpace.toNonempty (X := G.X.left))
    let s : Spec (.of k) := G.X.hom w
    let z : (kernel f).X.left := η[(kernel f).X].left s
    have hz : p ((kernel.ι f).hom.hom.left z) =
        η[H.X].left ((kernel f).X.hom z) := by
      simpa only [Scheme.Hom.comp_apply] using
        congrArg (fun a : (kernel f).X.left ⟶ H.X.left => a z) hp.w
    have hmem1 : p x ∈ closure (Set.range p) := subset_closure (Set.mem_range_self x)
    have hmem2 : p ((kernel.ι f).hom.hom.left z) ∈ closure (Set.range p) :=
      subset_closure (Set.mem_range_self ((kernel.ι f).hom.hom.left z))
    have hfx : p x = η[H.X].left ((kernel f).X.hom z) := (hs hmem1 hmem2).trans hz
    obtain ⟨a, ha, _⟩ :=
      Stacks.AlgebraicGeometry.IsPullback.exists_preimage hp x ((kernel f).X.hom z) hfx
    exact ⟨a, ha⟩
  have hfin : Finite G.X.left :=
    Finite.of_surjective (kernel.ι f).hom.hom.left surj
  exact Infinite.not_finite hfin

end HodgeAtoms.Stack
