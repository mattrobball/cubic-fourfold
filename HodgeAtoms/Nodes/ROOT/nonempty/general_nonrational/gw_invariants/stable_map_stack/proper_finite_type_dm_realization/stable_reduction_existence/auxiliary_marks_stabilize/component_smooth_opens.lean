module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import StacksFrontier.AlgebraicGeometry.Curves.NodeStalkCharacterization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.blowup_dimensions

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A nonempty smooth curve over a field has infinitely many points. -/
theorem infinite_of_smoothOfRelativeDimension_one {k : Type u} [Field k] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 g] [Nonempty Y] : Infinite Y := by
  by_contra h
  have hfin : Finite Y := not_infinite_iff_finite.mp h
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace g
  have : DiscreteTopology Y := inferInstance
  obtain ⟨y, -, hy⟩ := nonempty_open_stalk_dimension_attained g 1 ⊤
    ⟨⟨Classical.arbitrary Y, trivial⟩⟩
  have h1 := (Stacks.AlgebraicGeometry.ringKrullDim_stalk_le_topologicalKrullDim y).trans
    (topologicalKrullDim_zero_of_discreteTopology Y)
  rw [hy] at h1
  exact absurd h1 (by norm_num)

/-- **Room for auxiliary markings on a component.** Let `X` be a prestable curve over a field, `E`
an irreducible component and `T` a finite closed set of points. There is an infinite open subset
of `X` contained in `E` and in the smooth locus and disjoint from `T`. -/
theorem exists_infinite_open_subset_irreducibleComponent {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [PrestableFamily f] {E T : Set X} (hE : E ∈ irreducibleComponents X)
    (hT : IsClosed T) (hTf : T.Finite) :
    ∃ U : Set X, IsOpen U ∧ U.Infinite ∧ U ⊆ f.smoothLocus ∧ U ⊆ E ∧ Disjoint U T := by
  have hnod := PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := f)
  have : GeometricallyReduced f := hnod.geometricallyReduced
  have hd : Dense (f.smoothLocus : Set X) := f.dense_smoothLocus_of_geometricallyReduced
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have hfin : (irreducibleComponents X).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let G : Set X := (⋃₀ (irreducibleComponents X \ {E}))ᶜ
  have hG : IsOpen G := by
    refine IsClosed.isOpen_compl (self := ?_)
    exact (hfin.subset Set.sdiff_subset).isClosed_sUnion
      fun C hC => isClosed_of_mem_irreducibleComponents C hC.1
  have hGE : G ⊆ E := by
    rw [← closure_sUnion_irreducibleComponents_sdiff_singleton hfin E hE]
    exact subset_closure
  have hGne : G.Nonempty := by
    rw [← closure_nonempty_iff]
    exact (closure_sUnion_irreducibleComponents_sdiff_singleton hfin E hE).symm ▸ hE.1.nonempty
  let V : X.Opens := f.smoothLocus ⊓ ⟨G, hG⟩
  obtain ⟨x, hxG, hxs⟩ := hd.inter_open_nonempty G hG hGne
  have : Nonempty V.toScheme := ⟨⟨x, hxs, hxG⟩⟩
  have hsm : SmoothOfRelativeDimension 1 (V.ι ≫ f) := by
    have h1 : SmoothOfRelativeDimension 1 (f.smoothLocus.ι ≫ f) := inferInstance
    have h0 : SmoothOfRelativeDimension 0
        (X.homOfLE (inf_le_left : V ≤ f.smoothLocus)) := inferInstance
    have h2 : SmoothOfRelativeDimension (0 + 1)
        (X.homOfLE (inf_le_left : V ≤ f.smoothLocus) ≫ f.smoothLocus.ι ≫ f) := inferInstance
    rwa [Scheme.homOfLE_ι_assoc, zero_add] at h2
  have hinf : Infinite V.toScheme := infinite_of_smoothOfRelativeDimension_one (V.ι ≫ f)
  have hinf' : (V : Set X).Infinite := Set.infinite_coe_iff.1 hinf
  exact ⟨(V : Set X) \ T, V.isOpen.sdiff hT, hinf'.sdiff hTf, fun x hx => hx.1.1,
    fun x hx => hGE hx.1.2, Set.disjoint_sdiff_left⟩

end HodgeAtoms.Stack
