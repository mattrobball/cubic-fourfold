module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.extend.extension
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.zariski.stable
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.sliceExtension_isPrestack
import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify
import TauCeti.CategoryTheory.Sites.Sieves.Basic
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public section
open CategoryTheory Limits Opposite AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms

/-- A family of relative stable maps on the tests admitting a local
trivialization extends to the whole source with the given restriction. -/
theorem extendRelativeStableFamily
    {B Y : Scheme.{0}} (sY : Y ⟶ B) (n : ℕ)
    {F G : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    [G.IsPrestack Scheme.fppfTopology]
    (φ : F ⟶ G) (hφ : ∀ U : Scheme, (φ.app (.mk (op U))).toFunctor.FullyFaithful)
    [φ.IsLocallyEssSurj Scheme.zariskiTopology]
    (ψ : F ⟶ sliceExtension (stableMapSlicePseudofunctor sY n)) :
    ∃ Ψ : G ⟶ sliceExtension (stableMapSlicePseudofunctor sY n), Nonempty (φ ≫ Ψ ≅ ψ) := by
  have h := stableMapSliceIsStack_zariski sY n
  have : (sliceExtension (stableMapSlicePseudofunctor sY n)).IsStack Scheme.zariskiTopology :=
    { toIsPrestack := sliceExtension_isPrestack _ _ h.toIsPrestack
      essSurj_of_sieve := fun R hR => sliceExtension_effectiveDescent _ _ h R hR }
  have : G.IsPrestack Scheme.zariskiTopology :=
    Pseudofunctor.IsPrestack.of_le Scheme.zariskiTopology_le_fppfTopology
  have : F.IsPrestack Scheme.zariskiTopology :=
    Pseudofunctor.isPrestack_source_of_fullyFaithful φ hφ
  refine extendAlongLocallyFullEmbedding Scheme.zariskiTopology ?_ φ hφ ψ
  intro U R hR
  obtain ⟨ι, X, f, hc⟩ :=
    GrothendieckTopology.HasCofinalSmallCovers.exists_ofArrows_mem.{0}
      (J := Scheme.zariskiTopology) U
  exact ⟨{i // R (f i)}, fun i => X i, fun i => f i, hc R hR,
    Sieve.ofArrows_le_iff.mpr fun i => i.property⟩

end HodgeAtoms
