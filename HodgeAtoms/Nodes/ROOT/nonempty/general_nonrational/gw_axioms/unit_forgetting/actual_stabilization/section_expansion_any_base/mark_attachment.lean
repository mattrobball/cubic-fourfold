module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.Data.Set.Card
import Mathlib.Topology.NoetherianSpace
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_branch
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.prestable_pure_dimensional_one
import TauCeti.AlgebraicGeometry.Scheme.PureDimensional
import TauCeti.RingTheory.RegularLocalRing.Basic
import Hironaka.Algebra.RegularSmooth.SchemeForms

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- An exceptional component over a smooth point meets the remaining components
at one point. Connectedness gives existence and the discrete valuation gives uniqueness. -/
theorem attachment_ncard_one_of_smooth {K : Type u} [Field K] {X Y : Scheme.{u}}
    [ConnectedSpace X] [IsNoetherian X] [Nontrivial Y]
    (r : X ⟶ Y) [IsSeparated r] (g : Y ⟶ Spec (.of K)) [PrestableFamily g]
    (p : Y) (hp : IsClosed ({p} : Set Y)) (hs : p ∈ g.smoothLocus)
    (hi : IsIso (pullback.snd r (Scheme.Opens.ι (⟨{p}ᶜ, hp.isOpen_compl⟩ : Y.Opens))))
    {E : Set X} (hE : E ∈ irreducibleComponents X) (hf : r ⁻¹' {p} = E) :
    (E ∩ ⋃ Z : {Z : Set X // Z ∈ irreducibleComponents X ∧ Z ≠ E}, Z.1).ncard = 1 := by
  let U : Y.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
  have : IsIso (pullback.snd r U.ι) := hi
  have : IsIso (r ∣_ U) := by
    rw [← (isPullback_morphismRestrict r U).flip.isoPullback_hom_snd]
    infer_instance
  have hproper : E ≠ Set.univ := by
    obtain ⟨y, hy⟩ := exists_ne p
    obtain ⟨x, hx⟩ := (pullback.snd r U.ι).surjective ⟨y, hy⟩
    intro he
    have hx' : pullback.fst r U.ι x ∈ E := he.symm ▸ Set.mem_univ _
    rw [← hf] at hx'
    apply hy
    change r (pullback.fst r U.ι x) = p at hx'
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hx] at hx'
    exact hx'
  let B := ⋃ Z : {Z : Set X // Z ∈ irreducibleComponents X ∧ Z ≠ E}, Z.1
  have hc := isClosed_of_mem_irreducibleComponents E hE
  have hne : (E ∩ B).Nonempty := by
    by_contra h
    have he : Eᶜ = ⋃ Z ∈ irreducibleComponents X \ {E}, Z := by
      ext x
      constructor
      · intro hx
        refine Set.mem_biUnion (x := irreducibleComponent x)
          ⟨irreducibleComponent_mem_irreducibleComponents x, ?_⟩ mem_irreducibleComponent
        intro hz
        exact hx ((Set.mem_singleton_iff.mp hz) ▸ mem_irreducibleComponent)
      · intro hx hxE
        obtain ⟨Z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx
        exact h ⟨x, hxE, Set.mem_iUnion.mpr ⟨⟨Z, hz.1, hz.2⟩, hxz⟩⟩
    have ho : IsOpen E := by
      rw [← isClosed_compl_iff, he]
      exact ((TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := X)).subset
        Set.sdiff_subset).isClosed_biUnion fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1
    exact hproper (IsClopen.eq_univ ⟨hc, ho⟩ hE.1.1)
  have gen : ∀ x ∈ B, ∃ z : X, z ⤳ x ∧ r z ≠ p := by
    intro x hx
    obtain ⟨⟨Z, hz, hne'⟩, hxz⟩ := Set.mem_iUnion.mp hx
    have hg := hz.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hz)
    refine ⟨_, hg.specializes hxz, ?_⟩
    intro he
    have hmem : hz.1.genericPoint ∈ E := by rw [← hf]; exact he
    have hsub : Z ⊆ E := by
      rw [← hg.def]
      exact hc.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hmem)
    exact hne' (Set.Subset.antisymm hsub (hz.2 hE.1 hsub))
  let : Y.Over (Spec (.of K)) := ⟨g⟩
  have : LocallyOfFiniteType (Y ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType g)
  have : IsRegularLocalRing (Y.presheaf.stalk p) := Scheme.isRegularAt_of_mem_smoothLocus g hs
  have : IsDiscreteValuationRing (Y.presheaf.stalk p) := by
    apply TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr
    simpa using ringKrullDim_stalk_eq_of_isPureDimensional_of_isClosed K
      (prestableFamily_isPureDimensional_one g) hp
  obtain ⟨a, ha, haB⟩ := hne
  obtain ⟨a', haa, ha'⟩ := gen a haB
  rw [← hf] at ha
  apply Set.ncard_eq_one.mpr
  refine ⟨a, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨by rw [← hf]; exact ha, haB⟩)⟩
  rintro b ⟨hb, hbB⟩
  obtain ⟨b', hbb, hb'⟩ := gen b hbB
  rw [← hf] at hb
  exact eq_of_specializes_of_isIso_morphismRestrict_compl r p U rfl hb ha hbb haa hb' ha'

end HodgeAtoms.Stack
