module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fibre_rigidity
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms

/-- In a proper open family with reduced fibres over a connected base,
a tame periodic symmetry acting trivially on one fibre is the identity.
The base and total space may have nilpotents. -/
theorem bigJFixed_family_rigidity {X S : Scheme.{0}} (p : X ⟶ S) [IsLocallyNoetherian X]
    [IsProper p] [UniversallyOpen p] [PreconnectedSpace S] [∀ t, IsReduced (p.fiber t)]
    (e : X ⟶ X) (he : e ≫ p = p) (s : S) (h : p.fiberι s ≫ e = p.fiberι s)
    (N : ℕ) (period : End.of e ^ N = 1)
    (unit : ∀ x : X, IsUnit (N : X.presheaf.stalk x)) : e = 𝟙 X := by
  let j := equalizer.ι e (𝟙 X)
  have : IsClosedImmersion j := isClosedImmersion_equalizer_ι p (he.trans (Category.id_comp p).symm)
  let W := {x : X | ∃ U : X.Opens, x ∈ U ∧ U.ι ≫ e = U.ι}
  have ho : IsOpen W := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro x ⟨U,hx,hu⟩
    exact ⟨U,fun _ hz => ⟨U,hz,hu⟩,U.isOpen,hx⟩
  have hj : W ⊆ Set.range j := by
    rintro x ⟨U,hx,hu⟩
    let a := equalizer.lift U.ι (hu.trans (Category.comp_id U.ι).symm)
    have ha : a ≫ j = U.ι := equalizer.lift_ι _ _
    exact ⟨a ⟨x,hx⟩,congrArg (fun b : U.toScheme ⟶ X => b ⟨x,hx⟩) ha⟩
  let V := (p '' Wᶜ)ᶜ
  have lift (t : S) (ht : p.fiberι t ≫ e = p.fiberι t) : t ∈ V := by
    rintro ⟨x,hx,rfl⟩
    have hh : x ∈ Set.range (p.fiberι (p x)) := by rw [Scheme.Hom.range_fiberι]; exact rfl
    obtain ⟨y,hy⟩ := hh
    apply hx
    exact hy ▸ (show p.fiberι (p x) y ∈ W from
      bigJFixed_fibre_rigidity p e he (p x) ht N period y (unit _))
  have hv : IsClopen V := by
    refine ⟨?_,(p.isClosedMap _ ho.isClosed_compl).isOpen_compl⟩
    have eq : V = (p '' (Set.range j)ᶜ)ᶜ := by
      refine Set.Subset.antisymm (Set.compl_subset_compl.mpr (Set.image_mono
        (Set.compl_subset_compl.mpr hj))) ?_
      intro t ht
      apply lift
      have hr : Set.range (p.fiberι t) ⊆ Set.range j := by
        rw [Scheme.Hom.range_fiberι]
        intro x hx
        exact Classical.byContradiction fun hn => ht ⟨x,hn,hx⟩
      have hk := Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset j
        (p.fiberι t) hr
      have hj' : j ≫ e = j := (equalizer.condition e (𝟙 X)).trans (Category.comp_id _)
      rw [← IsClosedImmersion.lift_fac j (p.fiberι t) hk,Category.assoc,hj']
    rw [eq]
    exact (p.isOpenMap _ j.isClosedEmbedding.isClosed_range.isOpen_compl).isClosed_compl
  have all := hv.eq_univ ⟨s,lift s h⟩
  apply Scheme.hom_ext_of_forall
  intro x
  have hx : x ∈ W := by
    by_contra hn
    exact (show p x ∈ V from all.symm ▸ Set.mem_univ _) ⟨x,hn,rfl⟩
  obtain ⟨U,hU,heU⟩ := hx
  exact ⟨U,hU,heU.trans (Category.comp_id _).symm⟩

end HodgeAtoms
