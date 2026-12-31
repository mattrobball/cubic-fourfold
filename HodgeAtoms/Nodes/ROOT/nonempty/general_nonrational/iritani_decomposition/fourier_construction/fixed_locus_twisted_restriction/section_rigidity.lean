module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_specialization
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.InvariantOpenBetween
public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

/-- A tame periodic symmetry fixing a connected Cartier divisor and
trivial near one of its points is trivial near every point of it. -/
theorem bigJFixed_section_rigidity {X S : Scheme.{0}} (p : X ⟶ S) [IsLocallyNoetherian X]
    (e : X ⟶ X) (he : e ≫ p = p) {D : Scheme.{0}} [PreconnectedSpace D]
    (j : D ⟶ X) [IsClosedImmersion j]
    (hj : Stacks.Divisors.IsEffectiveCartierDivisor j.ker) (h : j ≫ e = j)
    (N : ℕ) (period : End.of e ^ N = 1) (unit : ∀ y, IsUnit (N : X.presheaf.stalk (j y)))
    (z : D) (near : ∃ U : X.Opens, j z ∈ U ∧ U.ι ≫ e = U.ι) :
    ∀ y : D, ∃ U : X.Opens, j y ∈ U ∧ U.ι ≫ e = U.ι := by
  let W := {x : X | ∃ U : X.Opens, x ∈ U ∧ U.ι ≫ e = U.ι}
  have ho : IsOpen W := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro x ⟨U,hx,hu⟩
    exact ⟨U,fun _ hz => ⟨U,hz,hu⟩,U.isOpen,hx⟩
  let V : X.Opens := ⟨W,ho⟩
  have eq : j ⁻¹' W = j ⁻¹' closure W := by
    refine Set.Subset.antisymm (Set.preimage_mono subset_closure) ?_
    intro y hy
    have mem : j y ∈ closure (Set.range (fun x => V.ι.base x)) := by
      change j y ∈ closure (Set.range V.ι)
      rw [V.range_ι]
      exact hy
    obtain ⟨w,hw⟩ := Stacks.AlgebraicGeometry.exists_specializes_of_mem_closure_range V.ι mem
    obtain ⟨U,hu,fix⟩ := (show V.ι w ∈ W from w.property)
    apply bigJFixed_section_specialization p e he j hj h y N period (unit y) (V.ι w) hw
    rw [← U.fromSpecStalkOfMem_ι (V.ι w) hu,Category.assoc,fix]
  have hc : IsClopen (j ⁻¹' W) :=
    ⟨by rw [eq]; exact isClosed_closure.preimage j.continuous,ho.preimage j.continuous⟩
  intro y
  exact (show y ∈ j ⁻¹' W from (hc.eq_univ ⟨z,near⟩).symm ▸ Set.mem_univ y)
end HodgeAtoms
