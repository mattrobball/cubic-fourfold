module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN_projectiveLine

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Polynomial

namespace HodgeAtoms.Stack

/-- An affine coordinate on a projective line component omitting a specified
closed attachment. The chart respects the given structure map. -/
@[blueprint "HodgeAtoms.Stack.existsComponentChartAway"]
theorem existsComponentChartAway {K : Type u} [Field K] [IsAlgClosed K]
    {D X : Scheme.{u}} (i : D ⟶ X) [IsClosedImmersion i]
    (π : X ⟶ Spec (.of K)) [LocallyOfFiniteType π]
    (e : D ≅ projectiveLine K) (he : e.hom ≫ (projectiveLine K ↘ Spec (.of K)) = i ≫ π)
    (q : X) (hq : q ∈ Set.range i) (hc : IsClosed ({q} : Set X)) :
    ∃ j : Spec (.of K[X]) ⟶ D, IsOpenImmersion j ∧
      j ≫ i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K K[X])) ∧
      Set.range (j ≫ i) = Set.range i \ {q} := by
  obtain ⟨f, hf, hfq⟩ := IsLocallyClosed.exists_rationalPoint_mem
    (hc.preimage i.continuous).isLocallyClosed (i ≫ π) hq
  have hf' : (f ≫ e.hom) ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ := by
    rw [Category.assoc, he, hf]
  obtain ⟨a, ha, hat⟩ := HodgeAtoms.exists_automorphism_send_to_infinity K _ hf'
  let b := e ≪≫ a
  let g := projectiveLine.polynomialChartι K 0
  have hb : b.hom ≫ (projectiveLine K ↘ Spec (.of K)) = i ≫ π := by
    change (e.hom ≫ a.hom) ≫ _ = _
    rw [Category.assoc, ha, he]
  have hi : b.hom (f (IsLocalRing.closedPoint K)) = projectiveLine.infinity K := by
    rw [projectiveLine.polynomialPoint_zero] at hat
    change ((f ≫ e.hom) ≫ a.hom) (IsLocalRing.closedPoint K) = _
    rw [hat]
    exact (Set.ext_iff.mp (projectiveLine.compl_range_polynomialChartι K) _).mp
      (projectiveLine.infinitySection_notMem_range_polynomialChartι K (IsLocalRing.closedPoint K))
  change i (f (IsLocalRing.closedPoint K)) = q at hfq
  refine ⟨g ≫ b.inv, inferInstance, ?_, ?_⟩
  · rw [← hb, Category.assoc, Iso.inv_hom_id_assoc]
    exact projectiveLine.polynomialChartι_over K 0
  · have hrg : (Set.range g)ᶜ = {projectiveLine.infinity K} :=
      projectiveLine.compl_range_polynomialChartι K
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨_, rfl⟩, ?_⟩
      intro hy
      have hx := i.injective ((show i (b.inv (g x)) = q from hy).trans hfq.symm)
      have hmem : b.hom (f (IsLocalRing.closedPoint K)) ∈ Set.range g := by
        rw [← hx]
        exact ⟨x, by simp⟩
      rw [hi] at hmem
      exact (show projectiveLine.infinity K ∈ (Set.range g)ᶜ by rw [hrg]; exact rfl) hmem
    · rintro ⟨⟨d, rfl⟩, hn⟩
      have hd : b.hom d ∈ Set.range g := by
        by_contra h
        have eq : b.hom d = projectiveLine.infinity K :=
          show b.hom d ∈ ({projectiveLine.infinity K} : Set (projectiveLine K)) from
            hrg ▸ (show b.hom d ∈ (Set.range g)ᶜ from h)
        exact hn ((congrArg i (b.hom.injective (eq.trans hi.symm))).trans hfq)
      obtain ⟨x, hx⟩ := hd
      exact ⟨x, by simp only [Scheme.Hom.comp_apply, hx]; simp⟩

end HodgeAtoms.Stack
