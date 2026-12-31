module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_domain.torsion_free_monoid_algebra_domain.torsion_free_add_comm_group_unique_sums
public import Mathlib.Algebra.MonoidAlgebra.Basic
public section

@[blueprint "ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_domain.torsion_free_monoid_algebra_domain"]
theorem torsionFreeAddMonoidAlgebraIsDomain
    {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (M : AddSubmonoid G) (K : Type*) [Field K] :
    IsDomain (AddMonoidAlgebra K M) := by
  classical
  have hprod (f g : AddMonoidAlgebra K M) (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 := by
    let S : Finset G := f.coeff.support.image (fun x : M => (x : G))
    let T : Finset G := g.coeff.support.image (fun x : M => (x : G))
    have hfc : f.coeff ≠ 0 := by
      intro h
      apply hf
      ext m
      simpa using congrArg (fun q : M →₀ K => q m) h
    have hgc : g.coeff ≠ 0 := by
      intro h
      apply hg
      ext m
      simpa using congrArg (fun q : M →₀ K => q m) h
    have hfs : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hfc
    have hgs : g.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hgc
    have hS : S.Nonempty := hfs.image _
    have hT : T.Nonempty := hgs.image _
    obtain ⟨a, ha, b, hb, hunique⟩ :=
      torsionFreeAddCommGroupUniqueSums hS hT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hcoeff : (f * g).coeff (x + y) = f.coeff x * g.coeff y := by
      rw [AddMonoidAlgebra.coeff_mul]
      simp only [Finsupp.sum]
      rw [← Finset.sum_product']
      calc
        _ = (if x + y = x + y then f.coeff x * g.coeff y else 0) := by
          apply Finset.sum_eq_single (x, y)
          · intro p hp hne
            rcases Finset.mem_product.mp hp with ⟨hpf, hpg⟩
            by_cases hsum : p.1 + p.2 = x + y
            · have hsumG : (p.1 : G) + (p.2 : G) = (x : G) + (y : G) :=
                congrArg (fun z : M => (z : G)) hsum
              have huniq := hunique (p.1 : G)
                (Finset.mem_image.mpr ⟨p.1, hpf, rfl⟩) (p.2 : G)
                (Finset.mem_image.mpr ⟨p.2, hpg, rfl⟩) hsumG
              have hp1 : p.1 = x := Subtype.ext huniq.1
              have hp2 : p.2 = y := Subtype.ext huniq.2
              exact False.elim (hne (Prod.ext hp1 hp2))
            · simp [hsum]
          · intro hnot
            exact False.elim (hnot (Finset.mem_product.mpr ⟨hx, hy⟩))
        _ = f.coeff x * g.coeff y := by simp
    intro hzero
    have hnonzero : f.coeff x * g.coeff y ≠ 0 := mul_ne_zero
      (Finsupp.mem_support_iff.mp hx) (Finsupp.mem_support_iff.mp hy)
    exact hnonzero (hcoeff.symm.trans (congrArg (fun z : AddMonoidAlgebra K M => z.coeff (x + y)) hzero))
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  constructor
  · refine ⟨?_⟩
    intro f g hzero
    by_cases hf : f = 0
    · exact Or.inl hf
    · by_cases hg : g = 0
      · exact Or.inr hg
      · exact False.elim (hprod f g hf hg hzero)
  · infer_instance
