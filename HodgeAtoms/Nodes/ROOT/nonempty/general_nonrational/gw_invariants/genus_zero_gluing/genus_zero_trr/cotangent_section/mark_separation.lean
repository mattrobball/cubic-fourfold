module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.pole_disjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import TauCeti.Topology.Connected.IrreducibleComponents

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- No preconnected part of the smooth locus contains the first and either of the
next two markings when the normalized pole vanishes at the third. -/
theorem crossVanishing_not_preconnected {K : Type} [Field K] {s : ℕ}
    (P : PointedPrestableFamily (Spec (.of K)) (s + 3)) (hg : Stack.GenusZero P.toBase)
    (hv : crossVanishing P) (t : Spec (.of K)) {E : Set P.total} (hs : E ⊆ P.toBase.smoothLocus)
    (he : _root_.IsPreconnected E) (h0 : P.marking 0 t ∈ E) :
    P.marking 1 t ∉ E ∧ P.marking 2 t ∉ E := by
  have h20 : (2 : Fin (s + 3)) ≠ 0 := by
    intro h
    have hh : 2 % (s + 3) = 0 % (s + 3) := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hh
    contradiction
  have h21 : (2 : Fin (s + 3)) ≠ 1 := by
    intro h
    have hh : 2 % (s + 3) = 1 % (s + 3) := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hh
    contradiction
  have h10 : (1 : Fin (s + 3)) ≠ 0 := one_ne_zero
  have : IsLocallyNoetherian P.total := LocallyOfFiniteType.isLocallyNoetherian P.toBase
  have : CompactSpace P.total := QuasiCompact.compactSpace_of_compactSpace P.toBase
  have : IsNoetherian P.total := ⟨⟩
  let Z := irreducibleComponent (P.marking 0 t)
  have sub : E ⊆ Z := by
    refine he.subset_of_irreducibleComponents (Cl := E) (EE := ∅)
      finite_irreducibleComponents_of_isNoetherian (fun _ _ h => h)
      (by simpa using (subset_closure (s := E))) (fun _ _ h => h) ?_ ?_ ?_
    · intro x hx
      exact ⟨_, irreducibleComponent_mem_irreducibleComponents x, mem_irreducibleComponent,
        x, mem_irreducibleComponent, hx.1⟩
    · intro x hx V hV W hW xv xw _ _ h
      exact (Stack.eq_of_mem_smoothLocus_irreducibleComponents P.toBase (hs hx) hV hW xv xw) ▸ h
    · exact ⟨_, irreducibleComponent_mem_irreducibleComponents _, ⟨_, mem_irreducibleComponent, h0⟩, Set.Subset.rfl⟩
  obtain ⟨B, ht, F, hf⟩ := (crossVanishing_iff P h20).mp hv t
  have hf' : F.at h10 = 0 := (F.at_eq h10).trans (F.value _)
  have key (k r : Fin (s + 3)) (hk : k ≠ 0) (hr : r ≠ 0) (hrk : r ≠ k)
      (hfk : F.at hk = 0) (hfr : F.at hr = 0) : P.marking k t ∉ E := by
    intro ht'
    obtain ⟨D, hd, ⟨G⟩⟩ := exists_normalPole P hg hk.symm t
    obtain ⟨F', _, _, _, f⟩ := F.exists_restrict (B₀ := B ⊓ D) inf_le_left
    obtain ⟨G', _, _, _, _⟩ := G.exists_restrict (B₀ := B ⊓ D) inf_le_right
    have dis := NormalPole.disjoint_near hg F' G' hk.symm
      ((f hk).trans (by rw [hfk, map_zero])) ((G'.at_eq hk.symm).trans (G'.value _)) hr hrk
      ((f hr).trans (by rw [hfr, map_zero]))
    obtain ⟨x, _, hx, hy⟩ := (irreducibleComponent_property (P.marking 0 t)).1
      F'.near G'.near F'.near.isOpen G'.near.isOpen ⟨_, sub h0, F'.mark_mem t ⟨ht, hd⟩⟩
        ⟨_, sub ht', G'.mark_mem t ⟨ht, hd⟩⟩
    exact (disjoint_iff_inf_le.mp dis) (show x ∈ F'.near ⊓ G'.near from ⟨hx, hy⟩)
  exact ⟨key 1 2 h10 h20 h21 hf' hf, key 2 1 h20 h10 h21.symm hf hf'⟩

end HodgeAtoms
