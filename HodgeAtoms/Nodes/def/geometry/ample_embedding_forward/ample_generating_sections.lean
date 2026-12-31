module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_dominates_degree.uniform_affine_cover
import HodgeAtoms.Nodes.«def».geometry.ample_embedding_forward.ample_generating_sections_from_affine_cover

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Ample sheaves have a power with good sections (Hartshorne II.7.6, first half): if `L` is
ample on a scheme `X` locally of finite type over a field `K`, then some positive tensor power
`M` of `L` has finitely many global sections `t 0, ..., t n` such that every point lies in an
affine nonvanishing locus `X_{t i}` whose ring of functions is generated, over the image of `K`,
by the ratios `t j / t i`. -/
@[blueprint "ample_generating_sections"]
theorem ampleGeneratingSections (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (h : IsAmple X L) :
    ∃ (m n : ℕ) (_hm : 0 < m) (M : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
      (_hM : TauCeti.AlgebraicGeometry.LineBundleClass.mk M =
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ m)
      (t : Fin (n + 1) → Γ(M.obj, ⊤)),
      ∀ x : X, ∃ i : Fin (n + 1), x ∈ M.obj.nonvanishingLocus (t i) ∧
        IsAffineOpen (M.obj.nonvanishingLocus (t i)) ∧
        Subring.closure
          (Set.range ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
              X.presheaf.map (M.obj.nonvanishingLocus (t i)).leTop.op).hom ∪
            {f : Γ(X, M.obj.nonvanishingLocus (t i)) | ∃ a : Fin (n + 1),
              f • M.obj.presheaf.map (M.obj.nonvanishingLocus (t i)).leTop.op (t i) =
                M.obj.presheaf.map (M.obj.nonvanishingLocus (t i)).leTop.op (t a)}) = ⊤ := by
  have hAmple : (TauCeti.AlgebraicGeometry.LineBundleClass.mk L).IsAmple := h
  let : CompactSpace X := hAmple.compactSpace
  obtain ⟨N, hN, hcover⟩ := ample_dominates_degree_uniform_affine_cover L h
  choose s hmem haff using hcover
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ ((TauCeti.tensorPow L N).obj.nonvanishingLocus (s x) : Set X))
    (fun x => ((TauCeti.tensorPow L N).obj.nonvanishingLocus (s x)).is_open')
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hmem x⟩)
  by_cases hTne : T.Nonempty
  · obtain ⟨d, _hd⟩ := hTne
    obtain ⟨m, n, hm, M, hM, t, ht⟩ :=
      ampleGeneratingSections_fromAffineCover K X L N hN (TauCeti.tensorPow L N)
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow L N)
        ((Fin.cons (s d) (fun j ↦ s ((T.equivFin.symm j : ↥T) : X)) :
          Fin (T.card + 1) → Γ((TauCeti.tensorPow L N).obj, ⊤)))
        (by
          intro i
          induction i using Fin.induction with
          | zero => rw [Fin.cons_zero]; exact haff d
          | succ j _ => rw [Fin.cons_succ]; exact haff _)
        (by
          intro x
          obtain ⟨i, hiT, hxi⟩ : ∃ i, i ∈ T ∧
              x ∈ ((TauCeti.tensorPow L N).obj.nonvanishingLocus (s i) : Set X) := by
            obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ x))
            obtain ⟨hiT, hxi⟩ := Set.mem_iUnion.mp hi
            exact ⟨i, hiT, hxi⟩
          refine ⟨Fin.succ (T.equivFin ⟨i, hiT⟩), ?_⟩
          simp only [Fin.cons_succ, Equiv.symm_apply_apply]
          exact hxi)
    exact ⟨m, n, hm, M, hM, t, ht⟩
  · have hnot : ∀ a : X, a ∉ T := fun a h => hTne ⟨a, h⟩
    have hEmpty : ∀ x : X, False := fun x => by
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ x))
      obtain ⟨hyT, _hxy⟩ := Set.mem_iUnion.mp hy
      exact hnot y hyT
    refine ⟨N, 0, hN, TauCeti.tensorPow L N,
      TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow L N,
      fun _ => 0, fun x => (hEmpty x).elim⟩

end HodgeAtoms
