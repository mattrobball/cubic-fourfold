module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.semistableLocus
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.semistableLocus.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartMap_mul
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped MonObj DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)

namespace HodgeAtoms

/-- A graded subalgebra of the invariant algebra which agrees with it in all large degrees has the
same semistable locus: a power of an invariant section has the same nonvanishing locus and lies in
the subalgebra once its degree is large. -/
theorem iSup_nonvanishingLocus_coordinate_eq_semistableLocus {S X Y : Scheme.{0}}
    {x : X ⟶ S} {y : Y ⟶ S}
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    {p : Over.mk x ⟶ Over.mk y} (chamber : RelativeGitChamber x y p) (r : ℤ)
    (hr : r ∈ chamber.twists) (D : QuasiCoherentGradedAlgebra Y)
    (φ : D.obj ⟶ (chamber.invariantGradedAlgebra r hr).obj)
    (h : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ d : ℕ, n₀ ≤ d → IsIso (φ.hom.hom d)) :
    (⨆ (W : Y.affineOpens) (d : ℕ) (_ : 0 < d) (s : D.obj.gradedSectionsGrading W.1 d),
      (letI := isInvertible_lineBundleTensorPow chamber.lineBundle d
       (TauCeti.tensorPow chamber.lineBundle.obj d).nonvanishingLocus
         (chamber.sectionMap r hr W d
           ⟨CommMon.gradedSectionsGradedHom φ W.1 s.1,
            (CommMon.gradedSectionsGradedHom φ W.1).map_mem s.2⟩))) =
      chamber.semistableLocus r hr := by
  obtain ⟨n₀, hn₀, hiso⟩ := h
  rw [chamber.semistableLocus_eq_iSup r hr]
  apply le_antisymm
  · refine iSup_le fun W => iSup_le fun d => iSup_le fun hd => iSup_le fun s => ?_
    exact le_iSup_of_le W (le_iSup_of_le d (le_iSup_of_le hd (le_iSup_of_le
      ⟨CommMon.gradedSectionsGradedHom φ W.1 s.1,
        (CommMon.gradedSectionsGradedHom φ W.1).map_mem s.2⟩ le_rfl)))
  refine iSup_le fun W => iSup_le fun d => iSup_le fun hd => iSup_le fun t => ?_
  let A := chamber.invariantGradedAlgebra r hr
  let nv (e : ℕ) (u : A.obj.gradedSectionsGrading W.1 e) : X.Opens :=
    letI := isInvertible_lineBundleTensorPow chamber.lineBundle e
    (TauCeti.tensorPow chamber.lineBundle.obj e).nonvanishingLocus (chamber.sectionMap r hr W e u)
  have hpow : ∀ N : ℕ, ∃ u : A.obj.gradedSectionsGrading W.1 ((N + 1) * d),
      nv ((N + 1) * d) u = nv d t := by
    have key : ∀ N : ℕ, ∃ (e : ℕ) (u : A.obj.gradedSectionsGrading W.1 e),
        e = (N + 1) * d ∧ nv e u = nv d t := by
      intro N
      induction N with
      | zero => exact ⟨d, t, by simp, rfl⟩
      | succ N ih =>
        obtain ⟨e, u, he, hu⟩ := ih
        refine ⟨e + d, ⟨u.1 * t.1, SetLike.mul_mem_graded u.2 t.2⟩, by rw [he]; ring, ?_⟩
        refine (nonvanishingLocus_sectionMap_mul x y p chamber.lineBundle A
          (fun W d => chamber.sectionMap r hr W d)
          (fun W m n s t => chamber.sectionMap_mul r hr W m n s t) W e d u t).trans ?_
        change nv e u ⊓ nv d t = nv d t
        rw [hu, inf_idem]
    intro N
    obtain ⟨e, u, rfl, hu⟩ := key N
    exact ⟨u, hu⟩
  obtain ⟨u, hu⟩ := hpow (n₀ - 1)
  have he : n₀ ≤ (n₀ - 1 + 1) * d := by
    rw [Nat.sub_add_cancel hn₀]
    exact Nat.le_mul_of_pos_right _ hd
  have hepos : 0 < (n₀ - 1 + 1) * d := lt_of_lt_of_le hn₀ he
  obtain ⟨u₀, hu₀⟩ := DirectSum.mem_summand.mp u.2
  have := hiso _ he
  let s₀ : Γ(D.obj.X ((n₀ - 1 + 1) * d), W.1) :=
    (inv (φ.hom.hom ((n₀ - 1 + 1) * d))).app W.1 u₀
  have hs₀ : (φ.hom.hom ((n₀ - 1 + 1) * d)).app W.1 s₀ = u₀ :=
    congrArg (fun f => f.app W.1 u₀) (IsIso.inv_hom_id (φ.hom.hom ((n₀ - 1 + 1) * d)))
  have hΦ : CommMon.gradedSectionsGradedHom φ W.1
      (DirectSum.of (fun n => Γ(D.obj.X n, W.1)) ((n₀ - 1 + 1) * d) s₀) = u.1 := by
    rw [CommMon.gradedSectionsGradedHom_apply]
    refine (CommMon.gradedSectionsMap_of φ W.1 _ s₀).trans ?_
    rw [← hu₀]
    exact congrArg _ hs₀
  refine le_iSup_of_le W (le_iSup_of_le _ (le_iSup_of_le hepos (le_iSup_of_le
    ⟨DirectSum.of (fun n => Γ(D.obj.X n, W.1)) ((n₀ - 1 + 1) * d) s₀,
      D.obj.of_mem_gradedSectionsGrading _ s₀⟩ ?_)))
  change nv d t ≤ nv ((n₀ - 1 + 1) * d) ⟨_, _⟩
  rw [← hu]
  exact le_of_eq (congrArg (nv _) (Subtype.ext hΦ.symm))

end HodgeAtoms
