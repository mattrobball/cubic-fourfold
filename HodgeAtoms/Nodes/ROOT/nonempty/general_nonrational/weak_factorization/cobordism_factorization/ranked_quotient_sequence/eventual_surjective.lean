module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.section_homs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.proj_relative_sections_surjective
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProjectiveEquivalenceAuxDegreeBound
import StacksFrontier.AlgebraicGeometry.QuasicoherentBasicOpen.LocalSections

public section

open AlgebraicGeometry CategoryTheory Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- A morphism of quasi-coherent modules which is surjective on the sections over the members of an
affine cover is surjective on the sections over every affine open. -/
theorem surjective_app_of_affine_cover {Y : Scheme.{0}} {M N : Y.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    (h : ∀ y : Y, ∃ U : Y.Opens, IsAffineOpen U ∧ y ∈ U ∧ Function.Surjective (φ.app U))
    (W : Y.affineOpens) : Function.Surjective (φ.app W.1) := by
  have : Epi φ := Stacks.AlgebraicGeometry.epi_of_forall_exists_surjective_app_affineOpen φ h
  exact Stacks.AlgebraicGeometry.surjective_app_of_epi_of_isAffineOpen φ W.2

/-- Over a quasi-compact base covered by affine opens on which the coordinate algebra is generated
in degree one over a Noetherian ring, all sections of large degree on the embedded scheme are
restrictions of homogeneous coordinates, over every affine open at once. -/
theorem exists_forall_affine_surjective_restrictedProjCoordinateSection {X Y : Scheme.{0}}
    [CompactSpace Y] (A : CommMon (GradedObject ℕ Y.Modules)) [∀ d, (A.X d).IsQuasicoherent]
    (i : X ⟶ A.relativeProj) [IsClosedImmersion i] (p : X ⟶ Y) [QuasiCompact p]
    [QuasiSeparated p] (hi : i ≫ A.relativeProjToBase = p)
    (G : ℕ → X.Modules) [∀ n, (G n).IsQuasicoherent]
    (tw : ∀ d : ℕ, (Scheme.Modules.pullback i).obj (A.relativeProjTwistingSheaf (d : ℤ)) ≅ G d)
    (hcover : ∀ y : Y, ∃ U : Y.AffineZariskiSite, y ∈ U.toOpens ∧
      IsNoetherianRing (A.gradedSectionsGrading U.toOpens 0) ∧
      ∃ (k : ℕ) (x : Fin k → DirectSum ℕ fun d => Γ(A.X d, U.toOpens)),
        (∀ j, x j ∈ A.gradedSectionsGrading U.toOpens 1) ∧
        Algebra.adjoin (A.gradedSectionsGrading U.toOpens 0) (Set.range x) = ⊤) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ (W : Y.affineOpens) (s : Γ(G n, p ⁻¹ᵁ W.1)),
      ∃ a : Γ(A.X n, W.1),
        (tw n).hom.app (p ⁻¹ᵁ W.1) (restrictedProjCoordinateSection A i p hi W.1 n a) = s := by
  choose U hyU hN k x hx hgen using hcover
  have hU : ∀ y, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      Function.Surjective (restrictedProjCoordinateSection A i p hi (U y).toOpens n) := by
    intro y
    have := hN y
    exact exists_forall_surjective_restrictedProjCoordinateSection A i p hi (U y) (x y) (hx y)
      (hgen y)
  choose m hm using hU
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => ((U y).toOpens : Set Y))
    (fun y => (U y).toOpens.isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, hyU y⟩)
  refine ⟨max 1 (t.sup m), le_max_left _ _, fun n hn W s => ?_⟩
  obtain ⟨res, hres⟩ := exists_restrictedProjCoordinateSection_hom A i p hi n (G n) (tw n)
  have : ((Scheme.Modules.pushforward p).obj (G n)).IsQuasicoherent := inferInstance
  have hsurj : Function.Surjective (res.app W.1) := by
    refine surjective_app_of_affine_cover res (fun y => ?_) W
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    refine ⟨(U z).toOpens, (U z).2, hyz, fun u => ?_⟩
    have hnz : m z ≤ n := (Finset.le_sup hz).trans ((le_max_right _ _).trans hn)
    obtain ⟨a, ha⟩ := hm z n hnz ((tw n).inv.app (p ⁻¹ᵁ (U z).toOpens) u)
    refine ⟨a, (hres _ a).trans ?_⟩
    rw [ha]
    exact congrArg (fun f => f.app (p ⁻¹ᵁ (U z).toOpens) u) (tw n).inv_hom_id
  obtain ⟨a, ha⟩ := hsurj s
  exact ⟨a, (hres _ a).symm.trans ha⟩

end HodgeAtoms
