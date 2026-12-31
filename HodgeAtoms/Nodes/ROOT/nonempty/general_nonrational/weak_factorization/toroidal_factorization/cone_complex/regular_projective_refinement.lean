module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.regular_projective_refinement.trivial_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.regular_projective_refinement.cutting_forms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.regular_projective_refinement.sign_refinement

/-!
# Regular projective refinement of a subdivision (combinatorial resolution and Chow lemma)

Every subdivision `Δ` of a regular cone complex is refined by a regular projective subdivision
(KKMS, Ch. I, §2, Theorem 11 and the toric Chow lemma; De Concini–Procesi). Start from the
orthants with their faces and star subdivide along two-dimensional cones until each of the finitely
many linear forms cutting out `Δ` has constant sign on every cone.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

/-- Every subdivision of a regular cone complex has a regular projective refinement. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.regular_projective_refinement"]
theorem ConeComplex.regular_projective_refinement {K : ConeComplex.{u}}
    (Δ : K.Subdivision) :
    ∃ Δ' : K.Subdivision, (∀ c, (Δ'.fan c).IsRegular) ∧ Δ'.IsProjective ∧
      ∀ c, (Δ'.fan c).IsSubdivision (Δ.fan c) := by
  obtain ⟨S, hS, hL, hcut⟩ := Δ.exists_cutting_forms
  have key : ∃ Δ' : K.Subdivision, (∀ c, (Δ'.fan c).IsRegular) ∧ Δ'.IsProjective ∧
      ∀ L ∈ S, ∀ c, ∀ C ∈ (Δ'.fan c).cones,
        (∀ v ∈ C, 0 ≤ (Δ.fan c).lattice.realCharacter (L c) v) ∨
          ∀ v ∈ C, (Δ.fan c).lattice.realCharacter (L c) v ≤ 0 := by
    clear hcut
    induction S, hS using Set.Finite.induction_on with
    | empty =>
      obtain ⟨Δ₀, h1, h2⟩ := Δ.exists_trivial
      exact ⟨Δ₀, h1, h2, fun L hL => absurd hL (Set.notMem_empty L)⟩
    | insert _ _ ih =>
      obtain ⟨Δ₁, h1, h2, h3⟩ := ih fun L hLS => hL L (Set.mem_insert_of_mem _ hLS)
      obtain ⟨Δ₂, h4, h5, h6, h7⟩ := ConeComplex.Subdivision.exists_refinement_constant_sign
        (hL _ (Set.mem_insert _ _)) h1 h2
      refine ⟨Δ₂, h4, h5, fun L hLS c C hC => ?_⟩
      rcases hLS with rfl | hLS
      · exact h7 c C hC
      · obtain ⟨D, hD, hCD⟩ := (h6 c).exists_cone_le hC
        exact (h3 L hLS c D hD).imp (fun h v hv => h v (hCD hv)) fun h v hv => h v (hCD hv)
  obtain ⟨Δ', h1, h2, h3⟩ := key
  refine ⟨Δ', h1, h2, fun c => ⟨fun C hC => ?_, (Δ'.support_eq c).trans (Δ.support_eq c).symm⟩⟩
  refine hcut c C ((Δ'.fan c).isToricCone hC).fg (fun v hv => ?_) fun L hLS => h3 L hLS c C hC
  have h4 := (Δ'.fan c).subset_support hC hv
  rw [Δ'.support_eq c] at h4
  exact h4

end HodgeAtoms
