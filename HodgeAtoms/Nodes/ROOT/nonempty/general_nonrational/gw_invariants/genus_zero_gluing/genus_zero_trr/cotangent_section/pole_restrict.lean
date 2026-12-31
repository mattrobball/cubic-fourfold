module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_compare
import TauCeti.AlgebraicGeometry.Scheme.Opens

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "pb[" f ", " V ", " T ", " e "]" => CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

/-- Restrict a pole along a closed immersion carrying the pole section, using any
section on which the restricted function vanishes as the new normalizing mark. -/
theorem NormalPole.restrict_component {S : Scheme.{0}} {n m : ℕ}
    {P : PointedPrestableFamily S n} {Q : PointedPrestableFamily S m}
    {i j : Fin n} (F : NormalPole P i j ⊤) (a b : Fin m)
    (φ : Q.total ⟶ P.total) [IsClosedImmersion φ] (hb : φ ≫ P.toBase = Q.toBase)
    (hm : Q.marking a ≫ φ = P.marking i)
    (e : ⊤ ≤ (Q.marking b ≫ φ) ⁻¹ᵁ (P.toBase ⁻¹ᵁ ⊤ ⊓ offMark P i))
    (hz : pb[Q.marking b ≫ φ, _, ⊤, e] F.h = 0) :
    ∃ (G : NormalPole Q a b ⊤) (le : Q.toBase ⁻¹ᵁ ⊤ ⊓ offMark Q a ≤ φ ⁻¹ᵁ (P.toBase ⁻¹ᵁ ⊤ ⊓ offMark P i)),
      G.h = pb[φ, _, _, le] F.h := by
  have off (x : Q.total) : x ∈ offMark Q a ↔ φ x ∈ offMark P i := by
    rw [mem_offMark, mem_offMark, ← hm]
    exact not_congr ⟨fun ⟨t,ht⟩ => ⟨t,congrArg φ.base ht⟩,
      fun ⟨t,ht⟩ => ⟨t,φ.isClosedEmbedding.injective ht⟩⟩
  have le : Q.toBase ⁻¹ᵁ ⊤ ⊓ offMark Q a ≤ φ ⁻¹ᵁ (P.toBase ⁻¹ᵁ ⊤ ⊓ offMark P i) :=
    fun x hx => ⟨trivial,(off x).mp hx.2⟩
  let N := φ ⁻¹ᵁ F.near
  refine ⟨⟨N,fun _ _ => trivial,pb[φ,_,N,le_rfl] F.u,pb[φ,_,_,le] F.h,
    ?_,?_,?_,?_,?_⟩,le,rfl⟩
  · intro t _
    change (Q.marking a ≫ φ) t ∈ F.near
    rw [hm]
    exact F.mark_mem t trivial
  · rw [Scheme.basicOpen_appLE, ← F.near_off]
    ext x
    exact ⟨fun h => ⟨⟨trivial,h.2⟩,h.1,(off x).mp h.2⟩,fun h => ⟨h.2.1,h.1.2⟩⟩
  · have h := congrArg (pb[φ, F.near ⊓ offMark P i, N ⊓ offMark Q a, fun x hx => ⟨hx.1,(off x).mp hx.2⟩]) F.mul
    rw [map_mul, map_one] at h
    refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) h
    · exact (functionRestrict_appLE φ _ _ F.h).trans (appLE_functionRestrict φ _ _ F.h).symm
    · exact (functionRestrict_appLE φ _ _ F.u).trans (appLE_functionRestrict φ _ _ F.u).symm
  · intro w
    rw [appLE_appLE_apply]
    exact hz
  · intro T z h
    rw [appLE_appLE_apply, F.zero_iff, ← cancel_mono φ]
    simp only [← hb, Category.assoc, hm]
end HodgeAtoms
