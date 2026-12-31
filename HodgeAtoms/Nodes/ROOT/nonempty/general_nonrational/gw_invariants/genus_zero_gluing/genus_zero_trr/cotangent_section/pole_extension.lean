module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_base_weak_pole
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Scheme.Opens

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
namespace HodgeAtoms
universe u
set_option quotPrecheck false in
/-- The restriction of a function to a smaller open set. -/
local notation "res[" X ", " h "]" => CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))
/-- The pull-back of a function along a map of schemes. -/
local notation "pb[" f ", " V ", " T ", " e "]" => CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

/-- A pole times a function vanishing at its pole extends over a neighborhood of the mark.
The extension works before reduction of the base. -/
theorem NormalPole.mul_extend {S : Scheme.{u}} {n : ℕ} {P : PointedPrestableFamily S n}
    {i j : Fin n} {B : S.Opens} (F : NormalPole P i j B) {D : P.total.Opens} (g : Γ(P.total, D))
    (hm : B ≤ P.marking i ⁻¹ᵁ D) (h0 : pb[P.marking i, D, B, hm] g = 0) {s : S} (hs : s ∈ B) :
    ∃ (U : P.total.Opens) (_ : P.marking i s ∈ U) (_ : U ≤ D) (v : Γ(P.total, U)),
      ∀ {N : P.total.Opens} (h : N ≤ U) (hF : N ≤ P.toBase ⁻¹ᵁ B ⊓ offMark P i) (hg : N ≤ D),
        res[P.total, h] v = res[P.total, hF] F.h * res[P.total, hg] g := by
  obtain ⟨U, hU, hsU, le⟩ := exists_isAffineOpen_mem_and_subset
    (U := F.near ⊓ D) (x := P.marking i s) ⟨F.mark_mem s hs, hm hs⟩
  have h₁ := le.trans inf_le_left
  have h₂ := le.trans inf_le_right
  let a := res[P.total, h₁] F.u
  obtain ⟨T, _, z, hz, test⟩ := exists_zeroScheme hU a
  have hza : pb[z, U, ⊤, hz] a = 0 := (test a).mpr (Ideal.subset_span rfl)
  have hzn : ⊤ ≤ z ⁻¹ᵁ F.near := fun _ ht => h₁ (hz ht)
  have hzB : ⊤ ≤ (z ≫ P.toBase) ⁻¹ᵁ B := fun _ ht => F.near_le (hzn ht)
  have hzz : (z ≫ P.toBase) ≫ P.marking i = z := (Category.assoc _ _ _).trans
    ((F.zero_iff z hzn).mp ((appLE_functionRestrict z hz h₁ F.u).symm.trans hza))
  obtain ⟨v, hv⟩ : ∃ v, v * a = res[P.total, h₂] g := by
    apply Ideal.mem_span_singleton'.mp
    apply (test _).mp
    have hv := congrArg (pb[z ≫ P.toBase, B, ⊤, hzB]) h0
    rw [appLE_appLE_apply, map_zero] at hv
    exact (appLE_functionRestrict z hz h₂ g).trans ((appLE_apply_congr hzz.symm _ _ g).trans hv)
  refine ⟨U, hsU, h₂, v, fun {N} h hF hg => ?_⟩
  have hu := congrArg (res[P.total, h]) hv
  have hm' := congrArg (res[P.total, le_inf (h.trans h₁) (hF.trans inf_le_right)]) F.mul
  dsimp only [a] at hu
  simp only [map_mul, functionRestrict_restrict, map_one] at hu hm'
  rw [← functionRestrict_restrict h h₂ g, ← hu, mul_left_comm, functionRestrict_restrict h h₁ F.u, hm', mul_one]

end HodgeAtoms
