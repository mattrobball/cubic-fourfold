module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.pole_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_base_iso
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

/-- Two normalized poles, each vanishing at the pole of the other, multiply to a
function from the base. The other normalizing marks need not be the poles. -/
theorem NormalPole.product_constant {S : Scheme.{u}} {n : ℕ} {P : PointedPrestableFamily S n}
    (hg : Stack.GenusZero P.toBase) {i j k l : Fin n} {B : S.Opens}
    (F : NormalPole P i j B) (G : NormalPole P k l B) (h : i ≠ k)
    (hf : F.at h.symm = 0) (hG : G.at h = 0) {s : S} (hs : s ∈ B) :
    ∃ (C : S.Opens) (_ : s ∈ C) (_ : C ≤ B) (c : Γ(S, C)),
      ∀ {N : P.total.Opens} (e : N ≤ P.toBase ⁻¹ᵁ C)
        (a : N ≤ P.toBase ⁻¹ᵁ B ⊓ offMark P i) (b : N ≤ P.toBase ⁻¹ᵁ B ⊓ offMark P k),
        res[P.total, a] F.h * res[P.total, b] G.h = pb[P.toBase, C, N, e] c := by
  rw [F.at_eq] at hf
  rw [G.at_eq] at hG
  obtain ⟨U, hu, ub, u, eu⟩ := F.mul_extend G.h _ hG hs
  obtain ⟨V, hv, va, v, ev⟩ := G.mul_extend F.h _ hf hs
  let A := P.toBase ⁻¹ᵁ B ⊓ offMark P i
  let D := P.toBase ⁻¹ᵁ B ⊓ offMark P k
  let W := A ⊓ D
  let f := res[P.total, (inf_le_left : W ≤ A)] F.h * res[P.total, (inf_le_right : W ≤ D)] G.h
  have ef {N : P.total.Opens} (e : N ≤ W) :
      res[P.total, e] f = res[P.total, e.trans inf_le_left] F.h * res[P.total, e.trans inf_le_right] G.h := by
    dsimp only [f]
    rw [map_mul, functionRestrict_restrict, functionRestrict_restrict]
  obtain ⟨p, pw, _⟩ := exists_functionGlue (le_sup_left : W ≤ W ⊔ U) le_sup_right le_rfl f u
    ((ef inf_le_left).trans (eu inf_le_right (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right)).symm)
  have aw : (W ⊔ U) ⊓ V ≤ W :=
    le_inf (inf_le_right.trans va) (inf_le_left.trans (sup_le inf_le_right ub))
  have agree : res[P.total, (inf_le_left : (W ⊔ U) ⊓ V ≤ W ⊔ U)] p = res[P.total, inf_le_right] v := by
    rw [← functionRestrict_restrict aw (le_sup_left : W ≤ W ⊔ U) p, pw, ef,
      ev inf_le_right (aw.trans inf_le_right) (aw.trans inf_le_left), mul_comm]
  obtain ⟨q, qp, _⟩ := exists_functionGlue (le_sup_left : W ⊔ U ≤ W ⊔ U ⊔ V) le_sup_right le_rfl p v agree
  let C := B ⊓ P.marking i ⁻¹ᵁ U ⊓ P.marking k ⁻¹ᵁ V
  have cov : P.toBase ⁻¹ᵁ C ≤ W ⊔ U ⊔ V := by
    intro x hx
    have hx' : P.toBase x ∈ C := hx
    by_cases hi : x ∈ Set.range (P.marking i)
    · obtain ⟨t,rfl⟩ := hi
      rw [← Scheme.Hom.comp_apply, P.marking_comp_toBase] at hx'
      exact Opens.mem_sup.mpr (.inl (Opens.mem_sup.mpr (.inr hx'.1.2)))
    by_cases hk : x ∈ Set.range (P.marking k)
    · obtain ⟨t,rfl⟩ := hk
      rw [← Scheme.Hom.comp_apply, P.marking_comp_toBase] at hx'
      exact Opens.mem_sup.mpr (.inr hx'.2)
    exact Opens.mem_sup.mpr (.inl (Opens.mem_sup.mpr (.inl
      ⟨⟨hx'.1.1, (mem_offMark P i x).mpr hi⟩, ⟨hx'.1.1, (mem_offMark P k x).mpr hk⟩⟩)))
  have := isIso_app_of_genusZero P.toBase hg C
  obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso (P.toBase.app C)).2 (res[P.total, cov] q)
  refine ⟨C, ⟨⟨hs, hu⟩, hv⟩, inf_le_left.trans inf_le_left, c, fun {N} e a b => ?_⟩
  have he : pb[P.toBase, C, P.toBase ⁻¹ᵁ C, le_rfl] c = res[P.total, cov] q := by
    rw [← Scheme.Hom.app_eq_appLE]
    exact hc
  have eq := congrArg (res[P.total, e]) he
  rw [functionRestrict_appLE, functionRestrict_restrict] at eq
  have w : N ≤ W := le_inf a b
  rw [eq, ← functionRestrict_restrict (w.trans le_sup_left) le_sup_left q, qp,
    ← functionRestrict_restrict w le_sup_left p, pw, ef]

end HodgeAtoms
