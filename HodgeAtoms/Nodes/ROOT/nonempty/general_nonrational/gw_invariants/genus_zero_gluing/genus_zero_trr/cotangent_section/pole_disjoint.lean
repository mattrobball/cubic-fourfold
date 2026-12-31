module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.pole_product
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

/-- A mark with zero pole value lies outside the open on which the reciprocal is defined. -/
theorem NormalPole.notMem_near_of_at_zero {S : Scheme.{u}} {n : ℕ} {P : PointedPrestableFamily S n}
    {i j k : Fin n} {B : S.Opens} (F : NormalPole P i j B) (hk : k ≠ i)
    (hF : F.at hk = 0) {s : S} (hs : s ∈ B) : P.marking k s ∉ F.near := by
  intro hx
  have h : s ∈ S.basicOpen (F.at hk) := by
    rw [F.at_eq, Scheme.basicOpen_appLE, ← F.near_off]
    exact ⟨hs, hx, (le_preimage_offMark P hk B hs).2⟩
  rw [hF, Scheme.basicOpen_zero] at h
  exact h

/-- If the pole at the first mark also vanishes at a third mark, its reciprocal chart
is disjoint from the reciprocal chart of the opposite pole. -/
theorem NormalPole.disjoint_near {S : Scheme.{u}} {n : ℕ} {P : PointedPrestableFamily S n}
    (hg : Stack.GenusZero P.toBase) {i j k l r : Fin n} {B : S.Opens}
    (F : NormalPole P i j B) (G : NormalPole P k l B) (h : i ≠ k)
    (hf : F.at h.symm = 0) (hG : G.at h = 0)
    (hi : r ≠ i) (hk : r ≠ k) (hr : F.at hi = 0) : Disjoint F.near G.near := by
  rw [disjoint_iff_inf_le]
  intro x hx
  have hs : P.toBase x ∈ B := F.near_le hx.1
  have ho : x ∈ offMark P i := by
    rw [mem_offMark]
    rintro ⟨s, rfl⟩
    rw [← Scheme.Hom.comp_apply, P.marking_comp_toBase] at hs
    exact G.notMem_near_of_at_zero h hG hs hx.2
  have ho' : x ∈ offMark P k := by
    rw [mem_offMark]
    rintro ⟨s, rfl⟩
    rw [← Scheme.Hom.comp_apply, P.marking_comp_toBase] at hs
    exact F.notMem_near_of_at_zero h.symm hf hs hx.1
  obtain ⟨C, hc, cb, c, eq⟩ := NormalPole.product_constant hg F G h hf hG hs
  let N := (P.toBase ⁻¹ᵁ C ⊓ offMark P i) ⊓ offMark P k
  have e : N ≤ P.toBase ⁻¹ᵁ C := inf_le_left.trans inf_le_left
  have a : N ≤ P.toBase ⁻¹ᵁ B ⊓ offMark P i := fun _ hn => ⟨cb hn.1.1, hn.1.2⟩
  have b : N ≤ P.toBase ⁻¹ᵁ B ⊓ offMark P k := fun _ hn => ⟨cb hn.1.1, hn.2⟩
  have m : C ≤ P.marking r ⁻¹ᵁ N := fun _ ht =>
    ⟨le_preimage_offMark P hi C ht, (le_preimage_offMark P hk C ht).2⟩
  have eq' := eq e a b
  have eval := congrArg (pb[P.marking r, N, C, m]) eq'
  rw [map_mul, appLE_functionRestrict, marking_appLE_toBase P r e m le_rfl, res_self] at eval
  have hh := congrArg (res[S, cb]) hr
  rw [F.at_eq, functionRestrict_appLE, map_zero] at hh
  rw [hh, zero_mul] at eval
  have h0 := eq'.trans (by rw [← eval, map_zero])
  have hxN : x ∈ N := ⟨⟨hc, ho⟩,ho'⟩
  have hx0 : x ∈ P.total.basicOpen (res[P.total, a] F.h * res[P.total, b] G.h) := by
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_res, Scheme.basicOpen_res, ← F.near_off, ← G.near_off]
    exact ⟨⟨hxN, hx.1, ho⟩, hxN, hx.2, ho'⟩
  rwa [h0, Scheme.basicOpen_zero] at hx0

end HodgeAtoms
