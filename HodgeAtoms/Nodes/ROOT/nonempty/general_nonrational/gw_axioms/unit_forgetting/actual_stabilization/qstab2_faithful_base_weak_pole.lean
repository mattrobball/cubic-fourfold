module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_chart_data

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "res[" X ", " h "]" =>
  CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))

local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

/-- After shrinking the affine base, a genus-zero pointed family has a weak pole chart whose
neighbourhood of the marking is affine. No comparison of the basic opens of the pole function
and its reciprocal is needed. -/
theorem exists_weakPoleData_toBase {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n)
    (i : Fin n) (hgenus : Stack.GenusZero P.toBase) (Um : P.total.Opens)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (P.marking i)) (s : S) :
    ∃ B : S.Opens, IsAffineOpen B ∧ s ∈ B ∧ Nonempty (WeakPoleData P.toBase (P.marking i) Um B) := by
  obtain ⟨σ, hσ, hbasis⟩ := exists_affine_basis_first_markingSection P i hgenus
  obtain ⟨B₀, hB₀, hsB₀, b, hb0⟩ := hbasis s
  obtain ⟨W, u, f, hWP, huf, hSP, hbasic_u, hbasic_f, hregular⟩ :=
    exists_pole_chart_data P i σ hσ B₀ hB₀ b hb0 hgenus Um hUm
  have hsmarkB₀ : P.marking i s ∈ P.toBase ⁻¹ᵁ B₀ := by
    change P.toBase (P.marking i s) ∈ B₀
    rw [← Scheme.Hom.comp_apply, P.marking_comp_toBase]
    exact hsB₀
  obtain ⟨N, hNW, hsN, hkerN⟩ := hSP (P.marking i s) ⟨s, rfl⟩ hsmarkB₀
  have hkerN' : (P.marking i).ker.ideal N = Ideal.span {res[P.total, hNW] u} := hkerN
  let M : S.Opens := (P.marking i) ⁻¹ᵁ (N : P.total.Opens)
  have hsM : s ∈ M := hsN
  have hMB₀ : M ≤ B₀ := by
    intro t ht
    have hNt : P.marking i t ∈ (N : P.total.Opens) := ht
    have hWt : P.marking i t ∈ W := hNW hNt
    have hBt : P.marking i t ∈ P.toBase ⁻¹ᵁ B₀ := hWP hWt
    change P.toBase (P.marking i t) ∈ B₀ at hBt
    rwa [← Scheme.Hom.comp_apply, P.marking_comp_toBase] at hBt
  obtain ⟨φ, hφM, hsφ⟩ := hB₀.exists_basicOpen_le (V := M) ⟨s, hsM⟩ hsB₀
  let B : S.Opens := S.basicOpen φ
  have hBB₀ : B ≤ B₀ := hφM.trans hMB₀
  have hBM : B ≤ M := hφM
  have hB : IsAffineOpen B := hB₀.basicOpen φ
  have hsB : s ∈ B := hsφ
  have hNB₀ : (N : P.total.Opens) ≤ P.toBase ⁻¹ᵁ B₀ := hNW.trans hWP
  set W' : P.total.Opens := P.total.basicOpen (pb[P.toBase, B₀, N, hNB₀] φ) with hW'
  have hW'eq : W' = (N : P.total.Opens) ⊓ P.toBase ⁻¹ᵁ B := by
    rw [hW', Scheme.basicOpen_appLE]
  have hW'N : W' ≤ (N : P.total.Opens) := hW'eq.le.trans inf_le_left
  have hW'W : W' ≤ W := hW'N.trans hNW
  have hW'B : W' ≤ P.toBase ⁻¹ᵁ B := hW'eq.le.trans inf_le_right
  have hmono : P.toBase ⁻¹ᵁ B ⊓ Um ≤ P.toBase ⁻¹ᵁ B₀ ⊓ Um :=
    inf_le_inf_right Um (P.toBase.preimage_mono hBB₀)
  have hu : P.total.basicOpen (res[P.total, hW'W] u) = W' ⊓ Um := by
    rw [Scheme.basicOpen_res, hbasic_u]
    exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
      (le_inf inf_le_left (le_inf (inf_le_left.trans hW'W) inf_le_right))
  have hmul : res[P.total, hu.le.trans (inf_le_inf_right Um hW'B)]
        (res[P.total, hmono] f) *
      res[P.total, P.total.basicOpen_le (res[P.total, hW'W] u)]
        (res[P.total, hW'W] u) = 1 := by
    have hle' : P.total.basicOpen (res[P.total, hW'W] u) ≤
        (P.toBase ⁻¹ᵁ B₀ ⊓ Um) ⊓ W := by
      rw [hu]
      exact le_inf
        (le_inf (inf_le_left.trans (hW'B.trans (P.toBase.preimage_mono hBB₀))) inf_le_right)
        (inf_le_left.trans hW'W)
    have h1 := congrArg (res[P.total, hle']) huf
    rw [map_mul, map_one, functionRestrict_restrict, functionRestrict_restrict] at h1
    rw [functionRestrict_restrict, functionRestrict_restrict]
    exact h1
  have haff : IsAffineOpen W' := N.2.basicOpen _
  let Waff : P.total.affineOpens := ⟨W', haff⟩
  have hker : (P.marking i).ker.ideal Waff = Ideal.span {res[P.total, hW'W] u} := by
    rw [← (P.marking i).ker.map_ideal (U := Waff) (V := N) hW'N, hkerN',
      Ideal.map_span, Set.image_singleton]
    have hu_restrict : res[P.total, hW'N] (res[P.total, hNW] u) =
        res[P.total, hW'W] u :=
      functionRestrict_restrict hW'N hNW u
    exact congrArg (fun v : Γ(P.total, W') => Ideal.span {v}) hu_restrict
  have hcover : P.toBase ⁻¹ᵁ B ≤ Um ⊔ W' := by
    intro x hx
    by_cases hxUm : x ∈ Um
    · exact Opens.mem_sup.mpr (Or.inl hxUm)
    · apply Opens.mem_sup.mpr (Or.inr ?_)
      have hxrange : x ∈ Set.range (P.marking i) := by
        by_contra h
        exact hxUm ((hUm x).mpr h)
      obtain ⟨t, rfl⟩ := hxrange
      have htB : t ∈ B := by
        have hxt : P.marking i t ∈ P.toBase ⁻¹ᵁ B := hx
        change P.toBase (P.marking i t) ∈ B at hxt
        rwa [← Scheme.Hom.comp_apply, P.marking_comp_toBase] at hxt
      have htM : t ∈ M := hBM htB
      exact hW'eq.ge ⟨htM, hx⟩
  refine ⟨B, hB, hsB, ⟨{
    W := W'
    isAffine := haff
    le := hW'B
    cover := hcover
    u := res[P.total, hW'W] u
    h := res[P.total, hmono] f
    basic_u := hu
    mul := hmul
    ker := hker
    regular := fun T hT a ha => hregular T (hT.trans hW'W) a (by
      rwa [functionRestrict_restrict] at ha) }⟩⟩

end HodgeAtoms
