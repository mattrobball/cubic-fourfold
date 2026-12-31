module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_from_marking
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_relations

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- **A common affine neighbourhood with pole charts for two contractions.** For two
forgotten-first-mark contractions of genus-zero prestable maps to the same target, every point of
the target has an affine neighbourhood inside the preimage of any affine open of the base
containing its image, over which both have a pole chart for the first marking. -/
theorem exists_affine_poleData_pair {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F F' : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {r' : F'.curve.total ⟶ G.curve.total}
    {hr : r ≫ G.curve.toBase = F.curve.toBase} {hr' : r' ≫ G.curve.toBase = F'.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hfib' : IsForgottenMarkFiberContraction F' G 0 r' hr')
    (hF : Stack.GenusZero F.curve.toBase) (hF' : Stack.GenusZero F'.curve.toBase)
    (Um : F.curve.total.Opens) (Um' : F'.curve.total.Opens)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking 0))
    (hUm' : ∀ x, x ∈ Um' ↔ x ∉ Set.range (F'.curve.marking 0))
    (y : G.curve.total) {B : S.Opens} (hyB : G.curve.toBase y ∈ B) :
    ∃ V₀ : G.curve.total.Opens, IsAffineOpen V₀ ∧ y ∈ V₀ ∧ V₀ ≤ G.curve.toBase ⁻¹ᵁ B ∧
      Nonempty (PoleData r (F.curve.marking 0) Um V₀) ∧
      Nonempty (PoleData r' (F'.curve.marking 0) Um' V₀) := by
  obtain ⟨A₁, hA₁, hyA₁, ⟨D₁⟩⟩ :=
    exists_poleData_of_isForgottenMarkFiberContraction hfib hF Um hUm y
  obtain ⟨A₂, hA₂, hyA₂, ⟨D₂⟩⟩ :=
    exists_poleData_of_isForgottenMarkFiberContraction hfib' hF' Um' hUm' y
  obtain ⟨U₀, hU₀, hyU₀, hU₀B⟩ :=
    (Opens.isBasis_iff_nbhd.mp G.curve.total.isBasis_affineOpens)
      (show y ∈ G.curve.toBase ⁻¹ᵁ B from hyB)
  obtain ⟨f₁, b₁, hfb₁, hyf₁⟩ := exists_basicOpen_le_affine_inter hA₁ (hU₀ : IsAffineOpen U₀) y
    ⟨hyA₁, hyU₀⟩
  have hV₁ : IsAffineOpen (G.curve.total.basicOpen b₁) := (hU₀ : IsAffineOpen U₀).basicOpen b₁
  have hyV₁ : y ∈ G.curve.total.basicOpen b₁ := hfb₁ ▸ hyf₁
  have hD₁ : Nonempty (PoleData r (F.curve.marking 0) Um (G.curve.total.basicOpen b₁)) := by
    obtain ⟨E, -⟩ := D₁.exists_restrict_basicOpen f₁
    rw [← hfb₁]
    exact ⟨E⟩
  obtain ⟨D₁'⟩ := hD₁
  obtain ⟨f₂, b₂, hfb₂, hyf₂⟩ := exists_basicOpen_le_affine_inter hA₂ hV₁ y ⟨hyA₂, hyV₁⟩
  refine ⟨G.curve.total.basicOpen b₂, hV₁.basicOpen b₂, hfb₂ ▸ hyf₂, ?_, ?_, ?_⟩
  · exact (G.curve.total.basicOpen_le b₂).trans
      ((G.curve.total.basicOpen_le b₁).trans hU₀B)
  · obtain ⟨E, -⟩ := D₁'.exists_restrict_basicOpen b₂
    exact ⟨E⟩
  · obtain ⟨E, -⟩ := D₂.exists_restrict_basicOpen f₂
    rw [← hfb₂]
    exact ⟨E⟩

end HodgeAtoms
