module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_glue

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- Maps of the two pieces of a glued family, over a map of bases and compatible with the glued marks,
come from exactly one map of the glued families. -/
theorem OneNodeCurveGlued.exists_total {T T' : Scheme.{u}} (t : T ⟶ T') {n₁ n₂ k : ℕ} {i₁ : Fin n₁}
    {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {A₁ : MarkedCurveFamily T n₁}
    {A₂ : MarkedCurveFamily T n₂} {A : MarkedCurveFamily T k} {A₁' : MarkedCurveFamily T' n₁}
    {A₂' : MarkedCurveFamily T' n₂} {A' : MarkedCurveFamily T' k}
    (G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A) (G' : OneNodeCurveGlued i₁ i₂ e A₁' A₂' A')
    (θ₁ : A₁.space.left.obj ⟶ A₁'.space.left.obj) (θ₂ : A₂.space.left.obj ⟶ A₂'.space.left.obj)
    (h₁ : θ₁ ≫ A₁'.space.hom.hom = A₁.space.hom.hom ≫ yoneda.map t) (h₂ : θ₂ ≫ A₂'.space.hom.hom = A₂.space.hom.hom ≫ yoneda.map t)
    (m₁ : (A₁.marking i₁).hom ≫ θ₁ = yoneda.map t ≫ (A₁'.marking i₁).hom)
    (m₂ : (A₂.marking i₂).hom ≫ θ₂ = yoneda.map t ≫ (A₂'.marking i₂).hom) :
    ∃! θ : A.space.left.obj ⟶ A'.space.left.obj, θ ≫ A'.space.hom.hom = A.space.hom.hom ≫ yoneda.map t ∧
      G.left.left.hom ≫ θ = θ₁ ≫ G'.left.left.hom ∧
      G.right.left.hom ≫ θ = θ₂ ≫ G'.right.left.hom := by
  obtain ⟨𝒰, h𝒰⟩ := G.etaleLocally
  obtain ⟨𝒰', h𝒰'⟩ := G'.etaleLocally
  have wl' : G'.left.left.hom ≫ A'.space.hom.hom = A₁'.space.hom.hom := congrArg (·.hom) (Over.w G'.left)
  have wr' : G'.right.left.hom ≫ A'.space.hom.hom = A₂'.space.hom.hom := congrArg (·.hom) (Over.w G'.right)
  exact curveTotal_existsUnique_of_cover t _ (refinedCover_sieve_mem t 𝒰 𝒰')
    (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.isSheaf A'.space.left.property)
    (congrArg (·.hom) (Over.w G.left)) (congrArg (·.hom) (Over.w G.right))
    (by rw [Category.assoc, wl', h₁]) (by rw [Category.assoc, wr', h₂])
    (fun W w ij g hg => curveTotal_existsUnique_chart t G G' θ₁ θ₂ h₁ h₂ m₁ m₂ (h𝒰 ij.1) (h𝒰' ij.2)
      (g ≫ pullback.snd _ _) (g ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans hg)
      (by rw [← hg, Category.assoc, Category.assoc, ← pullback.condition, Category.assoc]))

end HodgeAtoms
