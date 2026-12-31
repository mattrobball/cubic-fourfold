module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_endpoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.chart_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Pasting the chart square with a change of source over the identity
gives the chart cell for the composite source map. -/
theorem markedChartPasteCell {𝓑 : Type*} [Bicategory 𝓑] {u y x b p : 𝓑}
    (g : y ⟶ x) (f : x ⟶ b) (l : u ⟶ y) (i : u ⟶ p) (k : p ⟶ b)
    (a : l ≫ g ≫ f ≅ i ≫ k) :
    ((α_ l g f) ≪≫ Bicategory.whiskerLeftIso l (ρ_ (g ≫ f)).symm ≪≫
      (α_ l (g ≫ f) (𝟙 b)).symm ≪≫ Bicategory.whiskerRightIso a (𝟙 b) ≪≫
      (α_ i k (𝟙 b))) ≪≫ Bicategory.whiskerLeftIso i (ρ_ k) = (α_ l g f) ≪≫ a := by
  apply Iso.ext
  simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Iso.symm_hom]
  bicategory

set_option backward.isDefEq.respectTransparency false in
/-- Pasting a descent over the identity with the square of a chart
gives the single descent from the original source to the immersion. -/
theorem markedChartDescent {X Y B U P : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford U) (hP : IsAlgebraicStack P)
    (g : St Y ⟶ St X) (p : St X ⟶ St B) (l : St U ⟶ St Y)
    (i : St U ⟶ St P) (k : St P ⟶ St B)
    (a : l ≫ g ≫ p ≅ i ≫ k)
    (A : RelativeDmCotangentPresentation p)
    (A' : RelativeDmCotangentPresentation (X := Y) (S := B) (g ≫ p))
    (I : RelativeDmCotangentPresentation i) :
    (dmDerivedPullbackCompIso g l hX hY hU).hom.app (A.cotangentObject hX hB) ≫
      (dmStackDerivedPullback l hY hU).map
        (RelativeDmCotangentDescent hX hY hB hB p (g ≫ p) g (𝟙 (St B))
          (ρ_ (g ≫ p)).symm A A').val ≫
      (RelativeDmCotangentDescent hY hU hB hP (g ≫ p) i l k a A' I).val =
    (RelativeDmCotangentDescent hX hU hB hP p i (l ≫ g) k ((α_ l g p) ≪≫ a) A I).val := by
  refine (relativeDmCotangentDescent_comp hX hY hU hB hB hP
    (g := g) (g' := l) (h := 𝟙 (St B)) (h' := k)
    (e := (ρ_ (g ≫ p)).symm) (e' := a) A A' I).symm.trans ?_
  exact relativeDmCotangentDescent_val_congr_bottom (l ≫ g) (k ≫ 𝟙 (St B)) _ A I hX hU hB hP
    (β := ρ_ k) (markedChartPasteCell g p l i k a)

end HodgeAtoms.Stack
