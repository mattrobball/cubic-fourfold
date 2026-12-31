module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.common_embedding
public import HodgeAtoms.Nodes.def.chow.virtual_localization.rank_locus.restriction.chart_exists
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.pair_base.api
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.structure_presheaf_is_sheaf

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Refine the marked embedding charts simultaneously on a closed substack. Both
squares on the inner centre are Cartesian, and the two prescribed arrows on that
centre agree with the marked point of the refinement. -/
theorem coneSpecialization_nestedEmbedding {X S Z : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (w : StackInGroupoids.Hom Z X) (hw : IsClosedImmersion w)
    (W₁ W₂ : RelativeConeEmbeddingChart p) [IsAffine W₁.P]
    {z₁ z₂ : Z.toSchPseudofunctor.CoGrothendieck}
    (a₁ : (map w).obj z₁ ⟶ W₁.point) (a₂ : (map w).obj z₂ ⟶ W₂.point)
    (h₁ : Nonempty (IsTerminal (CostructuredArrow.mk a₁)))
    (h₂ : Nonempty (IsTerminal (CostructuredArrow.mk a₂)))
    {K : Type} [Field K] (o : Z.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
    (g : (⟨Spec (.of K), o⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ z₁)
    (f : (⟨Spec (.of K), o⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ z₂) :
    let e₀ := λ_ p ≪≫ (ρ_ p).symm
    ∃ (W' : RelativeConeEmbeddingChart p)
      (f₁ : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor) e₀ W₁ W')
      (f₂ : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor) e₀ W₂ W'),
      IsAffine W'.P ∧ Etale f₁.r ∧ Etale f₁.h ∧ Etale f₂.h ∧ IsPullback W'.i f₁.h f₁.r W₁.i ∧
      ∃ (z : Z.toSchPseudofunctor.CoGrothendieck) (a : (map w).obj z ⟶ W'.point)
        (b₁ : z ⟶ z₁) (b₂ : z ⟶ z₂),
        AlgebraicGeometry.IsClosedImmersion a.base ∧ Nonempty (IsTerminal (CostructuredArrow.mk a)) ∧
        a ≫ f₁.pointMap = (map w).map b₁ ≫ a₁ ∧ a ≫ f₂.pointMap = (map w).map b₂ ≫ a₂ ∧
        IsPullback b₁.base a.base a₁.base f₁.h ∧ IsPullback b₂.base a.base a₂.base f₂.h ∧
        ∃ (K' : Type) (_ : Field K') (v : Z.toSchPseudofunctor.obj ⟨op (Spec (.of K'))⟩)
          (d : (⟨Spec (.of K'), v⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨Spec (.of K), o⟩)
          (n : (⟨Spec (.of K'), v⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ z),
          d ≫ g = n ≫ b₁ ∧ d ≫ f = n ≫ b₂ := by
  intro e₀
  let F := map w
  obtain ⟨W', f₁, f₂, aff, er, eh₁, eh₂, pb, K', fld, v, d, n, e₁, e₂⟩ :=
    coneSpecialization_commonEmbedding W₁ W₂ ((w.app _).toFunctor.obj o)
      (F.map g ≫ a₁) (F.map f ≫ a₂)
  obtain ⟨z, a, ca, ha⟩ := exists_terminal_arrow_of_isClosedImmersion hw W'.toSource
  change F.obj z ⟶ W'.point at a
  obtain ⟨b₁, hb₁, -⟩ := (terminal_arrow_iff a₁).mp h₁ z (a ≫ f₁.pointMap)
  obtain ⟨b₂, hb₂, -⟩ := (terminal_arrow_iff a₂).mp h₂ z (a ≫ f₂.pointMap)
  refine ⟨W', f₁, f₂, aff, er, eh₁, eh₂, pb, z, a, b₁, b₂, ca, ha, hb₁.symm, hb₂.symm,
    f₁.pointMap_base ▸ isPullback_of_terminal_arrows a₁ h₁ a ha f₁.pointMap b₁ hb₁.symm,
    f₂.pointMap_base ▸ isPullback_of_terminal_arrows a₂ h₂ a ha f₂.pointMap b₂ hb₂.symm, ?_⟩
  let t := Pseudofunctor.CoGrothendieck.domainCartesianLift o d.base
  let r := Pseudofunctor.CoGrothendieck.cartesianLift o d.base
  obtain ⟨u, _, hu⟩ := StackBigFlatSite.factor_over _ X.isGroupoid (F.map r) d
    (𝟙 (Spec (.of K'))) (Category.id_comp _)
  obtain ⟨l, hl, -⟩ := (terminal_arrow_iff a).mp ha t (u ≫ n)
  refine ⟨K', fld, t.fiber, r, l, ?_, ?_⟩
  · apply ((terminal_arrow_iff a₁).mp h₁ t (u ≫ n ≫ f₁.pointMap)).unique
    · rw [Functor.map_comp, Category.assoc, ← e₁, ← Category.assoc u d, hu]
    · rw [Functor.map_comp, Category.assoc, hb₁, ← Category.assoc, hl, Category.assoc]
  · apply ((terminal_arrow_iff a₂).mp h₂ t (u ≫ n ≫ f₂.pointMap)).unique
    · rw [Functor.map_comp, Category.assoc, ← e₂, ← Category.assoc u d, hu]
    · rw [Functor.map_comp, Category.assoc, hb₂, ← Category.assoc, hl, Category.assoc]

end HodgeAtoms.Stack
