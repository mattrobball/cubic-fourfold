module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map.induced.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram.api

/-!
# The map of common comparison spaces given by an equivariant map
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
/-- An equivariant map of stacks with torus action induces a map of the common comparison spaces of
two good pairs, and this map is the base change of the map of mixed stages along each of the two
projections. -/
theorem exists_commonStage_restriction {k : Type} [Field k] {r : ℕ}
    (Z X : AffineEquivariantDMStack k r) (α : Z.action.action ⟶ X.action.action) {v d : ℤ}
    (a c : EdidinGrahamStablePair (K := k) r v d) :
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let qX := stackActionQuotientForget T X.stack X.action
    let qZ := stackActionQuotientForget T Z.stack Z.action
    let m : StackInGroupoids.Hom (a.mixed qZ).X (a.mixed qX).X := (a.mixedMap Z X α).left
    let n : StackInGroupoids.Hom (c.mixed qZ).X (c.mixed qX).X := (c.mixedMap Z X α).left
    ∃ (h : StackOver.Hom (a.common c qZ) (a.common c qX))
      (θ₁ : Cell((a.common c qZ).X, (a.mixed qX).X;
        (a.commonFst c qZ).left.vcomp m, h.left.vcomp (a.commonFst c qX).left))
      (θ₂ : Cell((a.common c qZ).X, (c.mixed qX).X;
        (a.commonSnd c qZ).left.vcomp n, h.left.vcomp (a.commonSnd c qX).left)),
      IsTwoCartesianWithCell m (a.commonFst c qX).left (a.commonFst c qZ).left h.left θ₁ ∧
      IsTwoCartesianWithCell n (a.commonSnd c qX).left (a.commonSnd c qZ).left h.left θ₂ := by
  intro T qX qZ m n
  obtain ⟨θ, hθ⟩ := exists_inducedDiagram_stage_eq_mixedMap Z X α
  let D : EdidinGrahamRelativeMixedSpaces qZ := ⟨stackActionQuotient T X.stack X.action, qX,
    stackActionQuotientMap T Z.stack X.stack Z.action X.action α, θ⟩
  obtain ⟨⟨s₁, p₁, f₁, g₁, e₁⟩, s₂, p₂, f₂, g₂, e₂⟩ := inducedDiagram_cartesian (K := k) (t := r) D a c
  have key : ∀ (ma : StackOver.Hom (a.mixed qZ) (a.mixed qX)) (mc : StackOver.Hom (c.mixed qZ) (c.mixed qX))
      (_ : (D.inducedDiagram v d).stage a = ma) (_ : (D.inducedDiagram v d).stage c = mc),
      ∃ (h : StackOver.Hom (a.common c qZ) (a.common c qX))
        (θ₁ : Cell((a.common c qZ).X, (a.mixed qX).X;
          (a.commonFst c qZ).left.vcomp ma.left, h.left.vcomp (a.commonFst c qX).left))
        (θ₂ : Cell((a.common c qZ).X, (c.mixed qX).X;
          (a.commonSnd c qZ).left.vcomp mc.left, h.left.vcomp (a.commonSnd c qX).left)),
        IsTwoCartesianWithCell ma.left (a.commonFst c qX).left (a.commonFst c qZ).left h.left θ₁ ∧
        IsTwoCartesianWithCell mc.left (a.commonSnd c qX).left (a.commonSnd c qZ).left h.left θ₂ := by
    rintro _ _ rfl rfl
    exact ⟨(D.inducedDiagram v d).common a c, (D.inducedDiagram v d).fstCell a c,
      (D.inducedDiagram v d).sndCell a c, .of_square s₁ p₁ f₁ g₁ e₁,
      .of_square s₂ p₂ f₂ g₂ e₂⟩
  exact key _ _ (hθ a) (hθ c)

end HodgeAtoms
