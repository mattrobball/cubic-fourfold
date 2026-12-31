module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
open CategoryTheory.Pseudofunctor (CoGrothendieck)

open MarkedCurveSections
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (StackInGroupoids.toSchPseudofunctor A).obj ⟨op S⟩
local notation "dom(" a "," d ")" => (ap(Over.Hom.left a,_)).obj d
variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {D : StackOver (Spec (.of ℂ))}
    {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂} {T : PrestableTheory Y k β}
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (a₁ : StackOver.Hom D T₁.base) (a₂ : StackOver.Hom D T₂.base)
    (γ : StackOver.Hom D T.base)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
local notation "cutAt(" S "," d ")" => H.glue (CoGrothendieck.mk S d)

/-- Restriction to both marked pieces commutes with pullback of a map on the glued curve. -/
theorem cutRestriction_natural {S V : Scheme.{0}} {z : ob(D.X,S)} {z' : ob(D.X,V)}
    (d : CoGrothendieck.mk V z' ⟶ CoGrothendieck.mk S z)
    (v : (μ.family dom(γ,z)).space.left.obj ⟶ yoneda.obj Y.scheme)
    (v' : (μ.family dom(γ,z')).space.left.obj ⟶ yoneda.obj Y.scheme)
    (nat : HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (γ.left.vcomp μ.b)).map d) ≫ v = v') :
    HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map μ₁.b).map
        ((CoGrothendieck.map a₁.left).map d)) ≫ (cutAt(S,z)).left.left.hom ≫ v =
      (cutAt(V,z')).left.left.hom ≫ v' ∧
    HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map μ₂.b).map
        ((CoGrothendieck.map a₂.left).map d)) ≫ (cutAt(S,z)).right.left.hom ≫ v =
      (cutAt(V,z')).right.left.hom ≫ v' := by
  subst v'
  have hl := H.left_comm d
  have hr := H.right_comm d
  erw [coGrothendieck_map_comp_map a₁.left μ₁.b] at hl
  erw [coGrothendieck_map_comp_map a₂.left μ₂.b] at hr
  constructor
  · erw [← Category.assoc, ← hl, Category.assoc]
  · erw [← Category.assoc, ← hr, Category.assoc]


end HodgeAtoms.Stack
