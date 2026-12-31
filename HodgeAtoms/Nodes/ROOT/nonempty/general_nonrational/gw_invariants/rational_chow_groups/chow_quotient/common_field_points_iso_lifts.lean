module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An isomorphism between two objects of a stack over a scheme, pulled back along a
morphism of schemes, induces an isomorphism between the corresponding maps from the
source scheme's stack. -/
@[blueprint "common_field_points_iso_lifts"]
theorem commonFieldPoints_iso_lifts
    {S₁ S₂ L M : Scheme.{u}} {X : StackInGroupoids.{u}}
    (g : M ⟶ L)
    (s₁ : L ⟶ S₁)
    (s₂ : L ⟶ S₂)
    (r₁ : StackInGroupoids.Hom (schemeStack S₁) X)
    (r₂ : StackInGroupoids.Hom (schemeStack S₂) X)
    (hiso : Nonempty (((r₁.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s₁))) ≅
      ((r₂.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s₂))))):
    Nonempty ((show (schemeStack M).toSchPseudofunctor ⟶
      X.toSchPseudofunctor from (HodgeAtoms.schemeStackMap (g ≫ s₁)).vcomp r₁) ≅
      (show (schemeStack M).toSchPseudofunctor ⟶
      X.toSchPseudofunctor from (HodgeAtoms.schemeStackMap (g ≫ s₂)).vcomp r₂)) := by
  classical
  rcases hiso with ⟨e⟩
  let Y := Pseudofunctor.yonedaEquiv.{u + 1} X.toSchPseudofunctor M
  let m₁ := (HodgeAtoms.schemeStackMap (g ≫ s₁)).vcomp r₁
  let m₂ := (HodgeAtoms.schemeStackMap (g ≫ s₂)).vcomp r₂
  have nat₁ := Cat.Hom.toNatIso (r₁.naturality g.op.toLoc)
  have nat₂ := Cat.Hom.toNatIso (r₂.naturality g.op.toLoc)
  have h1 : Y.functor.obj m₁ =
      (r₁.app ⟨op M⟩).toFunctor.obj (ULift.up (Discrete.mk (g ≫ s₁))) := by
    show (m₁.app ⟨op M⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj M) (op M)).symm (𝟙 M)) =
      (r₁.app ⟨op M⟩).toFunctor.obj (ULift.up (Discrete.mk (g ≫ s₁)))
    rw [show (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj M) (op M)).symm (𝟙 M) =
        ULift.up (Discrete.mk (𝟙 M)) from rfl]
    show (r₁.app ⟨op M⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 M ≫ g ≫ s₁))) =
      (r₁.app ⟨op M⟩).toFunctor.obj (ULift.up (Discrete.mk (g ≫ s₁)))
    rw [Category.id_comp]
  have h2 : Y.functor.obj m₂ =
      (r₂.app ⟨op M⟩).toFunctor.obj (ULift.up (Discrete.mk (g ≫ s₂))) := by
    show (m₂.app ⟨op M⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj M) (op M)).symm (𝟙 M)) =
      (r₂.app ⟨op M⟩).toFunctor.obj (ULift.up (Discrete.mk (g ≫ s₂)))
    rw [show (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj M) (op M)).symm (𝟙 M) =
        ULift.up (Discrete.mk (𝟙 M)) from rfl]
    show (r₂.app ⟨op M⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 M ≫ g ≫ s₂))) =
      (r₂.app ⟨op M⟩).toFunctor.obj (ULift.up (Discrete.mk (g ≫ s₂)))
    rw [Category.id_comp]
  have n1 : (r₁.app ⟨op M⟩).toFunctor.obj (ULift.up (Discrete.mk (g ≫ s₁))) ≅
      (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((r₁.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s₁))) :=
    nat₁.app (ULift.up (Discrete.mk s₁))
  have n2 : (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((r₂.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s₂))) ≅
      (r₂.app ⟨op M⟩).toFunctor.obj (ULift.up (Discrete.mk (g ≫ s₂))) :=
    (nat₂.app (ULift.up (Discrete.mk s₂))).symm
  have keyIso : Y.functor.obj m₁ ≅ Y.functor.obj m₂ := by
    rw [h1, h2]
    exact n1.trans
      (((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso e).trans n2)
  exact ⟨Y.functor.preimageIso keyIso⟩

end HodgeAtoms.Stack
