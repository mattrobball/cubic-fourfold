module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Sites.Descent.Discrete

/-!
# 2-Yoneda extension of the identity-point isomorphism

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_comparison_b0`:
an isomorphism at the identity `T`-point between `t` and the whiskering of `pOver.left` along
`eT.hom` extends to a 2-isomorphism of strong transformations `h_T → 𝒳.X`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- 2-Yoneda for the discrete scheme stack: an isomorphism at `id_T` between `t` and the
whiskering of `pOver.left` along `eT.hom` extends to a 2-isomorphism of strong
transformations. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_comparison_b0_yoneda"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_comparisonB0_yoneda
    (T Ua : Scheme.{u})
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (pOver : StackOver.Hom
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ht𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ T),
      𝒳.str ((t.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from T)
    (eT : T ≅ Ua)
    (αt : (t.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≅
      (pOver.left.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ Ua)) from ⟨⟨eT.hom⟩⟩)) :
    Nonempty
      (@Iso _ Pseudofunctor.StrongTrans.homCategory t
        (Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.ofPresheafMap (CategoryTheory.yoneda.map eT.hom))
          pOver.left)) := by
  refine ⟨(StackInGroupoids.yonedaEquiv T 𝒳.X).functor.preimageIso ?_⟩
  change (t.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≅
    (pOver.left.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ Ua)) from ⟨⟨𝟙 T ≫ eT.hom⟩⟩)
  rw [Category.id_comp]
  exact αt

end HodgeAtoms.Stack
