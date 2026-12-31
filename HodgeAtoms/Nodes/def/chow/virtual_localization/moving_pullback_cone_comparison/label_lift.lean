module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A label on the target of an atlas arrow pulls back to a label on its
source, with an arrow of labelled tests over the given arrow. -/
theorem exists_lift_actionProjection {S : Scheme.{u}} (G : Over S) (F : StackOver S)
    {x y : F.X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y)
    (h : Σ g, ((schemeOverStack G).toBase.app ⟨op y.base⟩).toFunctor.obj g ≅
      (F.toBase.app ⟨op y.base⟩).toFunctor.obj y.fiber) :
    ∃ (k : Σ g, ((schemeOverStack G).toBase.app ⟨op x.base⟩).toFunctor.obj g ≅
          (F.toBase.app ⟨op x.base⟩).toFunctor.obj x.fiber)
      (l : (⟨x.base, ⟨k.1, x.fiber, k.2⟩⟩ :
          (groupSchemeActionProduct G F).X.toSchPseudofunctor.CoGrothendieck) ⟶
        ⟨y.base, ⟨h.1, y.fiber, h.2⟩⟩),
      (map (groupSchemeActionProjectionPseudofunctor G F)).map l = f := by
  have := F.X.isGroupoid x.base
  let z := ((groupSchemeActionProduct G F).X.toSchPseudofunctor.map f.base.op.toLoc).toFunctor.obj
    ⟨h.1, y.fiber, h.2⟩
  let e := z.iso ≪≫ (F.toBase.app ⟨op x.base⟩).toFunctor.mapIso (asIso f.fiber).symm
  refine ⟨⟨z.fst, e⟩, ⟨f.base, ⟨𝟙 _, f.fiber, HodgeAtoms.schemeStack_hom_subsingleton (S := S) ⟨op x.base⟩ _ _⟩⟩, ?_⟩
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ f (by rfl) ?_
  change f.fiber ≫ 𝟙 _ = f.fiber ≫ 𝟙 _
  rfl

end HodgeAtoms.Stack
