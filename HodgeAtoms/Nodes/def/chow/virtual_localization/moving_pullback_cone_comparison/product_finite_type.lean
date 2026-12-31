module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_type

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The product of a separated scheme of finite type with a separated Deligne–Mumford stack of
finite type over the same base is of finite type. -/
theorem groupSchemeActionProduct_finiteType {S : Scheme.{u}} (G : Over S) [IsSeparated G.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] (Y : StackOver S)
    (hY : IsSeparatedDMFiniteType Y) :
    ∃ b : StackInGroupoids.Hom (groupSchemeActionProduct G Y).X (schemeStack S),
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (⟨(groupSchemeActionProduct G Y).X, b⟩ : StackOver S) := by
  let B : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
  have hB : IsSeparatedDMFiniteType B := by
    have : IsSeparated (Over.mk (𝟙 S)).hom := inferInstanceAs (IsSeparated (𝟙 S))
    have : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    have : QuasiCompact (Over.mk (𝟙 S)).hom := inferInstanceAs (QuasiCompact (𝟙 S))
    have h := schemeStackOver_dm_ft (Over.mk (𝟙 S))
    have e : (⟨schemeStack S, schemeStackMap (𝟙 S)⟩ : StackOver S) = B :=
      congrArg (StackOver.mk (schemeStack S)) schemeStackMap_id_eq
    exact (congrArg IsSeparatedDMFiniteType e).mp h
  have hG : IsSeparatedDMFiniteType (schemeOverStack G) := schemeStackOver_dm_ft G
  let f : StackOver.Hom (schemeOverStack G) B :=
    StackOver.Hom.mk' (schemeOverStack G).toBase fun _ _ => rfl
  let g : StackOver.Hom Y B := StackOver.Hom.mk' Y.toBase fun _ _ => rfl
  exact ⟨_, twoFibreProduct_finiteType f g hG.1 hB.1 hY.1 hG.2.1 hB.2.1 hY.2.1
    hG.2.2 hB.2.2 hY.2.2⟩

end HodgeAtoms.Stack
