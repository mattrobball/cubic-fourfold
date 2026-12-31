module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_two_objects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.pullback_shift_single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.transport_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.transport_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_pullback_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MonoidalCategory MonoidalClosed Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "D[" X "]" => DerivedCategory (Mod[X])

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- A fibrewise self-equivalence of a Deligne–Mumford stack admits an inverse morphism, and
derived pullback along the two morphisms are inverse equivalences of the derived category. -/
@[blueprint "HodgeAtoms.Stack.nonempty_dmStackDerivedPullback_inverse"]
theorem nonempty_dmStackDerivedPullback_inverse
    {U : StackInGroupoids.{u}} (hU : IsDeligneMumford U)
    (θ : StackInGroupoids.Hom U U)
    (hθ : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (θ.app T).toFunctor.IsEquivalence) :
    ∃ θinv : StackInGroupoids.Hom U U,
      Nonempty ((dmStackDerivedPullback θ hU hU) ⋙
        (dmStackDerivedPullback θinv hU hU) ≅ 𝟭 D[U]) ∧
      Nonempty ((dmStackDerivedPullback θinv hU hU) ⋙
        (dmStackDerivedPullback θ hU hU) ≅ 𝟭 D[U]) := by
  haveI hpw : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (θ.app a).toFunctor.IsEquivalence := hθ
  let E := θ.equivalenceOfIsEquivalence
  let θinv : StackInGroupoids.Hom U U := E.inv
  let h1iso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := U.toSchPseudofunctor))
      (θ.vcomp θinv) (Pseudofunctor.StrongTrans.id U.toSchPseudofunctor) := E.unit.symm
  let h2iso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := U.toSchPseudofunctor))
      (θinv.vcomp θ) (Pseudofunctor.StrongTrans.id U.toSchPseudofunctor) := E.counit
  let Linv' : D[U] ⥤ D[U] := dmStackDerivedPullback θinv hU hU
  let L : D[U] ⥤ D[U] := dmStackDerivedPullback θ hU hU
  let eComp1 : dmStackDerivedPullback (θ.vcomp θinv) hU hU ≅
      dmStackDerivedPullback θinv hU hU ⋙ dmStackDerivedPullback θ hU hU :=
    dmDerivedPullbackCompIso (f := θinv) (g := θ) hU hU hU
  let e1a : dmStackDerivedPullback (θ.vcomp θinv) hU hU ≅
      dmStackDerivedPullback (Pseudofunctor.StrongTrans.id U.toSchPseudofunctor) hU hU :=
    dmEtaleDerivedTwoMorphism hU hU h1iso
  let e1b : dmStackDerivedPullback (Pseudofunctor.StrongTrans.id U.toSchPseudofunctor) hU hU ≅
      𝟭 D[U] :=
    dmDerivedPullbackIdentityIso U hU
  let eComp2 : dmStackDerivedPullback (θinv.vcomp θ) hU hU ≅
      dmStackDerivedPullback θ hU hU ⋙ dmStackDerivedPullback θinv hU hU :=
    dmDerivedPullbackCompIso (f := θ) (g := θinv) hU hU hU
  let e2a : dmStackDerivedPullback (θinv.vcomp θ) hU hU ≅
      dmStackDerivedPullback (Pseudofunctor.StrongTrans.id U.toSchPseudofunctor) hU hU :=
    dmEtaleDerivedTwoMorphism hU hU h2iso
  let e2b : dmStackDerivedPullback (Pseudofunctor.StrongTrans.id U.toSchPseudofunctor) hU hU ≅
      𝟭 D[U] :=
    dmDerivedPullbackIdentityIso U hU
  have hFG : L ⋙ Linv' ≅ 𝟭 D[U] := eComp2.symm ≪≫ e2a ≪≫ e2b
  have hGF : Linv' ⋙ L ≅ 𝟭 D[U] := eComp1.symm ≪≫ e1a ≪≫ e1b
  exact ⟨θinv, ⟨hFG⟩, ⟨hGF⟩⟩


end HodgeAtoms.Stack

