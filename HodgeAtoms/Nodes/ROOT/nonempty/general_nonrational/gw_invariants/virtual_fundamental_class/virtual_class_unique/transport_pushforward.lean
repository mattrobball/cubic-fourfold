module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.quasi_inverse
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Equivalence

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

set_option backward.isDefEq.respectTransparency false

local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

/-- For a fibrewise equivalence `θ : U → U` of Deligne–Mumford stacks with an invertible
2-cell `θ ≫ π ≅ π`, derived pushforward along `π` after derived pullback along `θ` is naturally
isomorphic to derived pushforward along `π`. -/
@[blueprint "HodgeAtoms.Stack.directImage_derivedPullback_of_fiberwiseEquiv"]
def directImage_derivedPullback_of_fiberwiseEquiv
    {U M : StackInGroupoids.{u}}
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (π : StackInGroupoids.Hom U M)
    (θ : StackInGroupoids.Hom U U)
    (hθ : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (θ.app T).toFunctor.IsEquivalence)
    (hcell : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := M.toSchPseudofunctor))
      (θ.vcomp π) π)) :
    dmStackDerivedPullback θ hU hU ⋙
      unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU) ≅
    unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU) := by
  let L : D[U] ⥤ D[U] := dmStackDerivedPullback θ hU hU
  let Lπ : D[M] ⥤ D[U] := dmStackDerivedPullback π hM hU
  let φθ := inducedEtaleRingedToposMorphism θ hU hU
  let Rθ : D[U] ⥤ D[U] := unboundedTotalDirectImage φθ
  let φπ := inducedEtaleRingedToposMorphism π hM hU
  let Rπ : D[U] ⥤ D[M] := unboundedTotalDirectImage φπ
  haveI hpw : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (θ.app a).toFunctor.IsEquivalence := hθ
  have hLeq : L.IsEquivalence := by
    let E := θ.equivalenceOfIsEquivalence
    let θinv : StackInGroupoids.Hom U U := E.inv
    let h1iso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := U.toSchPseudofunctor) (G := U.toSchPseudofunctor))
        (θ.vcomp θinv) (Pseudofunctor.StrongTrans.id U.toSchPseudofunctor) := E.unit.symm
    let h2iso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := U.toSchPseudofunctor) (G := U.toSchPseudofunctor))
        (θinv.vcomp θ) (Pseudofunctor.StrongTrans.id U.toSchPseudofunctor) := E.counit
    let Linv' : D[U] ⥤ D[U] := dmStackDerivedPullback θinv hU hU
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
    exact Functor.IsEquivalence.mk' Linv' hFG.symm hGF
  let adjθ : L ⊣ Rθ :=
    (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction
      (structureSheafCommRing U.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) φθ).derivedAdj
  let adjπ : Lπ ⊣ Rπ :=
    (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) φπ).derivedAdj
  haveI : IsIso adjθ.unit := inferInstance
  let unitIsoθ : (𝟭 D[U]) ≅ L ⋙ Rθ := asIso adjθ.unit
  let hcellIso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := M.toSchPseudofunctor))
      (θ.vcomp π) π := Classical.choice hcell
  let eCell : dmStackDerivedPullback (θ.vcomp π) hM hU ≅ Lπ :=
    dmEtaleDerivedTwoMorphism hM hU hcellIso
  let eCompπ : dmStackDerivedPullback (θ.vcomp π) hM hU ≅ Lπ ⋙ L :=
    dmDerivedPullbackCompIso (f := π) (g := θ) hM hU hU
  let eL : Lπ ≅ Lπ ⋙ L := eCell.symm ≪≫ eCompπ
  let adjComp : (Lπ ⋙ L) ⊣ (Rθ ⋙ Rπ) := adjπ.comp adjθ
  let adj2 : Lπ ⊣ (Rθ ⋙ Rπ) := adjComp.ofNatIsoLeft eL.symm
  let adjRπ : Rπ ≅ Rθ ⋙ Rπ :=
    CategoryTheory.Adjunction.rightAdjointUniq adjπ adj2
  change L ⋙ Rπ ≅ Rπ
  exact (Functor.isoWhiskerLeft L adjRπ) ≪≫
    (Functor.associator L Rθ Rπ).symm ≪≫
    (Functor.isoWhiskerRight unitIsoθ Rπ).symm ≪≫
    Functor.leftUnitor Rπ

end HodgeAtoms.Stack
