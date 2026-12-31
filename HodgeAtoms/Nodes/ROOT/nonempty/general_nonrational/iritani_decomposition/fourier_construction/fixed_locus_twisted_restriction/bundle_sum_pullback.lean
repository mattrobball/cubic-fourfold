module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.index_stabilize
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_alt_clopen_chern
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans ZeroObject

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- The small etale realization of a pulled-back zero bundle is zero. -/
theorem bigJFixed_toEtale_pullback_zero_isZero {W' Z' : StackInGroupoids.{0}} (f : W' ⟶ Z') :
    IsZero (stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_zero Z'))) := by
  have hzcar0 : ∀ {Z' : StackInGroupoids.{0}} {F : StackFiniteLocallyFreeModule Z'},
      F = stackFiniteLocallyFree_zero Z' → IsZero F.carrier := by
    intro Z' F rfl
    obtain ⟨e⟩ := stackFiniteLocallyFree_zero_carrierIso_limit Z'
    refine IsZero.of_iso ?_ e
    rw [IsZero.iff_id_eq_zero]
    apply limit.hom_ext
    intro j
    exact isEmptyElim j
  apply stackFiniteLocallyFree_toEtale_isZero_of_carrier_isZero
  haveI : (PresheafOfModules.pushforward₀ (Pseudofunctor.CoGrothendieck.map f) (TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf Z'.toSchPseudofunctor Z'.isGroupoid)).obj).PreservesZeroMorphisms :=
    ⟨fun X Y => by ext w x; rfl⟩
  have hval : IsZero ((stackFiniteLocallyFree_pullback f
      (stackFiniteLocallyFree_zero Z')).carrier.val) :=
    (PresheafOfModules.pushforward₀ (Pseudofunctor.CoGrothendieck.map f) _).map_isZero
      ((SheafOfModules.forget _).map_isZero (hzcar0 rfl))
  exact IsZero.of_iso (isZero_zero _)
    ((SheafOfModules.forget _).preimageIso
      (IsZero.iso hval ((SheafOfModules.forget _).map_isZero (isZero_zero _))))

/-- Pullback of a direct sum of finite locally free modules realizes on
the small etale site as the direct sum of the pullbacks. -/
theorem bigJFixed_pullback_biprod_toEtale_iso {W' Z' : StackInGroupoids.{0}} (f : W' ⟶ Z')
    (U V : StackFiniteLocallyFreeModule Z') :
    Nonempty (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_biprod U V)) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f U) ⊞
        stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f V)) := by
    obtain ⟨e1⟩ := toEtale_biprod_iso (stackFiniteLocallyFree_pullback f U)
      (stackFiniteLocallyFree_pullback f V)
    haveI : (SheafOfModules.forget
        (TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf W'.toSchPseudofunctor W'.isGroupoid))).FullyFaithful :=
      SheafOfModules.fullyFaithfulForget
        (TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf W'.toSchPseudofunctor W'.isGroupoid))
    haveI : (PresheafOfModules.pushforward₀
        (Pseudofunctor.CoGrothendieck.map f) (TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf Z'.toSchPseudofunctor Z'.isGroupoid)).obj).PreservesZeroMorphisms :=
      ⟨fun X Y => by ext w x; rfl⟩
    haveI : PreservesBinaryBiproducts (SheafOfModules.forget
        (TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf Z'.toSchPseudofunctor Z'.isGroupoid))) := by
      constructor
      intro X Y
      exact preservesBinaryBiproduct_of_preservesBinaryProduct
        (F := SheafOfModules.forget
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf Z'.toSchPseudofunctor Z'.isGroupoid)))
    haveI : PreservesBinaryBiproducts (SheafOfModules.forget
        (TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf W'.toSchPseudofunctor W'.isGroupoid))) := by
      constructor
      intro X Y
      exact preservesBinaryBiproduct_of_preservesBinaryProduct
        (F := SheafOfModules.forget
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf W'.toSchPseudofunctor W'.isGroupoid)))
    have ecar : (stackFiniteLocallyFree_pullback f
          (stackFiniteLocallyFree_biprod U V)).carrier ≅
        (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback f U)
          (stackFiniteLocallyFree_pullback f V)).carrier := by
      let L := PresheafOfModules.pushforward₀ (Pseudofunctor.CoGrothendieck.map f)
        (TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf Z'.toSchPseudofunctor Z'.isGroupoid)).obj
      let I := SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Z'.toSchPseudofunctor Z'.isGroupoid))
      let J := SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf W'.toSchPseudofunctor W'.isGroupoid))
      have : L.Additive := ⟨fun {M N} g h => by ext w x; rfl⟩
      have : PreservesBinaryBiproducts L := by
        constructor
        intro M N
        exact preservesBinaryBiproduct_of_preservesBinaryProduct (F := L)
      let U' := stackFiniteLocallyFree_pullback f U
      let V' := stackFiniteLocallyFree_pullback f V
      apply J.preimageIso
      exact L.mapIso (I.mapIso (biprodCarrierIso U V) ≪≫ I.mapBiprod U.carrier V.carrier) ≪≫
        L.mapBiprod (I.obj U.carrier) (I.obj V.carrier) ≪≫
        (J.mapBiprod U'.carrier V'.carrier).symm ≪≫
        (J.mapIso (biprodCarrierIso U' V')).symm
    exact ⟨Iso.mk (stackFiniteLocallyFree_toEtaleMap ecar.hom)
      (stackFiniteLocallyFree_toEtaleMap ecar.inv)
      (by rw [← stackFiniteLocallyFree_toEtaleMap_comp, ecar.hom_inv_id,
        stackFiniteLocallyFree_toEtaleMap_id])
      (by rw [← stackFiniteLocallyFree_toEtaleMap_comp, ecar.inv_hom_id,
        stackFiniteLocallyFree_toEtaleMap_id]) ≪≫ e1⟩

/-- The foldr direct sum of pulled-back bundles realizes on the small
etale site as the foldr direct sum of the realizations. -/
theorem bigJFixed_fold_toEtale {W' Z' : StackInGroupoids.{0}} (f : W' ⟶ Z')
    {Idx : Type} (W : Idx → StackFiniteLocallyFreeModule Z') (Lb : List Idx) :
    Nonempty (((Lb.map (fun b => stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback f (W b)))).foldr (fun X Y => X ⊞ Y) 0) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f
        ((Lb.map W).foldr stackFiniteLocallyFree_biprod
          (stackFiniteLocallyFree_zero _)))) := by
    induction Lb with
    | nil => exact ⟨IsZero.iso (isZero_zero _) (bigJFixed_toEtale_pullback_zero_isZero f)⟩
    | cons b Lb ih =>
      obtain ⟨e⟩ := ih
      obtain ⟨ePB⟩ := bigJFixed_pullback_biprod_toEtale_iso f (W b) ((Lb.map W).foldr stackFiniteLocallyFree_biprod
        (stackFiniteLocallyFree_zero _))
      exact ⟨biprod.mapIso (Iso.refl _) e ≪≫ ePB.symm⟩

end HodgeAtoms
