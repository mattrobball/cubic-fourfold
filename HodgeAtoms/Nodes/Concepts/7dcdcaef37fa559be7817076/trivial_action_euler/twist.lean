module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homogeneous_operation
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_public.stackActionQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.class
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.stage
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_cap_commutes_character
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_f_twist_top_chern_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_f_twist_pull_comparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_operation_rank_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.identity.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_chern_pullback
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.biprod
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.cap_algebra.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "S" => Spec (CommRingCat.of k)
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- Pulling back a realization of `F_et ⊗ L` along a morphism of Deligne-Mumford stacks
realizes the tensor product of the pulled-back module with the pulled-back line bundle. -/
theorem twistTopChernPullComparison' {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : X.X ⟶ Y.X)
    (F E : StackFiniteLocallyFreeModule Y.X) (rr : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = rr)
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = rr)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (e : stackFiniteLocallyFree_toEtale E ≅
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv).obj
        (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing Y.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison Y.X).hom).obj (stackFiniteLocallyFree_toEtale F))
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison Y.X).hom).obj L))) :
    Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g E) ≅
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj
        (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing X.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison X.X).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F)))
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison X.X).hom).obj
            (rationalSectionPullbackTarget g hX.1 hY.1 L)))) :=
  twistTopChernPullComparison hX hY g F E rr hF hE L e

private theorem toEtaleMap_carrierIso {Y : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Y} (e : M₀.carrier ≅ M₁.carrier) :
    stackFiniteLocallyFree_toEtaleMap e.hom ≫ stackFiniteLocallyFree_toEtaleMap e.inv =
      𝟙 (stackFiniteLocallyFree_toEtale M₀) ∧
    stackFiniteLocallyFree_toEtaleMap e.inv ≫ stackFiniteLocallyFree_toEtaleMap e.hom =
      𝟙 (stackFiniteLocallyFree_toEtale M₁) := by
  constructor
  · rw [← stackFiniteLocallyFree_toEtaleMap_comp, e.hom_inv_id,
      stackFiniteLocallyFree_toEtaleMap_id]
  · rw [← stackFiniteLocallyFree_toEtaleMap_comp, e.inv_hom_id,
      stackFiniteLocallyFree_toEtaleMap_id]

/-- Pulling back a tensor product of Cartesian finite locally free modules along a morphism of
stacks in groupoids is isomorphic, as a Cartesian module, to the tensor product of the
pulled-back modules. -/
private theorem pullback_tensor_carrierIso {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X)
    (F M : StackFiniteLocallyFreeModule X) :
    Nonempty ((stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_tensor F M)).carrier ≅
      (stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback g F)
        (stackFiniteLocallyFree_pullback g M)).carrier) := by
  refine ⟨?_⟩
  have hmap : ∀ {y' y : X'.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y)
      (s : (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_tensor F M)).carrier.val.obj
        (op y)),
      (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_tensor F M)).carrier.val.map
          f.op s =
        (stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback g F)
          (stackFiniteLocallyFree_pullback g M)).carrier.val.map f.op s := by
    intro y' y f s
    change (stackFiniteLocallyFree_restrictOfTrans
        (fun z => F.pullback z ⊗ M.pullback z)
        (fun {z' z} h =>
          letI : (F.pullback z).obj.IsQuasicoherent :=
            letI : (F.pullback z).obj.IsLocallyFree := (F.pullback z).property.1
            inferInstance
          let pbTensor :
              (FiniteLocallyFreeSheaf.pullback h.base).obj (F.pullback z ⊗ M.pullback z) ≅
                (FiniteLocallyFreeSheaf.pullback h.base).obj (F.pullback z) ⊗
                  (FiniteLocallyFreeSheaf.pullback h.base).obj (M.pullback z) :=
            ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree z'.base)
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj h.base
                  (F.pullback z ⊗ M.pullback z)) ≪≫
                (Scheme.Modules.pullback h.base).mapIso
                  (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree z.base).ι
                    (F.pullback z) (M.pullback z)).symm ≪≫
                asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h.base)
                  (F.pullback z).obj (M.pullback z).obj) ≪≫
                MonoidalCategory.tensorIso
                  (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj h.base (F.pullback z)).symm)
                  (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj h.base (M.pullback z)).symm) ≪≫
                Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree z'.base).ι
                  ((FiniteLocallyFreeSheaf.pullback h.base).obj (F.pullback z))
                  ((FiniteLocallyFreeSheaf.pullback h.base).obj (M.pullback z)))
          pbTensor ≪≫
            MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans F h)
              (stackFiniteLocallyFree_trans M h))
        ((Pseudofunctor.CoGrothendieck.map g).map f)) s =
      (stackFiniteLocallyFree_restrictOfTrans
        (fun z => (stackFiniteLocallyFree_pullback g F).pullback z ⊗
          (stackFiniteLocallyFree_pullback g M).pullback z)
        (fun {z' z} h =>
          letI : ((stackFiniteLocallyFree_pullback g F).pullback z).obj.IsQuasicoherent :=
            letI : ((stackFiniteLocallyFree_pullback g F).pullback z).obj.IsLocallyFree :=
              ((stackFiniteLocallyFree_pullback g F).pullback z).property.1
            inferInstance
          let pbTensor :
              (FiniteLocallyFreeSheaf.pullback h.base).obj
                  ((stackFiniteLocallyFree_pullback g F).pullback z ⊗
                    (stackFiniteLocallyFree_pullback g M).pullback z) ≅
                (FiniteLocallyFreeSheaf.pullback h.base).obj
                    ((stackFiniteLocallyFree_pullback g F).pullback z) ⊗
                  (FiniteLocallyFreeSheaf.pullback h.base).obj
                    ((stackFiniteLocallyFree_pullback g M).pullback z) :=
            ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree z'.base)
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj h.base
                  ((stackFiniteLocallyFree_pullback g F).pullback z ⊗
                    (stackFiniteLocallyFree_pullback g M).pullback z)) ≪≫
                (Scheme.Modules.pullback h.base).mapIso
                  (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree z.base).ι
                    ((stackFiniteLocallyFree_pullback g F).pullback z)
                    ((stackFiniteLocallyFree_pullback g M).pullback z)).symm ≪≫
                asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h.base)
                  ((stackFiniteLocallyFree_pullback g F).pullback z).obj
                  ((stackFiniteLocallyFree_pullback g M).pullback z).obj) ≪≫
                MonoidalCategory.tensorIso
                  (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj h.base
                    ((stackFiniteLocallyFree_pullback g F).pullback z)).symm)
                  (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj h.base
                    ((stackFiniteLocallyFree_pullback g M).pullback z)).symm) ≪≫
                Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree z'.base).ι
                  ((FiniteLocallyFreeSheaf.pullback h.base).obj
                    ((stackFiniteLocallyFree_pullback g F).pullback z))
                  ((FiniteLocallyFreeSheaf.pullback h.base).obj
                    ((stackFiniteLocallyFree_pullback g M).pullback z)))
          pbTensor ≪≫
            MonoidalCategory.tensorIso
              (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g F) h)
              (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g M) h))
        f) s
    dsimp only [stackFiniteLocallyFree_restrictOfTrans]
    simp only [stackFiniteLocallyFree_trans_pullback]
    rfl
  have hpres :
      (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_tensor F M)).carrier.val ≅
        (stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback g F)
          (stackFiniteLocallyFree_pullback g M)).carrier.val :=
    PresheafOfModules.isoMk (fun _ => Iso.refl _) (fun {X₁ X₂} φ => by
      apply ModuleCat.hom_ext
      ext s
      simp only [CategoryTheory.comp_apply, Iso.refl_hom]
      exact hmap φ.unop s)
  exact
    { hom := ⟨hpres.hom⟩
      inv := ⟨hpres.inv⟩
      hom_inv_id := SheafOfModules.hom_ext hpres.hom_inv_id
      inv_hom_id := SheafOfModules.hom_ext hpres.inv_hom_id }

/-- Pulling back a tensor product of Cartesian finite locally free modules along a morphism of
stacks in groupoids is isomorphic, on the small étale site, to the tensor product of the
pulled-back modules. -/
theorem stackFiniteLocallyFree_pullback_tensor_toEtale_iso' {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X)
    (F M : StackFiniteLocallyFreeModule X) :
    Nonempty (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_tensor F M)) ≅
      stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback g F)
          (stackFiniteLocallyFree_pullback g M))) := by
  obtain ⟨hc⟩ := pullback_tensor_carrierIso g F M
  exact ⟨stackFiniteLocallyFree_toEtaleMap hc.hom,
    stackFiniteLocallyFree_toEtaleMap hc.inv,
    (toEtaleMap_carrierIso hc).1, (toEtaleMap_carrierIso hc).2⟩

/-- The top Chern operation of a tensor product `F ⊗ L` of a constant-rank module `F` with a
line bundle on a mixed quotient is the twist formula. -/
private theorem chernOperationsDMStacks_twist_top {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsSeparatedDMFiniteType Y)
    (F E : StackFiniteLocallyFreeModule Y.X) (rr : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = rr)
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = rr)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (e : stackFiniteLocallyFree_toEtale E ≅
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv).obj
        (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing Y.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison Y.X).hom).obj (stackFiniteLocallyFree_toEtale F))
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison Y.X).hom).obj L)))
    (m : ℤ) (z : rationalChowGroup Y.X m) :
    chernOperationsDMStacks Y hY E rr hE rr m z =
      ∑ i : Fin (rr + 1),
        cast (congrArg (rationalChowGroup Y.X)
          (by have hi := i.isLt; omega : m - (i.val : ℤ) - ((rr - i.val : ℕ) : ℤ) = m - (rr : ℤ)))
          (firstChernChowOperationIter Y hY L (rr - i.val) (m - (i.val : ℤ))
            (chernOperationsDMStacks Y hY F rr hF i.val m z)) :=
  (chernOperationsPart3FTwistTopChernFormula (K := K) Y hY F rr hF L).2 E hE ⟨e⟩ m z

/-- Two composites `q₁` and `q₂ ≫ q₃` of quotient morphisms that are isomorphic induce
isomorphic pullbacks of a bundle on the target quotient. -/
theorem pullback_carrier_iso_of_quotientMap_comp
    (Z X X' : AffineEquivariantDMStack k r)
    (q₁ : (stackActionQuotient Tgrp Z.stack Z.action).X.toSchPseudofunctor ⟶
      (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor)
    (q₂ : (stackActionQuotient Tgrp Z.stack Z.action).X.toSchPseudofunctor ⟶
      (stackActionQuotient Tgrp X'.stack X'.action).X.toSchPseudofunctor)
    (q₃ : (stackActionQuotient Tgrp X'.stack X'.action).X.toSchPseudofunctor ⟶
      (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor)
    (e : @Iso _ Pseudofunctor.StrongTrans.homCategory (q₂ ≫ q₃) q₁)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) :
    Nonempty ((stackFiniteLocallyFree_pullback q₁ E).carrier ≅
      (stackFiniteLocallyFree_pullback (q₂ ≫ q₃) E).carrier) := by
  obtain ⟨e2⟩ := pullback_carrier_iso_of_modification e.symm E
  exact ⟨e2.symm⟩

/-- Cap of a homogeneous equivariant class with the `s`-th equivariant Chern class of `N`,
computed at any good pair stable for `v` and `v - s`. -/
private theorem equivariantOpCap_chernClass_lof' (F : AffineEquivariantDMStack k r)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X) (s : ℕ)
    (v : ℤ) (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension)
    (ha : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (hM : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget Tgrp F.stack F.action)))
    (hr : ∀ (x : (a.mixed (stackActionQuotientForget Tgrp F.stack
        F.action)).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback (a.toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N).pullback x).rank t = s)
    (hdeg : v + a.pair.dimension - r - (s : ℤ) = v - (s : ℤ) + a.pair.dimension - r)
    (y : EquivariantChowGroup F v) :
    equivariantOpCap F ⟨(equivariantChowChernClass F N s).val,
        equivariantOperationalChowClass_mem_ring F (s : ℤ) (equivariantChowChernClass F N s)⟩
        (inc[F, v] y) =
      inc[F, v - (s : ℤ)] ((equivariantChowEval F (v - (s : ℤ)) hF
          ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩).symm
        (rationalChowReindex (X := (a.mixed (stackActionQuotientForget Tgrp F.stack F.action)).X)
          hdeg (chernOperationsDMStacks _ hM (stackFiniteLocallyFree_pullback (a.toQuotient
            (stackActionQuotientForget Tgrp F.stack F.action)).left N) s hr s
              (v + a.pair.dimension - (r : ℤ)) (equivariantChowEval F v hF a y)))) := by
  have hspec := Classical.choose_spec (equivariantChernOperations_compatible (K := k))
  have hOrd := hspec.1 _ hM (stackFiniteLocallyFree_pullback (a.toQuotient
      (stackActionQuotientForget Tgrp F.stack F.action)).left N) s (v + a.pair.dimension - (r : ℤ))
      s hr
  have hcap : equivariantOpCap F ⟨(equivariantChowChernClass F N s).val,
        equivariantOperationalChowClass_mem_ring F (s : ℤ) (equivariantChowChernClass F N s)⟩
        (inc[F, v] y) = (equivariantChowChernClass F N s).val
          (EquivariantChowTest.mk F (𝟙 F.action.action)) (inc[F, v] y) := rfl
  have hEval := Classical.choose_spec (equivariantChowChernClass_exists F N s)
    (EquivariantChowTest.mk F (𝟙 F.action.action)) v hF a ha y
  refine hcap.trans ((congrArg (fun c => c.val (EquivariantChowTest.mk F (𝟙 F.action.action))
    (inc[F, v] y)) (equivariantChowChernClass_eq_choose F N s)).trans (hEval.trans ?_))
  refine congrArg (inc[F, v - (s : ℤ)]) (congrArg (equivariantChowEval F (v - (s : ℤ)) hF
    ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩).symm
    (congrArg (rationalChowReindex (X := (a.mixed
      (stackActionQuotientForget Tgrp F.stack F.action)).X) hdeg) ?_))
  obtain ⟨σ⟩ := stackActionQuotientMap_id_iso Tgrp F.stack F.action
  obtain ⟨e⟩ := pullback_carrier_iso_of_modification
    ((Bicategory.whiskerLeftIso (show (a.mixed (stackActionQuotientForget Tgrp F.stack
        F.action)).X.toSchPseudofunctor ⟶
        (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor from (a.toQuotient
          (stackActionQuotientForget Tgrp F.stack F.action)).left) σ) ≪≫
      Bicategory.rightUnitor _).symm N
  exact (LinearMap.congr_fun (hspec.2.2.2.2 _ hM _ _ s (v + a.pair.dimension - (r : ℤ)) ⟨e⟩) _).trans
    (LinearMap.congr_fun hOrd _)

/-- Cap after localization is additive over a finite sum of operational classes. -/
private theorem localizedEquivariantChowCap_finset_sum {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {J : Type*} (s : Finset J)
    (f : J → equivariantOperationalChowRing X) :
    localizedEquivariantChowCap X (∑ i ∈ s, f i) =
      ∑ i ∈ s, localizedEquivariantChowCap X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact localizedEquivariantChowCap_zero X
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, localizedEquivariantChowCap_add, ih]

/-- Cap after localization is multiplicative in powers of an operational class. -/
private theorem localizedEquivariantChowCap_pow {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) (a : equivariantOperationalChowRing X) (n : ℕ) :
    localizedEquivariantChowCap X (a ^ n) = (localizedEquivariantChowCap X a) ^ n := by
  induction n with
  | zero =>
      rw [pow_zero, pow_zero]
      exact localizedEquivariantChowCap_one X
  | succ n ih =>
      rw [pow_succ, pow_succ, localizedEquivariantChowCap_mul, ih]

end HodgeAtoms.Stack
