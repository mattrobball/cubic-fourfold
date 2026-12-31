module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import Mathlib.RingTheory.IsTensorProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.qcoh_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.quasicoherent_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.Quasicoherence
import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorFree
import StacksFrontier.AlgebraicGeometry.TwistBaseChange.DegreewiseIso
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped AlgebraicGeometry IsMulCommutative

namespace HodgeAtoms.Stack

universe u

/-- Restriction of a quasi-coherent module between affine étale objects is scalar extension. -/
@[blueprint "etale_affine_sections_base_change"]
theorem etaleAffineSectionsBaseChange
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {H : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hH : H.IsQuasicoherent)
    {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (hV : IsAffineEtaleObject V) (hW : IsAffineEtaleObject W) (f : W ⟶ V) :
    let O := (structureSheafCommRing X.toSchPseudofunctor).obj
    letI : Algebra (O.obj (op V)) (O.obj (op W)) := (O.map f.op).hom.toAlgebra
    letI : Module (O.obj (op V)) (H.val.obj (op W)) := Module.compHom _ (O.map f.op).hom
    ∀ [IsScalarTower (O.obj (op V)) (O.obj (op W)) (H.val.obj (op W))],
      IsBaseChange (O.obj (op W))
        (show H.val.obj (op V) →ₗ[O.obj (op V)] H.val.obj (op W) from
          (H.val.map f.op).hom) := by
  intro Ocomm instTower
  -- Transport `H` along the comparison iso to a module over the ring-valued structure sheaf.
  let γ := structureSheafComparison X
  let F0 : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars γ.inv).obj H
  have hF0 : F0.IsQuasicoherent := by
    have h1 : ((SheafOfModules.restrictScalars γ.hom).obj F0).IsQuasicoherent := by
      obtain ⟨⟨q⟩⟩ := hH
      exact (q.ofIsIso ((sheafRestrictEquiv γ).counitIso.app H).inv).isQuasicoherent
    exact (quasicoherent_restrict_of_isIso X hX (M := F0)).2 h1
  -- Restrict to the slice over `V`.
  let F : SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over V) := F0.over V
  have hF : F.IsQuasicoherent := sliceRestriction_isQuasicoherent F0 hF0 V
  have hPresF : Nonempty F.Presentation :=
    affineSlice_qcoh_presentation X hX V hV F hF
  -- The slice objects `Y` (terminal over `V`) and `Z` (given by `f`), and `a : Z ⟶ Y`.
  let Y : Over V := Over.mk (𝟙 V)
  let Z : Over V := Over.mk f
  let a : Z ⟶ Y := Over.homMk f (Category.comp_id f)
  -- Commutativity of the section rings over `Y` and `Z`, via `γ`.
  have hcomm : ∀ T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      IsMulCommutative ((structureSheaf X.toSchPseudofunctor).obj.obj (op T)) := by
    intro T
    let i := (sheafToPresheaf _ _).mapIso γ
    let e : ((structureSheaf X.toSchPseudofunctor).obj.obj (op T)) ≃+*
        ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op T)) :=
      (i.app (op T)).symm.ringCatIsoToRingEquiv
    exact ⟨⟨fun a b => e.injective
      ((e.map_mul a b).trans ((mul_comm (e a) (e b)).trans (e.map_mul b a).symm))⟩⟩
  have hcommY : IsMulCommutative (((structureSheaf X.toSchPseudofunctor).over V).obj.obj (op Y)) :=
    hcomm V
  have hcommZ : IsMulCommutative (((structureSheaf X.toSchPseudofunctor).over V).obj.obj (op Z)) :=
    hcomm W
  haveI := hcommY
  haveI := hcommZ
  -- A presentation of `F.over Y`, by mapping the presentation of `F` along `overFunctor`.
  have hPresFY : Nonempty (F.over Y).Presentation := by
    obtain ⟨P⟩ := hPresF
    haveI := Stacks.SheafOfModules.overFunctor_preservesColimits.{u + 1, u + 1, u + 1, 0}
      ((structureSheaf X.toSchPseudofunctor).over V) Y
    exact ⟨P.map (SheafOfModules.overFunctor _ Y)
      (Stacks.Root.SheafOfModules.overFunctorUnitIso _ Y).symm⟩
  -- Algebra and module structures in the slice, as in the slice theorem statement.
  letI : Algebra (((structureSheaf X.toSchPseudofunctor).over V).obj.obj (op Y))
      (((structureSheaf X.toSchPseudofunctor).over V).obj.obj (op Z)) :=
    (((structureSheaf X.toSchPseudofunctor).over V).obj.map a.op).hom.toAlgebra
  letI : Module (((structureSheaf X.toSchPseudofunctor).over V).obj.obj (op Y))
      (F.val.obj (op Z)) :=
    Module.compHom _ (((structureSheaf X.toSchPseudofunctor).over V).obj.map a.op).hom
  -- Scalar tower in the slice.
  have htower : IsScalarTower (((structureSheaf X.toSchPseudofunctor).over V).obj.obj (op Y))
      (((structureSheaf X.toSchPseudofunctor).over V).obj.obj (op Z)) (F.val.obj (op Z)) :=
    ⟨fun x y z => mul_smul _ _ _⟩
  haveI := htower
  have hSlice := affineSlice_presentedSections_isBaseChange X.toSchPseudofunctor a hV hW F hPresFY
  -- Algebra and module structures for the goal rings, as in the goal statement.
  letI : Algebra (Ocomm.obj (op V)) (Ocomm.obj (op W)) := (Ocomm.map f.op).hom.toAlgebra
  letI : Module (Ocomm.obj (op V)) (H.val.obj (op W)) :=
    Module.compHom _ (Ocomm.map f.op).hom
  -- Transport back along `γ` at `V` and `W` to the commutative-ring sections.
  let i := (sheafToPresheaf _ _).mapIso γ
  let eR : (((structureSheaf X.toSchPseudofunctor).over V).obj.obj (op Y)) ≃+*
      (Ocomm.obj (op V)) := (i.app (op V)).symm.ringCatIsoToRingEquiv
  let eS : (((structureSheaf X.toSchPseudofunctor).over V).obj.obj (op Z)) ≃+*
      (Ocomm.obj (op W)) := (i.app (op W)).symm.ringCatIsoToRingEquiv
  have hRS : ∀ r : (((structureSheaf X.toSchPseudofunctor).over V).obj.obj (op Y)),
      algebraMap (Ocomm.obj (op V)) (Ocomm.obj (op W)) (eR r) =
        eS (algebraMap _ _ r) := by
    intro r
    have hcV : ∀ y, (i.hom.app (op V)).hom ((i.inv.app (op V)).hom y) = y := by
      intro y
      have hc : i.inv.app (op V) ≫ i.hom.app (op V) = 𝟙 _ := by
        rw [← NatTrans.comp_app, Iso.inv_hom_id]
        rfl
      have h := congrArg (fun g => g.hom y) hc
      simpa using h
    have hcW : ∀ y, (i.inv.app (op W)).hom ((i.hom.app (op W)).hom y) = y := by
      intro y
      have hc : i.hom.app (op W) ≫ i.inv.app (op W) = 𝟙 _ := by
        rw [← NatTrans.comp_app, Iso.hom_inv_id]
        rfl
      have h := congrArg (fun g => g.hom y) hc
      simpa using h
    have hnat := i.hom.naturality f.op
    have hx := congrArg (fun g => g.hom ((i.inv.app (op V)).hom r)) hnat
    simp only [RingCat.comp_apply] at hx
    have hx' : (i.hom.app (op W)).hom
        (((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.map f.op).hom
          ((i.inv.app (op V)).hom r)) =
        ((structureSheaf X.toSchPseudofunctor).obj.map f.op).hom r :=
      hx.trans (congrArg
        (ConcreteCategory.hom (((sheafToPresheaf _ _).obj
          (structureSheaf X.toSchPseudofunctor)).map f.op)) (hcV r))
    calc algebraMap (Ocomm.obj (op V)) (Ocomm.obj (op W)) (eR r)
        = (i.inv.app (op W)).hom ((i.hom.app (op W)).hom
            (((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.map f.op).hom
              (eR r))) := (hcW _).symm
      _ = eS (((structureSheaf X.toSchPseudofunctor).obj.map f.op).hom r) :=
          congrArg (fun x => (i.inv.app (op W)).hom x) hx'
      _ = eS (algebraMap _ _ r) := rfl
  let eM : (F.val.obj (op Y)) ≃+ (H.val.obj (op V)) := AddEquiv.refl _
  let eN : (F.val.obj (op Z)) ≃+ (H.val.obj (op W)) := AddEquiv.refl _
  have heM : ∀ (r : (((structureSheaf X.toSchPseudofunctor).over V).obj.obj (op Y)))
      (m : F.val.obj (op Y)), eM (r • m) = eR r • eM m := fun r m => rfl
  have heN : ∀ (s : (((structureSheaf X.toSchPseudofunctor).over V).obj.obj (op Z)))
      (n : F.val.obj (op Z)), eN (s • n) = eS s • eN n := fun s n => rfl
  have hff : ∀ m : F.val.obj (op Y),
      (H.val.map f.op).hom (eM m) = eN ((F.val.map a.op).hom m) := fun m => rfl
  exact Stacks.AlgebraicGeometry.TwistBaseChange.isBaseChange_of_ringEquiv eR eS hRS
    eM heM eN heN hff hSlice

end HodgeAtoms.Stack
