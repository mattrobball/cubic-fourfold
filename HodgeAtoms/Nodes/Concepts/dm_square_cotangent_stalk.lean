module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import StacksFrontier.Cotangent.BaseChangeQuasiIso
public import StacksFrontier.Cotangent.Triangle.DisplayMorphisms
import HodgeAtoms.Nodes.Concepts.dm_square_stalk_weakly_etale
import HodgeAtoms.Nodes.Concepts.dm_inverse_image_stalk_flat
import HodgeAtoms.Nodes.Concepts.weakly_etale_tensor_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.fundamental_quasi_iso_of_flat_weakly_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- Let a 2-commutative square of Deligne–Mumford stacks, with sides `ρX : U → X`, `f : X → S`,
`ρV : U → V`, `v : V → S`, be étale over the 2-fibre product `X ×_S V`, with `v` flat, and let `p` be
the point of the small étale site of `U` at a geometric point at which the stalk of the structure map
of `ρX` is injective. Let `A` and `B` be the stalks at `p` of the inverse images on `U` of the
structure sheaves of `S` and `X`, and `A'` and `B'` those of the structure sheaves of `V` and `U`.
The composite `L_{B/A} ⊗ B' ⟶ L_{B'/A} ⟶ L_{B'/A'}` is a quasi-isomorphism. -/
@[blueprint "dm_square_cotangent_stalk"]
theorem dmSquare_cotangentStalk_quasiIso {X S V U : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S)
    (v : StackInGroupoids.Hom V S) (ρX : StackInGroupoids.Hom U X)
    (ρV : StackInGroupoids.Hom U V)
    (σ : Iso (C := (U.toSchPseudofunctor ⟶ S.toSchPseudofunctor)) (ρX ≫ f) (ρV ≫ v))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hV : IsDeligneMumford V)
    (hU : IsDeligneMumford U)
    (hσ : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f v ρX ρV σ))
    (hv : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) v)
    (δ₀ : Sheaf.RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism f hS hX).comp (inducedEtaleRingedToposMorphism ρX hX hU))
      ((inducedEtaleRingedToposMorphism v hS hV).comp (inducedEtaleRingedToposMorphism ρV hV hU)))
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology U.toSchPseudofunctor))
    (x : GeometricPoint U) (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    (hinj : Function.Injective ((p.presheafFiber (A := CommRingCat.{u + 1})).map
      (inducedEtaleRingedToposMorphism ρX hX hU).structureMap.hom).hom)
    {A B : Type (u + 1)} [CommRing A] [CommRing B]
    (εS : A ≃+* (p.presheafFiber (A := CommRingCat.{u + 1})).obj
      ((ringedInverseImage (inducedEtaleRingedToposMorphism ρX hX hU).geometric).obj
        ((ringedInverseImage (inducedEtaleRingedToposMorphism f hS hX).geometric).obj
          (structureSheafCommRing S.toSchPseudofunctor))).obj)
    (εX : B ≃+* (p.presheafFiber (A := CommRingCat.{u + 1})).obj
      ((ringedInverseImage (inducedEtaleRingedToposMorphism ρX hX hU).geometric).obj
        (structureSheafCommRing X.toSchPseudofunctor)).obj)
    {A' B' : Type (u + 1)} [CommRing A'] [CommRing B']
    (εV : A' ≃+* (p.presheafFiber (A := CommRingCat.{u + 1})).obj
      ((ringedInverseImage (inducedEtaleRingedToposMorphism ρV hV hU).geometric).obj
        (structureSheafCommRing V.toSchPseudofunctor)).obj)
    (εU : B' ≃+* (p.presheafFiber (A := CommRingCat.{u + 1})).obj
      (structureSheafCommRing U.toSchPseudofunctor).obj)
    [Algebra A B] [Algebra A A'] [Algebra A B'] [Algebra A' B'] [Algebra B B']
    [IsScalarTower A A' B'] [IsScalarTower A B B']
    (hAA' : ∀ a, εV (algebraMap A A' a) = ((p.presheafFiber (A := CommRingCat.{u + 1})).map
      (RingedToposMorphism.squareBaseRingMap (inducedEtaleRingedToposMorphism f hS hX)
        (inducedEtaleRingedToposMorphism ρV hV hU) (inducedEtaleRingedToposMorphism v hS hV)
        (inducedEtaleRingedToposMorphism ρX hX hU) δ₀).1.hom).hom (εS a))
    (hBB' : ∀ b, εU (algebraMap B B' b) = ((p.presheafFiber (A := CommRingCat.{u + 1})).map
      (inducedEtaleRingedToposMorphism ρX hX hU).structureMap.hom).hom (εX b))
    (hA'B' : ∀ a, εU (algebraMap A' B' a) = ((p.presheafFiber (A := CommRingCat.{u + 1})).map
      (inducedEtaleRingedToposMorphism ρV hV hU).structureMap.hom).hom (εV a)) :
    QuasiIso
      (Stacks.CommAlgCat.cotangentExtendScalarsComplexMap (A := A) (A' := A)
          (B := CommAlgCat.of A B) (B' := CommAlgCat.of A B') (IsScalarTower.toAlgHom A B B') ≫
        Stacks.CommAlgCat.cotangentComplexBaseRingMap A A' B') := by
  let base := RingedToposMorphism.squareBaseRingMap (inducedEtaleRingedToposMorphism f hS hX)
    (inducedEtaleRingedToposMorphism ρV hV hU) (inducedEtaleRingedToposMorphism v hS hV)
    (inducedEtaleRingedToposMorphism ρX hX hU) δ₀
  let δ := ((RingedToposMorphism.inverseImageCompositionComparison
      (inducedEtaleRingedToposMorphism f hS hX).geometric
      (inducedEtaleRingedToposMorphism ρX hX hU).geometric).symm ≪≫
    RingedToposMorphism.inverseImageTwoMorphismComparison δ₀.toGeometricIso ≪≫
    RingedToposMorphism.inverseImageCompositionComparison
      (inducedEtaleRingedToposMorphism v hS hV).geometric
      (inducedEtaleRingedToposMorphism ρV hV hU).geometric).app
        (structureSheafCommRing S.toSchPseudofunctor)
  have hbase : base.1 = δ.hom ≫
      (ringedInverseImage (inducedEtaleRingedToposMorphism ρV hV hU).geometric).map
        (inducedEtaleRingedToposMorphism v hS hV).structureMap := by
    refine (RingedToposMorphism.squareBaseRingMap_val _ _ _ _ δ₀).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm
  have hδ := hbase ▸ base.2
  have hWE := dmSquare_stalk_weaklyEtale f v ρX ρV σ hX hS hV hU hσ p x e δ hδ hinj
  have hfl := inverseImage_structureMap_stalk_flat v ρV hS hV hU hv p x e
  let P := p.sheafFiber (A := CommRingCat.{u + 1})
  let iX : Algebra (P.obj ((ringedInverseImage
      (inducedEtaleRingedToposMorphism ρX hX hU).geometric).obj
        ((ringedInverseImage (inducedEtaleRingedToposMorphism f hS hX).geometric).obj
          (structureSheafCommRing S.toSchPseudofunctor))))
      (P.obj ((ringedInverseImage (inducedEtaleRingedToposMorphism ρX hX hU).geometric).obj
        (structureSheafCommRing X.toSchPseudofunctor))) := (P.map
    ((ringedInverseImage (inducedEtaleRingedToposMorphism ρX hX hU).geometric).map
      (inducedEtaleRingedToposMorphism f hS hX).structureMap)).hom.toAlgebra
  let iV : Algebra (P.obj ((ringedInverseImage
      (inducedEtaleRingedToposMorphism ρX hX hU).geometric).obj
        ((ringedInverseImage (inducedEtaleRingedToposMorphism f hS hX).geometric).obj
          (structureSheafCommRing S.toSchPseudofunctor))))
      (P.obj ((ringedInverseImage (inducedEtaleRingedToposMorphism ρV hV hU).geometric).obj
        (structureSheafCommRing V.toSchPseudofunctor))) := (P.map (δ.hom ≫
    (ringedInverseImage (inducedEtaleRingedToposMorphism ρV hV hU).geometric).map
      (inducedEtaleRingedToposMorphism v hS hV).structureMap)).hom.toAlgebra
  have hbaseP : P.map base.1 = P.map (δ.hom ≫
      (ringedInverseImage (inducedEtaleRingedToposMorphism ρV hV hU).geometric).map
        (inducedEtaleRingedToposMorphism v hS hV).structureMap) := congrArg (fun h => P.map h) hbase
  have hsq : P.map ((ringedInverseImage (inducedEtaleRingedToposMorphism ρX hX hU).geometric).map
        (inducedEtaleRingedToposMorphism f hS hX).structureMap) ≫
      P.map (inducedEtaleRingedToposMorphism ρX hX hU).structureMap =
      P.map base.1 ≫ P.map (inducedEtaleRingedToposMorphism ρV hV hU).structureMap :=
    (P.map_comp _ _).symm.trans ((congrArg (fun h => P.map h) base.2).trans (P.map_comp _ _))
  have hB : ∀ a, εX (algebraMap A B a) = (P.map
      ((ringedInverseImage (inducedEtaleRingedToposMorphism ρX hX hU).geometric).map
        (inducedEtaleRingedToposMorphism f hS hX).structureMap)).hom (εS a) := by
    intro a
    refine hinj ((hBB' _).symm.trans ?_)
    rw [← IsScalarTower.algebraMap_apply A B B', IsScalarTower.algebraMap_apply A A' B', hA'B',
      hAA']
    exact (congrArg (fun h => h.hom (εS a)) hsq).symm
  have hflat : Module.Flat A A' := by
    have h : algebraMap A A' = (εV.symm.toRingHom.comp (P.map base.1).hom).comp εS.toRingHom :=
      RingHom.ext fun a => (εV.symm_apply_eq.mpr (hAA' a).symm).symm
    have hb : (P.map base.1).hom.Flat := by
      rw [hbaseP, P.map_comp, CommRingCat.hom_comp]
      exact (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (P.map δ.hom))).comp hfl
    rw [← RingHom.flat_algebraMap_iff, h]
    exact (RingHom.Flat.of_bijective εS.bijective).comp
      (hb.comp (RingHom.Flat.of_bijective εV.symm.bijective))
  let ψ : A' ⊗[A] B →+* B' := (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom A A' B')
    (IsScalarTower.toAlgHom A B B') (fun _ _ => Commute.all _ _)).toRingHom
  have h₁ : ∀ a, ψ (a ⊗ₜ[A] 1) = algebraMap A' B' a := fun a => by simp [ψ]
  have h₂ : ∀ y, ψ (1 ⊗ₜ[A] y) = algebraMap B B' y := fun y => by simp [ψ]
  let εS' : A ≃+* P.obj ((ringedInverseImage
      (inducedEtaleRingedToposMorphism ρX hX hU).geometric).obj
        ((ringedInverseImage (inducedEtaleRingedToposMorphism f hS hX).geometric).obj
          (structureSheafCommRing S.toSchPseudofunctor))) := εS
  let εX' : B ≃+* P.obj ((ringedInverseImage
      (inducedEtaleRingedToposMorphism ρX hX hU).geometric).obj
        (structureSheafCommRing X.toSchPseudofunctor)) := εX
  let εV' : A' ≃+* P.obj ((ringedInverseImage
      (inducedEtaleRingedToposMorphism ρV hV hU).geometric).obj
        (structureSheafCommRing V.toSchPseudofunctor)) := εV
  let εU' : B' ≃+* P.obj (structureSheafCommRing U.toSchPseudofunctor) := εU
  have hW := weaklyEtale_tensor_transport (algebraMap B B') (algebraMap A' B') _ _ εS' εX' εV' εU'
    hBB' hA'B' hB (fun a => (hAA' a).trans (congrArg (fun h => h.hom (εS a)) hbaseP)) hWE ψ h₁ h₂
  exact quasiIso_fundamentalComplexMap_of_flat_weaklyEtale ψ hW h₁ h₂

end HodgeAtoms.Stack
