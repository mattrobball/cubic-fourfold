module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_lift_of_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism_comp
import StacksFrontier.AlgebraicGeometry.Quot.LinearEquationsRepresentableScheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_restriction_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_restriction_comparison_public.scalarSectionRestrictionIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_cone_action_restrict.restricted_action_lift_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_cone_action_restrict.restricted_action_pentagon_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_cone_action_restrict.restricted_fibre_action_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_cone_action_restrict.restricted_fibre_action_over

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

local notation "fibre(" W ", " T ")" => (W).toSchPseudofunctor.obj ⟨op T⟩

set_option backward.isDefEq.respectTransparency false in
/-- The zero section of a pointed contracting `A¹`-action on `Z` over `X` restricts to a
morphism `inc : Y → Z` containing it: the lifted zero section `z`, the comparison of
`z` followed by `inc` with the ambient zero section, and its over-`X`
comparison, whose component at every test point is the transport along
`πG = inclusion followed by π`, then the image under `π` of the inclusion comparison,
then the ambient zero section's over comparison. Here `πG` is the structure morphism
of `Y`, equal to `inc` followed by `π`. -/
private theorem restrictedZeroSectionLift_exists {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {Y : StackInGroupoids.{u}} (inc : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hinc : ∀ T : Scheme.{u}, (inc.app ⟨op T⟩).toFunctor.FullyFaithful)
    (A : PointedContractingA1Action X Z π p)
    (hZero : ∀ (T : Scheme.{u}) (x : fibre(X, T)),
      (inc.app ⟨op T⟩).toFunctor.essImage
        ((A.zeroSection.app ⟨op T⟩).toFunctor.obj x))
    (πG : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hπG : πG = inc.vcomp π) :
    ∃ z : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor,
    ∃ c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := X.toSchPseudofunctor) (G := Z.toSchPseudofunctor))
        (z.vcomp inc) A.zeroSection,
    ∃ o : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := X.toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (z.vcomp πG) (𝟙 X.toSchPseudofunctor),
    ∀ (T : Scheme.{u}) (x : fibre(X, T)),
      (o.hom.as.app ⟨op T⟩).toNatTrans.app x =
        eqToHom (congrArg
            (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
              ((z.app ⟨op T⟩).toFunctor.obj x)) hπG) ≫
          (π.app ⟨op T⟩).toFunctor.map ((c.hom.as.app ⟨op T⟩).toNatTrans.app x) ≫
          (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x := by
  have hπG' : πG = inc ≫ π := hπG
  obtain ⟨z, ⟨c⟩⟩ := HodgeAtoms.exists_strongTrans_lift_of_fullyFaithful.{u, u + 1, u, u + 1}
    A.zeroSection inc (fun T => hinc T.as.unop) (fun T x => hZero T.as.unop x)
  refine ⟨z, c, Bicategory.whiskerLeftIso z (eqToIso hπG') ≪≫
      (Bicategory.associator z inc π).symm ≪≫
      Bicategory.whiskerRightIso c π ≪≫ A.zeroSection_over, fun T x => ?_⟩
  have hδ : ((eqToIso hπG').hom.as.app ⟨op T⟩).toNatTrans.app
        ((z.app ⟨op T⟩).toFunctor.obj x) =
      eqToHom (congrArg
        (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
          ((z.app ⟨op T⟩).toFunctor.obj x)) hπG) := by
    simp
  simp only [Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_hom_app,
    Cat.associator_inv_app, Functor.comp_obj, Functor.comp_map,
    eqToHom_refl, Category.id_comp, Category.comp_id, hδ, Category.assoc]
  erw [Category.id_comp]


set_option backward.isDefEq.respectTransparency false in
/-- The fibre comparisons of a restricted action, on one test fibre at a time: given
an abstract restricted action `a` on `Y`, an abstract restricted zero section `zG`,
the inclusion comparison `c` for the scalar actions and the zero comparison `cz`,
there are unit, zero and multiplication comparisons for `a` on `Y` whose images under
the inclusion are exactly the morphisms prescribed by `respectUnit`, `respectZero`
and `respectAssoc` for the inclusion with `actMod` given by `c`, `zeroMod` by `cz`
and `overX` by `eqToIso hπG.symm`. Here `πG` is abstract with
`πG = inc.vcomp π`. No coherence (triangles, pentagon, restriction) is
asserted. -/
private theorem restrictedFibreActionIsos {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {Y : StackInGroupoids.{u}} (inc : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hinc : ∀ T : Scheme.{u}, (inc.app ⟨op T⟩).toFunctor.FullyFaithful)
    (A : PointedContractingA1Action X Z π p)
    (πG : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hπG : πG = inc.vcomp π)
    (a : actionDomain X Y πG p ⟶ Y.toSchPseudofunctor)
    (zG : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (cz : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := X.toSchPseudofunctor) (G := Z.toSchPseudofunctor))
        (zG.vcomp inc) A.zeroSection)
    (c : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor) ⋙
            (inc.app ⟨op T⟩).toFunctor ≅
          (inc.app ⟨op T⟩).toFunctor ⋙ A.m T s)) :
    ∃ unitIsoG : ∀ T : Scheme.{u}, 𝟭 (fibre(Y, T)) ≅
        scalarSectionOnTest πG p T 1 ⋙ (a.app ⟨op T⟩).toFunctor,
    ∃ zeroIsoG : ∀ T : Scheme.{u},
        scalarSectionOnTest πG p T 0 ⋙ (a.app ⟨op T⟩).toFunctor ≅
          (πG.app ⟨op T⟩).toFunctor ⋙ (zG.app ⟨op T⟩).toFunctor,
    ∃ assocIsoG : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        scalarSectionOnTest πG p T (s * t) ⋙ (a.app ⟨op T⟩).toFunctor ≅
          (scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor) ⋙
            (scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor),
      (∀ (T : Scheme.{u}) (z : fibre(Y, T)),
        (inc.app ⟨op T⟩).toFunctor.map ((unitIsoG T).hom.app z) ≫
            (c T 1).hom.app z =
          (A.unitIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z)) ∧
      (∀ (T : Scheme.{u}) (z : fibre(Y, T)),
        (inc.app ⟨op T⟩).toFunctor.map ((zeroIsoG T).hom.app z) ≫
            (cz.hom.as.app ⟨op T⟩).toNatTrans.app
              ((πG.app ⟨op T⟩).toFunctor.obj z) =
          (c T 0).hom.app z ≫
            (A.zeroIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
            (A.zeroSection.app ⟨op T⟩).toFunctor.map
              (((eqToIso hπG.symm).hom.as.app ⟨op T⟩).toNatTrans.app z)) ∧
      (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre(Y, T)),
        (c T (s * t)).hom.app z ≫
            (A.assocIso T s t).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) =
          (inc.app ⟨op T⟩).toFunctor.map ((assocIsoG T s t).hom.app z) ≫
            (c T s).hom.app
              ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z) ≫
            (A.m T s).map ((c T t).hom.app z)) := by
  have hlift : ∀ (T : Scheme.{u})
      {F H : fibre(Y, T) ⥤ fibre(Y, T)}
      {K : fibre(Y, T) ⥤ fibre(Z, T)}
      (L : F ⋙ (inc.app ⟨op T⟩).toFunctor ≅ K)
      (R : H ⋙ (inc.app ⟨op T⟩).toFunctor ≅ K),
      ∃ lift : F ≅ H, ∀ z : fibre(Y, T),
        (inc.app ⟨op T⟩).toFunctor.map (lift.hom.app z) ≫ R.hom.app z =
          L.hom.app z := by
    intro T F H K L R
    set W := (hinc T).whiskeringRight
      (fibre(Y, T)) with hW
    refine ⟨W.preimageIso (L ≪≫ R.symm), fun z => ?_⟩
    have h2 : (inc.app ⟨op T⟩).toFunctor.map
          ((W.preimageIso (L ≪≫ R.symm)).hom.app z) =
        (L ≪≫ R.symm).hom.app z := by
      rw [Functor.FullyFaithful.preimageIso_hom]
      exact congrArg (fun η => η.app z) (W.map_preimage (L ≪≫ R.symm).hom)
    have hid : R.inv.app z ≫ R.hom.app z = 𝟙 _ := by
      have h := congrArg (fun η => η.app z) R.inv_hom_id
      simpa using h
    rw [h2]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
    rw [hid, Category.comp_id]
  have hunit : ∀ T : Scheme.{u},
      ∃ lift : 𝟭 (fibre(Y, T)) ≅
          scalarSectionOnTest πG p T 1 ⋙ (a.app ⟨op T⟩).toFunctor,
        ∀ z : fibre(Y, T),
          (inc.app ⟨op T⟩).toFunctor.map (lift.hom.app z) ≫
              (c T 1).hom.app z =
            (A.unitIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) := by
    intro T
    obtain ⟨lift, hliftz⟩ := hlift T
      (F := 𝟭 (fibre(Y, T)))
      (H := scalarSectionOnTest πG p T 1 ⋙ (a.app ⟨op T⟩).toFunctor)
      (K := (inc.app ⟨op T⟩).toFunctor ⋙ A.m T 1)
      (Functor.isoWhiskerLeft (inc.app ⟨op T⟩).toFunctor (A.unitIso T))
      (c T 1)
    exact ⟨lift, fun z => by simpa using hliftz z⟩
  have hzero : ∀ T : Scheme.{u},
      ∃ lift : scalarSectionOnTest πG p T 0 ⋙ (a.app ⟨op T⟩).toFunctor ≅
          (πG.app ⟨op T⟩).toFunctor ⋙ (zG.app ⟨op T⟩).toFunctor,
        ∀ z : fibre(Y, T),
          (inc.app ⟨op T⟩).toFunctor.map (lift.hom.app z) ≫
              (cz.hom.as.app ⟨op T⟩).toNatTrans.app
                ((πG.app ⟨op T⟩).toFunctor.obj z) =
            (c T 0).hom.app z ≫
              (A.zeroIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
              (A.zeroSection.app ⟨op T⟩).toFunctor.map
                (((eqToIso hπG.symm).hom.as.app ⟨op T⟩).toNatTrans.app z) := by
    intro T
    let eCz : ((zG.vcomp inc).app ⟨op T⟩) ≅ (A.zeroSection.app ⟨op T⟩) :=
      { hom := cz.hom.as.app ⟨op T⟩
        inv := cz.inv.as.app ⟨op T⟩
        hom_inv_id := by
          have h := congrArg (fun η => η.as.app ⟨op T⟩) cz.hom_inv_id
          exact h
        inv_hom_id := by
          have h := congrArg (fun η => η.as.app ⟨op T⟩) cz.inv_hom_id
          exact h }
    let eOver : ((inc.vcomp π).app ⟨op T⟩) ≅ (πG.app ⟨op T⟩) :=
      { hom := (eqToIso hπG.symm).hom.as.app ⟨op T⟩
        inv := (eqToIso hπG.symm).inv.as.app ⟨op T⟩
        hom_inv_id := by
          have h := congrArg (fun η => η.as.app ⟨op T⟩)
            (eqToIso hπG.symm).hom_inv_id
          simpa using h
        inv_hom_id := by
          have h := congrArg (fun η => η.as.app ⟨op T⟩)
            (eqToIso hπG.symm).inv_hom_id
          simpa using h }
    obtain ⟨lift, hliftz⟩ := hlift T
      (F := scalarSectionOnTest πG p T 0 ⋙ (a.app ⟨op T⟩).toFunctor)
      (H := (πG.app ⟨op T⟩).toFunctor ⋙ (zG.app ⟨op T⟩).toFunctor)
      (K := (πG.app ⟨op T⟩).toFunctor ⋙ (A.zeroSection.app ⟨op T⟩).toFunctor)
      ((c T 0) ≪≫
        Functor.isoWhiskerLeft (inc.app ⟨op T⟩).toFunctor (A.zeroIso T) ≪≫
        Functor.isoWhiskerRight (Cat.Hom.toNatIso eOver)
          (A.zeroSection.app ⟨op T⟩).toFunctor)
      (Functor.isoWhiskerLeft (πG.app ⟨op T⟩).toFunctor (Cat.Hom.toNatIso eCz))
    refine ⟨lift, fun z => ?_⟩
    have h := hliftz z
    simp only [eCz, eOver, Cat.Hom.toNatIso_hom, Iso.trans_hom, NatTrans.comp_app,
      Functor.comp_map] at h
    exact h
  have hmul : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
      ∃ lift : scalarSectionOnTest πG p T (s * t) ⋙ (a.app ⟨op T⟩).toFunctor ≅
          (scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor) ⋙
            (scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor),
        ∀ z : fibre(Y, T),
          (c T (s * t)).hom.app z ≫
              (A.assocIso T s t).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) =
            (inc.app ⟨op T⟩).toFunctor.map (lift.hom.app z) ≫
              (c T s).hom.app
                ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z) ≫
              (A.m T s).map ((c T t).hom.app z) := by
    intro T s t
    obtain ⟨lift, hliftz⟩ := hlift T
      (F := scalarSectionOnTest πG p T (s * t) ⋙ (a.app ⟨op T⟩).toFunctor)
      (H := (scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor) ⋙
        (scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor))
      (K := (inc.app ⟨op T⟩).toFunctor ⋙ (A.m T t ⋙ A.m T s))
      ((c T (s * t)) ≪≫
        Functor.isoWhiskerLeft (inc.app ⟨op T⟩).toFunctor (A.assocIso T s t))
      (Functor.associator
          (scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor)
          (scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor)
          (inc.app ⟨op T⟩).toFunctor ≪≫
        Functor.isoWhiskerLeft
          (scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor) (c T s) ≪≫
        (Functor.associator
          (scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor)
          (inc.app ⟨op T⟩).toFunctor (A.m T s)).symm ≪≫
        Functor.isoWhiskerRight (c T t) (A.m T s) ≪≫
        Functor.associator (inc.app ⟨op T⟩).toFunctor (A.m T t) (A.m T s))
    refine ⟨lift, fun z => ?_⟩
    have h := (hliftz z).symm
    simpa using h
  choose unitIsoG hunitEq using hunit
  choose zeroIsoG hzeroEq using hzero
  choose assocIsoG hmulEq using hmul
  exact ⟨unitIsoG, zeroIsoG, assocIsoG, hunitEq, hzeroEq, hmulEq⟩


private theorem restrictedFibreAction_pentagon {Z : StackInGroupoids.{u}}
    {Y : StackInGroupoids.{u}} (inc : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hinc : ∀ T : Scheme.{u}, (inc.app ⟨op T⟩).toFunctor.FullyFaithful)
    (T : Scheme.{u})
    (M : Γ(T, ⊤) → fibre(Z, T) ⥤ fibre(Z, T))
    (assocA : ∀ s t : Γ(T, ⊤), M (s * t) ≅ M t ⋙ M s)
    (mG : Γ(T, ⊤) → fibre(Y, T) ⥤ fibre(Y, T))
    (c : ∀ s : Γ(T, ⊤), mG s ⋙ (inc.app ⟨op T⟩).toFunctor ≅
      (inc.app ⟨op T⟩).toFunctor ⋙ M s)
    (assocIsoG : ∀ s t : Γ(T, ⊤), mG (s * t) ≅ mG t ⋙ mG s)
    (hmulEq : ∀ (s t : Γ(T, ⊤)) (z : fibre(Y, T)),
      (c (s * t)).hom.app z ≫
          (assocA s t).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) =
        (inc.app ⟨op T⟩).toFunctor.map ((assocIsoG s t).hom.app z) ≫
          (c s).hom.app ((mG t).obj z) ≫ (M s).map ((c t).hom.app z))
    (hPentA : ∀ (r s t : Γ(T, ⊤)) (zZ : fibre(Z, T)),
      (assocA r (s * t)).hom.app zZ ≫ (M r).map ((assocA s t).hom.app zZ) =
        eqToHom (congrArg (fun q => (M q).obj zZ) (mul_assoc r s t).symm) ≫
          (assocA (r * s) t).hom.app zZ ≫
            (assocA r s).hom.app ((M t).obj zZ)) :
    ∀ (r s t : Γ(T, ⊤)) (z : fibre(Y, T)),
      (assocIsoG r (s * t)).hom.app z ≫ (mG r).map ((assocIsoG s t).hom.app z) =
        eqToHom (congrArg (fun q => (mG q).obj z) (mul_assoc r s t).symm) ≫
          (assocIsoG (r * s) t).hom.app z ≫
            (assocIsoG r s).hom.app ((mG t).obj z) := by
  exact actionFunctorPentagon_at (restrictedAction_pentagon_generic
    (inc.app ⟨op T⟩).toFunctor (hinc T)
    M assocA mG c assocIsoG hmulEq (actionFunctorPentagon_intro hPentA))



set_option backward.isDefEq.respectTransparency false in
private theorem restrictedScalarPullback_transport {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {Y : StackInGroupoids.{u}} (inc : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (A : PointedContractingA1Action X Z π p)
    (πG : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (a : actionDomain X Y πG p ⟶ Y.toSchPseudofunctor)
    (c : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor) ⋙
        (inc.app ⟨op T⟩).toFunctor ≅
        (inc.app ⟨op T⟩).toFunctor ⋙
          (scalarSectionOnTest π p T s ⋙ (A.action.app ⟨op T⟩).toFunctor)))
    (hnat : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (z : fibre(Y, T)),
      (c T' (f.appTop s)).hom.app
          ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z) ≫
        (scalarSectionOnTest π p T' (f.appTop s) ⋙
          (A.action.app ⟨op T'⟩).toFunctor).map
          ((inc.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
        scalarActionPullbackAt π p A.action f s (A.restrictSection f s)
          ((inc.app ⟨op T⟩).toFunctor.obj z) =
      ((inc.app ⟨op T'⟩).toFunctor).map
          (scalarActionPullbackAt πG p a f s
            (scalarSectionRestrictionIso X Y πG p f s) z) ≫
        ((inc.naturality f.op.toLoc).hom.toNatTrans.app
          ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
        (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map
          ((c T s).hom.app z))) :
    ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
      (b : Γ(T', ⊤)) (e : b = f.appTop s) (z : fibre(Y, T)),
      let u := (Y.toSchPseudofunctor.map f.op.toLoc).toFunctor
      let v := (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor
      let I := (inc.app ⟨op T⟩).toFunctor
      let I' := (inc.app ⟨op T'⟩).toFunctor
      let n := (inc.naturality f.op.toLoc).hom.toNatTrans
      let m := fun (T : Scheme.{u}) (q : Γ(T, ⊤)) =>
        scalarSectionOnTest πG p T q ⋙ (a.app ⟨op T⟩).toFunctor
      let M := fun (T : Scheme.{u}) (q : Γ(T, ⊤)) =>
        scalarSectionOnTest π p T q ⋙ (A.action.app ⟨op T⟩).toFunctor
      I'.map (eqToHom (congrArg (fun q => (m T' q).obj (u.obj z)) e) ≫
          scalarActionPullbackAt πG p a f s
            (scalarSectionRestrictionIso X Y πG p f s) z) ≫
        n.app ((m T s).obj z) ≫ v.map ((c T s).hom.app z) =
      (c T' b).hom.app (u.obj z) ≫ (M T' b).map (n.app z) ≫
        eqToHom (congrArg (fun q => (M T' q).obj (v.obj (I.obj z))) e) ≫
        scalarActionPullbackAt π p A.action f s (A.restrictSection f s) (I.obj z) := by
  intro T T' f s b e z
  cases e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (hnat f s z).symm

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedAction_unitRestriction {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {Y : StackInGroupoids.{u}} (inc : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hinc : ∀ T : Scheme.{u}, (inc.app ⟨op T⟩).toFunctor.FullyFaithful)
    (A : PointedContractingA1Action X Z π p)
    (πG : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (a : actionDomain X Y πG p ⟶ Y.toSchPseudofunctor)
    (c : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor) ⋙
        (inc.app ⟨op T⟩).toFunctor ≅
        (inc.app ⟨op T⟩).toFunctor ⋙
          (scalarSectionOnTest π p T s ⋙ (A.action.app ⟨op T⟩).toFunctor)))
    (unitG : ∀ T : Scheme.{u}, 𝟭 (fibre(Y, T)) ≅
      scalarSectionOnTest πG p T 1 ⋙ (a.app ⟨op T⟩).toFunctor)
    (hunit : ∀ (T : Scheme.{u}) (z : fibre(Y, T)),
      (inc.app ⟨op T⟩).toFunctor.map ((unitG T).hom.app z) ≫
        (c T 1).hom.app z =
          (A.unitIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z))
    (hnat : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (z : fibre(Y, T)),
      (c T' (f.appTop s)).hom.app
          ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z) ≫
        (scalarSectionOnTest π p T' (f.appTop s) ⋙
          (A.action.app ⟨op T'⟩).toFunctor).map
          ((inc.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
        scalarActionPullbackAt π p A.action f s (A.restrictSection f s)
          ((inc.app ⟨op T⟩).toFunctor.obj z) =
      ((inc.app ⟨op T'⟩).toFunctor).map
          (scalarActionPullbackAt πG p a f s
            (scalarSectionRestrictionIso X Y πG p f s) z) ≫
        ((inc.naturality f.op.toLoc).hom.toNatTrans.app
          ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
        (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map
          ((c T s).hom.app z))) :
    coherentUnitRestrict X Y πG p a unitG
      (scalarSectionRestrictionIso X Y πG p) := by
  intro T T' f z
  let u := (Y.toSchPseudofunctor.map f.op.toLoc).toFunctor
  let v := (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor
  let I := (inc.app ⟨op T⟩).toFunctor
  let I' := (inc.app ⟨op T'⟩).toFunctor
  let n : u ⋙ I' ⟶ I ⋙ v := (inc.naturality f.op.toLoc).hom.toNatTrans
  let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
    scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor
  let M := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
    scalarSectionOnTest π p T s ⋙ (A.action.app ⟨op T⟩).toFunctor
  have htrans : ∀ {s t : Γ(T', ⊤)} (e : s = t) (w : fibre(Y, T')),
      I'.map (eqToHom (congrArg (fun q => (m T' q).obj w) e)) ≫
          (c T' t).hom.app w =
        (c T' s).hom.app w ≫
          eqToHom (congrArg (fun q => (M T' q).obj (I'.obj w)) e) := by
    intro s t e w
    cases e
    simp only [eqToHom_refl, Category.comp_id]
    erw [I'.map_id, Category.id_comp]
  have htransNat : ∀ {s t : Γ(T', ⊤)} (e : s = t)
      {x y : fibre(Z, T')} (g : x ⟶ y),
      eqToHom (congrArg (fun q => (M T' q).obj x) e) ≫ (M T' t).map g =
        (M T' s).map g ≫ eqToHom (congrArg (fun q => (M T' q).obj y) e) := by
    intro s t e x y g
    cases e
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hnatI := n.naturality ((unitG T).hom.app z)
  have hnatC := hnat f 1 z
  have hamb := A.coherence.2.2.2.2.2.2.2.1 f (I.obj z)
  apply (hinc T').map_injective
  change I'.map ((unitG T').hom.app (u.obj z) ≫
      eqToHom (congrArg (fun q => (m T' q).obj (u.obj z))
        (map_one f.appTop.hom).symm) ≫
      scalarActionPullbackAt πG p a f 1
        (scalarSectionRestrictionIso X Y πG p f 1) z) =
    I'.map (u.map ((unitG T).hom.app z))
  haveI : IsIso (n.app ((m T 1).obj z)) := by infer_instance
  haveI : IsIso (v.map ((c T 1).hom.app z)) := by infer_instance
  apply (cancel_mono (n.app ((m T 1).obj z) ≫ v.map ((c T 1).hom.app z))).mp
  simp only [Functor.map_comp, Category.assoc]
  rw [← hnatC]
  simp only [Category.assoc]
  rw [reassoc_of% (htrans (map_one f.appTop.hom).symm (u.obj z))]
  rw [reassoc_of% (hunit T' (u.obj z))]
  rw [reassoc_of% (htransNat (map_one f.appTop.hom).symm (n.app z))]
  have hUnitNat := ((A.unitIso T').hom.naturality (n.app z)).symm
  erw [reassoc_of% hUnitNat]
  have hamb' := congrArg (fun k => n.app z ≫ k) hamb
  have hright : n.app z ≫ v.map ((A.unitIso T).hom.app (I.obj z)) =
      I'.map (u.map ((unitG T).hom.app z)) ≫ n.app ((m T 1).obj z) ≫
        v.map ((c T 1).hom.app z) := by
    rw [← hunit T z, Functor.map_comp]
    simpa only [I, m, Functor.comp_map, Functor.comp_obj, Functor.id_obj,
      Category.assoc] using
      congrArg (fun k => k ≫ v.map ((c T 1).hom.app z)) hnatI.symm
  simpa only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Category.assoc] using
    hamb'.trans hright

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedZeroComparison {F G H : SchPseudofunctor.{u}}
    (i : F ⟶ G) (p : G ⟶ H) (q : F ⟶ H) (h : q = i ≫ p)
    (z : H ⟶ F) (zero : H ⟶ G) (c : z ≫ i ≅ zero) :
    ∃ δ : (q ≫ z) ≫ i ≅ i ≫ (p ≫ zero),
      ∀ (T : Scheme.{u}) (x : F.obj ⟨op T⟩),
        (δ.hom.as.app ⟨op T⟩).toNatTrans.app x =
          (c.hom.as.app ⟨op T⟩).toNatTrans.app ((q.app ⟨op T⟩).toFunctor.obj x) ≫
            (zero.app ⟨op T⟩).toFunctor.map
              (((eqToIso h).hom.as.app ⟨op T⟩).toNatTrans.app x) := by
  let d1 : (q ≫ z) ≫ i ≅ q ≫ (z ≫ i) := Bicategory.associator q z i
  let d2 : q ≫ (z ≫ i) ≅ q ≫ zero := Bicategory.whiskerLeftIso q c
  let d3 : q ≫ zero ≅ (i ≫ p) ≫ zero :=
    Bicategory.whiskerRightIso (eqToIso h) zero
  let d4 : (i ≫ p) ≫ zero ≅ i ≫ (p ≫ zero) := Bicategory.associator i p zero
  refine ⟨d1 ≪≫ d2 ≪≫ d3 ≪≫ d4, ?_⟩
  intro T x
  simp only [d1, d2, d3, d4, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Cat.Hom₂.comp_app, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app, Cat.whiskerLeft_app,
    Cat.whiskerRight_app, Cat.associator_hom_app, Functor.comp_obj,
    eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
  erw [Category.id_comp, Category.comp_id]

private theorem nestedScalarRestriction_paste {C : Type*} [Category C] (F : C ⥤ C)
    {a b c d e f x0 x1 x2 x3 y1 y2 : C}
    (l1 : a ⟶ b) (l2 : b ⟶ c) (l3 : c ⟶ d) (l4 : d ⟶ e) (l5 : e ⟶ f)
    (cs1 : a ⟶ F.obj x0) (cs2 : b ⟶ F.obj x1)
    (gt : x0 ⟶ x1) (nt : x1 ⟶ x2) (vt : x2 ⟶ x3)
    (ct1 : x0 ⟶ y1) (nt0 : y1 ⟶ y2) (pt : y2 ⟶ x3)
    (as1 : F.obj x2 ⟶ e) (as2 : F.obj x3 ⟶ f)
    (hs : l2 ≫ l3 ≫ l4 = cs2 ≫ F.map nt ≫ as1)
    (hcs : l1 ≫ cs2 = cs1 ≫ F.map gt)
    (hpa : as1 ≫ l5 = F.map vt ≫ as2)
    (ht : gt ≫ nt ≫ vt = ct1 ≫ nt0 ≫ pt) :
    l1 ≫ l2 ≫ l3 ≫ l4 ≫ l5 =
      cs1 ≫ F.map ct1 ≫ F.map nt0 ≫ F.map pt ≫ as2 := by
  calc
    l1 ≫ l2 ≫ l3 ≫ l4 ≫ l5 = l1 ≫ (l2 ≫ l3 ≫ l4) ≫ l5 := by simp only [Category.assoc]
    _ = l1 ≫ (cs2 ≫ F.map nt ≫ as1) ≫ l5 := by rw [hs]
    _ = (l1 ≫ cs2) ≫ F.map nt ≫ (as1 ≫ l5) := by simp only [Category.assoc]
    _ = (cs1 ≫ F.map gt) ≫ F.map nt ≫ (F.map vt ≫ as2) := by rw [hcs, hpa]
    _ = cs1 ≫ F.map (gt ≫ nt ≫ vt) ≫ as2 := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = cs1 ≫ F.map (ct1 ≫ nt0 ≫ pt) ≫ as2 := by rw [ht]
    _ = cs1 ≫ F.map ct1 ≫ F.map nt0 ≫ F.map pt ≫ as2 := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedAction_zeroRestriction {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {Y : StackInGroupoids.{u}} (inc : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hinc : ∀ T : Scheme.{u}, (inc.app ⟨op T⟩).toFunctor.FullyFaithful)
    (A : PointedContractingA1Action X Z π p)
    (πG : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (a : actionDomain X Y πG p ⟶ Y.toSchPseudofunctor)
    (c : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor) ⋙
        (inc.app ⟨op T⟩).toFunctor ≅
        (inc.app ⟨op T⟩).toFunctor ⋙
          (scalarSectionOnTest π p T s ⋙ (A.action.app ⟨op T⟩).toFunctor)))
    (hπG : πG = inc.vcomp π)
    (zG : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (cz : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := X.toSchPseudofunctor) (G := Z.toSchPseudofunctor))
        (zG.vcomp inc) A.zeroSection)
    (zeroG : ∀ T : Scheme.{u},
      scalarSectionOnTest πG p T 0 ⋙ (a.app ⟨op T⟩).toFunctor ≅
        (πG.app ⟨op T⟩).toFunctor ⋙ (zG.app ⟨op T⟩).toFunctor)
    (hzeroEq : ∀ (T : Scheme.{u}) (z : fibre(Y, T)),
      (inc.app ⟨op T⟩).toFunctor.map ((zeroG T).hom.app z) ≫
          (cz.hom.as.app ⟨op T⟩).toNatTrans.app ((πG.app ⟨op T⟩).toFunctor.obj z) =
        (c T 0).hom.app z ≫
          (A.zeroIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
          (A.zeroSection.app ⟨op T⟩).toFunctor.map
            (((eqToIso hπG.symm).hom.as.app ⟨op T⟩).toNatTrans.app z))
    (hnat : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (z : fibre(Y, T)),
      (c T' (f.appTop s)).hom.app
          ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z) ≫
        (scalarSectionOnTest π p T' (f.appTop s) ⋙
          (A.action.app ⟨op T'⟩).toFunctor).map
          ((inc.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
        scalarActionPullbackAt π p A.action f s (A.restrictSection f s)
          ((inc.app ⟨op T⟩).toFunctor.obj z) =
      ((inc.app ⟨op T'⟩).toFunctor).map
          (scalarActionPullbackAt πG p a f s
            (scalarSectionRestrictionIso X Y πG p f s) z) ≫
        ((inc.naturality f.op.toLoc).hom.toNatTrans.app
          ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
        (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map
          ((c T s).hom.app z))) :
    coherentZeroRestrict X Y πG p zG a zeroG
      (scalarSectionRestrictionIso X Y πG p) := by
  obtain ⟨δ, hδapp⟩ := restrictedZeroComparison inc π πG hπG
    zG A.zeroSection cz
  have hδnat : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (z : fibre(Y, T)),
      (δ.hom.as.app ⟨op T'⟩).toNatTrans.app
          (((Y.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj z) ≫
        ((inc ≫ (π ≫ A.zeroSection)).naturality f.op.toLoc).hom.toNatTrans.app z =
      (((πG ≫ zG) ≫ inc).naturality f.op.toLoc).hom.toNatTrans.app z ≫
        (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((δ.hom.as.app ⟨op T⟩).toNatTrans.app z) := by
    intro T T' f z
    simpa only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Cat.Hom.comp_toFunctor, Functor.comp_obj] using
      Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom
        (F := Y.toSchPseudofunctor) (G := Z.toSchPseudofunctor)
        δ.hom f.op.toLoc z
  have hcancel : ∀ (T : Scheme.{u}) (z : fibre(Y, T)),
      (((eqToIso hπG.symm).hom.as.app ⟨op T⟩).toNatTrans.app z) ≫
        (((eqToIso hπG).hom.as.app ⟨op T⟩).toNatTrans.app z) = 𝟙 _ := by
    intro T z
    have h1 : (((eqToIso hπG.symm).hom.as.app ⟨op T⟩).toNatTrans.app z) =
        eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm) := by simp
    have h2 : (((eqToIso hπG).hom.as.app ⟨op T⟩).toNatTrans.app z) =
        eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG) := by simp
    rw [h1, h2, eqToHom_trans]
    simp
  have himage : ∀ (T : Scheme.{u}) (z : fibre(Y, T)),
      (inc.app ⟨op T⟩).toFunctor.map ((zeroG T).hom.app z) ≫
          (δ.hom.as.app ⟨op T⟩).toNatTrans.app z =
        (c T 0).hom.app z ≫
          (A.zeroIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) := by
    intro T z
    rw [hδapp T z, ← Category.assoc, hzeroEq T z]
    simp only [Category.assoc, ← Functor.map_comp, hcancel,
      Functor.map_id, Category.comp_id]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  intro T T' f z
  let u := (Y.toSchPseudofunctor.map f.op.toLoc).toFunctor
  let v := (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor
  let I := (inc.app ⟨op T⟩).toFunctor
  let I' := (inc.app ⟨op T'⟩).toFunctor
  let n : u ⋙ I' ⟶ I ⋙ v := (inc.naturality f.op.toLoc).hom.toNatTrans
  let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
    scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor
  let M := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
    scalarSectionOnTest π p T s ⋙ (A.action.app ⟨op T⟩).toFunctor
  let H := πG ≫ zG
  let J := π ≫ A.zeroSection
  let P : (m T' 0).obj (u.obj z) ⟶ u.obj ((m T 0).obj z) :=
    eqToHom (congrArg (fun q => (m T' q).obj (u.obj z))
      (map_zero f.appTop.hom).symm) ≫
    scalarActionPullbackAt πG p a f 0 (scalarSectionRestrictionIso X Y πG p f 0) z
  let Q : (M T' 0).obj (v.obj (I.obj z)) ⟶ v.obj ((M T 0).obj (I.obj z)) :=
    eqToHom (congrArg (fun q => (M T' q).obj (v.obj (I.obj z)))
      (map_zero f.appTop.hom).symm) ≫
    scalarActionPullbackAt π p A.action f 0 (A.restrictSection f 0) (I.obj z)
  let R := (H.naturality f.op.toLoc).hom.toNatTrans.app z
  let S := (J.naturality f.op.toLoc).hom.toNatTrans.app (I.obj z)
  let U := (zeroG T').hom.app (u.obj z)
  let V := (zeroG T).hom.app z
  let U₀ := (A.zeroIso T').hom.app (v.obj (I.obj z))
  let V₀ := (A.zeroIso T).hom.app (I.obj z)
  let tF := (c T' 0).hom.app (u.obj z) ≫ (M T' 0).map (n.app z)
  let bF := n.app ((m T 0).obj z) ≫ v.map ((c T 0).hom.app z)
  let tH := (δ.hom.as.app ⟨op T'⟩).toNatTrans.app (u.obj z) ≫
    (J.app ⟨op T'⟩).toFunctor.map (n.app z)
  let bH := n.app ((H.app ⟨op T⟩).toFunctor.obj z) ≫
    v.map ((δ.hom.as.app ⟨op T⟩).toNatTrans.app z)
  have faceScalar : I'.map P ≫ bF = tF ≫ Q := by
    simpa only [P, Q, bF, tF, I, I', u, v, n, m, M, Category.assoc] using
      restrictedScalarPullback_transport p π inc A πG a c
        (fun {T T'} f s z => hnat (T := T) (T' := T') f s z)
        f 0 0 (map_zero f.appTop.hom).symm z
  have faceZero : I'.map R ≫ bH = tH ≫ S := by
    simpa only [I, I', u, v, n, H, J, R, S, tH, bH,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Cat.Hom.comp_toFunctor, Functor.comp_obj, Category.assoc] using (hδnat f z).symm
  have faceTop : I'.map U ≫ tH = tF ≫ U₀ := by
    have hn := (A.zeroIso T').hom.naturality (n.app z)
    simp only [Functor.comp_map, Functor.comp_obj] at hn
    dsimp only [I'] at hn
    dsimp only [tH, tF, U, U₀, M, J]
    simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
      Functor.comp_map, Category.assoc]
    erw [reassoc_of% (himage T' (u.obj z))]
    simpa only [Category.assoc] using
      congrArg (fun k => (c T' 0).hom.app (u.obj z) ≫ k) hn.symm
  have faceBottom : I'.map (u.map V) ≫ bH = bF ≫ v.map V₀ := by
    have hn := n.naturality V
    dsimp only [bH, bF]
    simp only [Functor.comp_map, Functor.comp_obj] at hn
    erw [reassoc_of% hn, ← CategoryTheory.Functor.map_comp, himage T z,
      CategoryTheory.Functor.map_comp]
    simp only [m, V₀, I, Functor.comp_obj, Category.assoc]
  have faceAmbient : Q ≫ v.map V₀ = U₀ ≫ S := by
    simpa only [Q, V₀, U₀, S, I, v, M, J, Category.assoc] using
      (A.coherence.2.2.2.2.2.2.2.2.1 f (I.obj z))
  haveI : IsIso (n.app ((H.app ⟨op T⟩).toFunctor.obj z)) := by infer_instance
  haveI : IsIso ((δ.hom.as.app ⟨op T⟩).toNatTrans.app z) := by
    refine ⟨(δ.inv.as.app ⟨op T⟩).toNatTrans.app z, ?_, ?_⟩
    · simpa only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Cat.Hom₂.comp_app, Pseudofunctor.StrongTrans.homCategory_id_as_app,
        Cat.Hom₂.id_app] using
          congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app z) δ.hom_inv_id
    · simpa only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Cat.Hom₂.comp_app, Pseudofunctor.StrongTrans.homCategory_id_as_app,
        Cat.Hom₂.id_app] using
          congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app z) δ.inv_hom_id
  haveI : IsIso (v.map ((δ.hom.as.app ⟨op T⟩).toNatTrans.app z)) := by infer_instance
  have hc := cube_lemma_of_mono tF bF tH bH (I'.map P) Q (I'.map R) S
    (I'.map U) U₀ (I'.map (u.map V)) (v.map V₀)
    faceScalar faceZero faceTop faceBottom faceAmbient
  have ff : I'.FullyFaithful := (hinc T')
  have hfront : P ≫ u.map V = U ≫ R := ff.map_injective (by
    simpa only [CategoryTheory.Functor.map_comp] using hc)
  simpa only [P, U, V, R, m, u, Category.assoc] using hfront

private theorem restrictedAction_mulPaste {C C' D D' : Type*} [Category C] [Category C']
    [Category D] [Category D'] (I : C ⥤ D) (I' : C' ⥤ D') [I'.Faithful]
    (u : C ⥤ C') (v : D ⥤ D') (n : u ⋙ I' ⟶ I ⋙ v) [∀ x, IsIso (n.app x)]
    (ms mt mst : C ⥤ C) (ms' mt' mst' : C' ⥤ C') (Ms Mt Mst : D ⥤ D)
    (Ms' Mt' Mst' : D' ⥤ D')
    (cs : ms ⋙ I ⟶ I ⋙ Ms) (ct : mt ⋙ I ⟶ I ⋙ Mt) (cst : mst ⋙ I ⟶ I ⋙ Mst)
    (cs' : ms' ⋙ I' ⟶ I' ⋙ Ms') (ct' : mt' ⋙ I' ⟶ I' ⋙ Mt')
    (cst' : mst' ⋙ I' ⟶ I' ⋙ Mst')
    [∀ x, IsIso (cs.app x)] [∀ x, IsIso (ct.app x)]
    (V : mst ⟶ mt ⋙ ms) (V' : mst' ⟶ mt' ⋙ ms') (W : Mst ⟶ Mt ⋙ Ms) (W' : Mst' ⟶ Mt' ⋙ Ms')
    (pGs : ∀ x, ms'.obj (u.obj x) ⟶ u.obj (ms.obj x))
    (pGt : ∀ x, mt'.obj (u.obj x) ⟶ u.obj (mt.obj x))
    (pGst : ∀ x, mst'.obj (u.obj x) ⟶ u.obj (mst.obj x))
    (pAs : ∀ y, Ms'.obj (v.obj y) ⟶ v.obj (Ms.obj y))
    (pAt : ∀ y, Mt'.obj (v.obj y) ⟶ v.obj (Mt.obj y))
    (pAst : ∀ y, Mst'.obj (v.obj y) ⟶ v.obj (Mst.obj y))
    (hs : ∀ x, I'.map (pGs x) ≫ n.app (ms.obj x) ≫ v.map (cs.app x) =
      cs'.app (u.obj x) ≫ Ms'.map (n.app x) ≫ pAs (I.obj x))
    (ht : ∀ x, I'.map (pGt x) ≫ n.app (mt.obj x) ≫ v.map (ct.app x) =
      ct'.app (u.obj x) ≫ Mt'.map (n.app x) ≫ pAt (I.obj x))
    (hst : ∀ x, I'.map (pGst x) ≫ n.app (mst.obj x) ≫ v.map (cst.app x) =
      cst'.app (u.obj x) ≫ Mst'.map (n.app x) ≫ pAst (I.obj x))
    (hmul : ∀ x, cst.app x ≫ W.app (I.obj x) =
      I.map (V.app x) ≫ cs.app (mt.obj x) ≫ Ms.map (ct.app x))
    (hmul' : ∀ x, cst'.app x ≫ W'.app (I'.obj x) =
      I'.map (V'.app x) ≫ cs'.app (mt'.obj x) ≫ Ms'.map (ct'.app x))
    (hpAs : ∀ {y y'} (g : y ⟶ y'), Ms'.map (v.map g) ≫ pAs y' = pAs y ≫ v.map (Ms.map g))
    (hamb : ∀ y, pAst y ≫ v.map (W.app y) =
      W'.app (v.obj y) ≫ Ms'.map (pAt y) ≫ pAs (Mt.obj y))
    (x : C) :
    pGst x ≫ u.map (V.app x) = V'.app (u.obj x) ≫ ms'.map (pGt x) ≫ pGs (mt.obj x) := by
  apply I'.map_injective
  apply (cancel_mono (n.app ((mt ⋙ ms).obj x) ≫ v.map (cs.app (mt.obj x)) ≫
    v.map (Ms.map (ct.app x)))).1
  have hn : I'.map (u.map (V.app x)) ≫ n.app ((mt ⋙ ms).obj x) =
      n.app (mst.obj x) ≫ v.map (I.map (V.app x)) := n.naturality (V.app x)
  have hcs : I'.map (ms'.map (pGt x)) ≫ cs'.app (u.obj (mt.obj x)) =
      cs'.app (mt'.obj (u.obj x)) ≫ Ms'.map (I'.map (pGt x)) := cs'.naturality (pGt x)
  have hW : Mst'.map (n.app x) ≫ W'.app (v.obj (I.obj x)) =
      W'.app (I'.obj (u.obj x)) ≫ Ms'.map (Mt'.map (n.app x)) := W'.naturality (n.app x)
  have left : I'.map (pGst x ≫ u.map (V.app x)) ≫ n.app ((mt ⋙ ms).obj x) ≫
      v.map (cs.app (mt.obj x)) ≫ v.map (Ms.map (ct.app x)) =
      cst'.app (u.obj x) ≫ Mst'.map (n.app x) ≫ W'.app (v.obj (I.obj x)) ≫
        Ms'.map (pAt (I.obj x)) ≫ pAs (Mt.obj (I.obj x)) := by
    rw [I'.map_comp, Category.assoc]
    erw [reassoc_of% hn]
    rw [← v.map_comp, ← v.map_comp,
      ← hmul x, v.map_comp, reassoc_of% (hst x), hamb]
  have right : I'.map (V'.app (u.obj x) ≫ ms'.map (pGt x) ≫ pGs (mt.obj x)) ≫
      n.app ((mt ⋙ ms).obj x) ≫ v.map (cs.app (mt.obj x)) ≫ v.map (Ms.map (ct.app x)) =
      I'.map (V'.app (u.obj x)) ≫ cs'.app (mt'.obj (u.obj x)) ≫
        Ms'.map (ct'.app (u.obj x) ≫ Mt'.map (n.app x) ≫ pAt (I.obj x)) ≫
        pAs (Mt.obj (I.obj x)) := by
    have h1 : I'.map (pGs (mt.obj x)) ≫ n.app (ms.obj (mt.obj x)) ≫
        v.map (cs.app (mt.obj x)) ≫ v.map (Ms.map (ct.app x)) =
        cs'.app (u.obj (mt.obj x)) ≫ Ms'.map (n.app (mt.obj x)) ≫
          Ms'.map (v.map (ct.app x)) ≫ pAs (Mt.obj (I.obj x)) := by
      rw [reassoc_of% (hs (mt.obj x))]
      exact congrArg (fun k => cs'.app (u.obj (mt.obj x)) ≫ Ms'.map (n.app (mt.obj x)) ≫ k)
        (hpAs (ct.app x)).symm
    rw [I'.map_comp, I'.map_comp, Category.assoc, Category.assoc]
    change I'.map (V'.app (u.obj x)) ≫ I'.map (ms'.map (pGt x)) ≫
      I'.map (pGs (mt.obj x)) ≫ n.app (ms.obj (mt.obj x)) ≫
        v.map (cs.app (mt.obj x)) ≫ v.map (Ms.map (ct.app x)) = _
    rw [h1, reassoc_of% hcs, ← ht x]
    simp only [Functor.map_comp, Category.assoc]
  change _ ≫ n.app ((mt ⋙ ms).obj x) ≫ _ = _ ≫ n.app ((mt ⋙ ms).obj x) ≫ _
  rw [left, right, reassoc_of% hW, reassoc_of% (hmul' (u.obj x))]
  simp only [Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedAction_mulRestriction {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {Y : StackInGroupoids.{u}} (inc : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hinc : ∀ T : Scheme.{u}, (inc.app ⟨op T⟩).toFunctor.FullyFaithful)
    (A : PointedContractingA1Action X Z π p)
    (πG : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (a : actionDomain X Y πG p ⟶ Y.toSchPseudofunctor)
    (c : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor) ⋙
        (inc.app ⟨op T⟩).toFunctor ≅
        (inc.app ⟨op T⟩).toFunctor ⋙
          (scalarSectionOnTest π p T s ⋙ (A.action.app ⟨op T⟩).toFunctor)))
    (assocG : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
      scalarSectionOnTest πG p T (s * t) ⋙ (a.app ⟨op T⟩).toFunctor ≅
        (scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor) ⋙
          (scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor))
    (hmul : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre(Y, T)),
      (c T (s * t)).hom.app z ≫
          (A.assocIso T s t).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) =
        (inc.app ⟨op T⟩).toFunctor.map ((assocG T s t).hom.app z) ≫
          (c T s).hom.app
            ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z) ≫
          (A.m T s).map ((c T t).hom.app z))
    (hnat : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (z : fibre(Y, T)),
      (c T' (f.appTop s)).hom.app
          ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z) ≫
        (scalarSectionOnTest π p T' (f.appTop s) ⋙
          (A.action.app ⟨op T'⟩).toFunctor).map
          ((inc.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
        scalarActionPullbackAt π p A.action f s (A.restrictSection f s)
          ((inc.app ⟨op T⟩).toFunctor.obj z) =
      ((inc.app ⟨op T'⟩).toFunctor).map
          (scalarActionPullbackAt πG p a f s
            (scalarSectionRestrictionIso X Y πG p f s) z) ≫
        ((inc.naturality f.op.toLoc).hom.toNatTrans.app
          ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
        (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map
          ((c T s).hom.app z))) :
    coherentMulRestrict X Y πG p a assocG
      (scalarSectionRestrictionIso X Y πG p) := by
  let c0 : ∀ (T : Scheme.{u}) (q : Γ(T, ⊤)),
      ((scalarSectionOnTest πG p T q ⋙ (a.app ⟨op T⟩).toFunctor) ⋙
          (inc.app ⟨op T⟩).toFunctor ≅
        (inc.app ⟨op T⟩).toFunctor ⋙
          (scalarSectionOnTest π p T q ⋙ (A.action.app ⟨op T⟩).toFunctor)) := c
  have hmul0 : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre(Y, T)),
      (c0 T (s * t)).hom.app z ≫
          (A.assocIso T s t).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) =
        (inc.app ⟨op T⟩).toFunctor.map ((assocG T s t).hom.app z) ≫
          (c0 T s).hom.app
            ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z) ≫
          (scalarSectionOnTest π p T s ⋙ (A.action.app ⟨op T⟩).toFunctor).map
            ((c0 T t).hom.app z) := by
    intro T s t z
    exact hmul T s t z
  intro T T' f s t z
  let u := (Y.toSchPseudofunctor.map f.op.toLoc).toFunctor
  let v := (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor
  let I := (inc.app ⟨op T⟩).toFunctor
  let I' := (inc.app ⟨op T'⟩).toFunctor
  let n : u ⋙ I' ⟶ I ⋙ v := (inc.naturality f.op.toLoc).hom.toNatTrans
  let m := fun (T : Scheme.{u}) (q : Γ(T, ⊤)) =>
    scalarSectionOnTest πG p T q ⋙ (a.app ⟨op T⟩).toFunctor
  let M := fun (T : Scheme.{u}) (q : Γ(T, ⊤)) =>
    scalarSectionOnTest π p T q ⋙ (A.action.app ⟨op T⟩).toFunctor
  let s' := f.appTop s
  let t' := f.appTop t
  let pG := fun q (x : fibre(Y, T)) =>
    scalarActionPullbackAt πG p a f q (scalarSectionRestrictionIso X Y πG p f q) x
  let pA := fun q (x : fibre(Z, T)) =>
    scalarActionPullbackAt π p A.action f q (A.restrictSection f q) x
  have hst' : f.appTop (s * t) = s' * t' := map_mul f.appTop.hom s t
  let pGst : ∀ x : fibre(Y, T), (m T' (s' * t')).obj (u.obj x) ⟶ u.obj ((m T (s * t)).obj x) :=
    fun x => eqToHom (congrArg (fun q => (m T' q).obj (u.obj x)) hst'.symm) ≫ pG (s * t) x
  let pAst : ∀ y : fibre(Z, T), (M T' (s' * t')).obj (v.obj y) ⟶ v.obj ((M T (s * t)).obj y) :=
    fun y => eqToHom (congrArg (fun q => (M T' q).obj (v.obj y)) hst'.symm) ≫ pA (s * t) y
  haveI : ∀ x, IsIso (n.app x) := fun x => by
    dsimp only [n]
    exact inferInstanceAs (IsIso (((Cat.Hom.toNatIso (inc.naturality f.op.toLoc)).hom).app x))
  haveI : I'.Faithful := (hinc T').faithful
  have hfront : pGst z ≫ u.map ((assocG T s t).hom.app z) =
      (assocG T' s' t').hom.app (u.obj z) ≫ (m T' s').map (pG t z) ≫
        pG s ((m T t).obj z) := by
    refine restrictedAction_mulPaste I I' u v n (m T s) (m T t) (m T (s * t))
      (m T' s') (m T' t') (m T' (s' * t')) (M T s) (M T t) (M T (s * t))
      (M T' s') (M T' t') (M T' (s' * t'))
      (c T s).hom (c T t).hom (c T (s * t)).hom (c T' s').hom (c T' t').hom
      (c T' (s' * t')).hom (assocG T s t).hom (assocG T' s' t').hom
      (A.assocIso T s t).hom (A.assocIso T' s' t').hom
      (pG s) (pG t) pGst (pA s) (pA t) pAst ?_ ?_ ?_ ?_ ?_ ?_ ?_ z
    · intro x
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id,
        I, I', u, v, n, m, M, pG, pA, s', Category.assoc] using
        restrictedScalarPullback_transport p π inc A πG a c
          (fun {T T'} f q x => hnat (T := T) (T' := T') f q x)
          f s (f.appTop s) rfl x
    · intro x
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id,
        I, I', u, v, n, m, M, pG, pA, t', Category.assoc] using
        restrictedScalarPullback_transport p π inc A πG a c
          (fun {T T'} f q x => hnat (T := T) (T' := T') f q x)
          f t (f.appTop t) rfl x
    · intro x
      simpa only [pGst, pAst, pG, pA, s', t', I, I', u, v, n, m, M,
        Category.assoc] using
        restrictedScalarPullback_transport p π inc A πG a c
          (fun {T T'} f q x => hnat (T := T) (T' := T') f q x)
          f (s * t) (s' * t') hst'.symm x
    · intro x
      exact hmul T s t x
    · intro x
      exact hmul T' s' t' x
    · intro y y' g
      exact (scalarActionPullbackAt_naturality A f s g).symm
    · intro y
      simpa only [pAst, pA, s', t', v, M, Category.assoc] using
        (A.coherence.2.2.2.2.2.2.2.2.2 f s t y).symm
  simpa only [pGst, pG, s', t', m, u, Category.assoc] using hfront.symm

end HodgeAtoms.IntrinsicConeDescent

namespace HodgeAtoms.Cones

open HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

local notation "fibre(" W ", " T ")" => (W).toSchPseudofunctor.obj ⟨op T⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
/-- A pointed contracting action on `Z` over `X` pulls back along a componentwise fully faithful
morphism `inc : Y → Z` whose essential image contains the zero section and is invariant under all
scalars; `inc` becomes equivariant. -/
@[blueprint "exists_action_of_fully_faithful"]
theorem exists_action_of_fullyFaithful {S : Scheme.{u}}
    {X Y Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (inc : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hinc : ∀ T : Scheme.{u}, (inc.app ⟨op T⟩).toFunctor.FullyFaithful)
    (A : PointedContractingA1Action X Z π p)
    (hZero : ∀ (T : Scheme.{u}) (x : fibre(X, T)),
      (inc.app ⟨op T⟩).toFunctor.essImage
        ((A.zeroSection.app ⟨op T⟩).toFunctor.obj x))
    (hAct : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(Y, T)),
      (inc.app ⟨op T⟩).toFunctor.essImage
        ((A.m T s).obj ((inc.app ⟨op T⟩).toFunctor.obj w))) :
    ∃ (B : PointedContractingA1Action X Y (inc.vcomp π) p)
      (E : EquivariantMorphism B A) (hE : E.φ = inc),
      E.overX = eqToIso (congrArg
        (fun (φ : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) ↦ φ ≫ π) hE) ∧
      (∀ (T : Scheme.{u}) (x : fibre(X, T)),
        (B.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x =
          (π.app ⟨op T⟩).toFunctor.map
            (eqToHom (congrArg (fun φ ↦ (φ.app ⟨op T⟩).toFunctor.obj
                ((B.zeroSection.app ⟨op T⟩).toFunctor.obj x)) hE.symm) ≫
              (E.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app x) ≫
            (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x) ∧
      (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(Y, T)),
        scalarOverAt (inc.vcomp π) p B.action B.action_over T s z =
          (π.app ⟨op T⟩).toFunctor.map
            (eqToHom (congrArg (fun φ ↦ (φ.app ⟨op T⟩).toFunctor.obj
                ((B.m T s).obj z)) hE.symm) ≫
              (E.actMod T s).hom.app z) ≫
            scalarOverAt π p A.action A.action_over T s ((E.φ.app ⟨op T⟩).toFunctor.obj z) ≫
            (E.overX.hom.as.app ⟨op T⟩).toNatTrans.app z) := by
  have main : ∀ (πG : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (hπG : πG = inc.vcomp π),
      ∃ (AG : PointedContractingA1Action X Y πG p)
        (E : EquivariantMorphism AG A) (hE : E.φ = inc),
        E.overX = eqToIso ((congrArg
          (fun (φ : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) ↦ φ ≫ π) hE).trans
          hπG.symm) ∧
        (∀ (T : Scheme.{u}) (x : fibre(X, T)),
          (AG.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x =
            eqToHom (congrArg
              (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                ((AG.zeroSection.app ⟨op T⟩).toFunctor.obj x)) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map
                (eqToHom (congrArg (fun φ ↦ (φ.app ⟨op T⟩).toFunctor.obj
                    ((AG.zeroSection.app ⟨op T⟩).toFunctor.obj x)) hE.symm) ≫
                  (E.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app x) ≫
              (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x) ∧
        (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(Y, T)),
          scalarOverAt πG p AG.action AG.action_over T s z =
            eqToHom (congrArg
              (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                ((AG.m T s).obj z)) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map
                (eqToHom (congrArg (fun φ ↦ (φ.app ⟨op T⟩).toFunctor.obj
                    ((AG.m T s).obj z)) hE.symm) ≫
                  (E.actMod T s).hom.app z) ≫
              scalarOverAt π p A.action A.action_over T s ((E.φ.app ⟨op T⟩).toFunctor.obj z) ≫
              eqToHom (congrArg
                (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z)
                ((congrArg (fun (φ : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) ↦ φ ≫ π)
                  hE).trans hπG.symm))) := by
    intro πG hπG
    obtain ⟨a, o, c, hbase, hnat⟩ := restrictedActionLift_exists p π inc hinc A hAct πG hπG
    obtain ⟨zG, cz, oz, hzero⟩ := restrictedZeroSectionLift_exists p π inc hinc A hZero πG hπG
    obtain ⟨unitG, zeroG, assocG, hunit, hzeroEq, hmul⟩ :=
      restrictedFibreActionIsos p π inc hinc A πG hπG a zG cz c
    have hover := fun T => restrictedFibreAction_over p π inc A πG hπG T a o zG cz oz
      (c T) (unitG T) (zeroG T) (assocG T) (hbase T) (hzero T)
      (hunit T) (hzeroEq T) (hmul T)
    have htri := fun T => restrictedFibreAction_coherence p π inc hinc A T
      (fun s => scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor)
      (c T) (unitG T) (assocG T) (hunit T) (hmul T)
    have hpent : ∀ T : Scheme.{u}, actionFunctorPentagon
        (fun s => scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor)
        (assocG T) := by
      intro T
      exact restrictedAction_pentagon_generic
        (inc.app ⟨op T⟩).toFunctor (hinc T)
        (fun q => scalarSectionOnTest π p T q ⋙ (A.action.app ⟨op T⟩).toFunctor)
        (A.assocIso T)
        (fun s => scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor)
        (c T) (assocG T) (hmul T) (A.coherence.2.2.2.2.2.1 T)
    have hunitR : coherentUnitRestrict X Y πG p a unitG
        (scalarSectionRestrictionIso X Y πG p) :=
      restrictedAction_unitRestriction p π inc hinc A πG a c unitG hunit
        (fun {T T'} f s z => hnat (T := T) (T' := T') f s z)
    have hzeroR : coherentZeroRestrict X Y πG p zG a zeroG
        (scalarSectionRestrictionIso X Y πG p) :=
      restrictedAction_zeroRestriction p π inc hinc A πG a c hπG zG cz zeroG hzeroEq
        (fun {T T'} f s z => hnat (T := T) (T' := T') f s z)
    have hmulR : coherentMulRestrict X Y πG p a assocG
        (scalarSectionRestrictionIso X Y πG p) :=
      restrictedAction_mulRestriction p π inc hinc A πG a c assocG hmul
        (fun {T T'} f s z => hnat (T := T) (T' := T') f s z)
    let AG : PointedContractingA1Action X Y πG p :=
      { zeroSection := zG
        zeroSection_over := oz
        action := a
        action_over := o
        unitIso := unitG
        zeroIso := zeroG
        assocIso := assocG
        restrictSection := scalarSectionRestrictionIso X Y πG p
        coherence := ⟨fun T => (hover T).1, fun T => (hover T).2.1,
          fun T => (hover T).2.2, fun T => (htri T).1, fun T => (htri T).2,
          hpent, fun f s z => scalarSectionRestrictionIso_hom_snd X Y πG p f s z,
          hunitR, hzeroR, hmulR⟩ }
    let E : EquivariantMorphism AG A :=
      { φ := inc
        overX := eqToIso hπG.symm
        zeroMod := cz
        actMod := c
        actMod_natural := hnat
        respectUnit := hunit
        respectZero := hzeroEq
        respectAssoc := hmul }
    exact ⟨AG, E, rfl, rfl,
      fun T x => by simpa only [eqToHom_refl, Category.id_comp] using hzero T x,
      fun T s z => by simpa only [eqToHom_refl, Category.id_comp] using hbase T s z⟩
  rcases main (inc.vcomp π) rfl with ⟨AG, E, hE, hoverX, hz, ha⟩
  rcases E with ⟨φE, overXE, zE, aE, hnE, huE, hzE, haE⟩
  dsimp only at hE hoverX hz ha
  subst φE
  refine ⟨AG, ⟨inc, overXE, zE, aE, hnE, huE, hzE, haE⟩, rfl, hoverX,
    fun T x => ?_, fun T s z => ?_⟩
  · simpa only [eqToHom_refl, Category.id_comp] using hz T x
  · have h2 : (overXE.hom.as.app ⟨op T⟩).toNatTrans.app z = 𝟙 _ := by
      rw [hoverX]; rfl
    have h3 := ha T s z
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, h2] at h3
    dsimp only
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, h2]
    refine h3.trans ?_
    exact congrArg (fun k => (π.app ⟨op T⟩).toFunctor.map ((aE T s).hom.app z) ≫ k)
      (Category.comp_id _).symm

end HodgeAtoms.Cones
