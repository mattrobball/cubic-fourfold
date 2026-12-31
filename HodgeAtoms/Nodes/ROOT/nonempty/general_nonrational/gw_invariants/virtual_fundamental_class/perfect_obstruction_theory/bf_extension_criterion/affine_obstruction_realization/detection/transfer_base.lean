module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers

public section

open CategoryTheory CategoryTheory.Sheaf Opposite

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at the tautological point transported from the identity
realizes the inverse-image identification of the source algebra. -/
theorem affineObstruction_transfer_base_fixed
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {A B : Sheaf J CommRingCat.{u}} (f : A ⟶ B)
    (G : RingedToposMorphism B B) (e : RingedToposMorphism.Iso G (RingedToposMorphism.id B)) :
    let φ := (ringedInverseImage G.geometric).map f ≫ G.structureMap
    let pt (V : C) := (e.toGeometricIso.alpha.inv.app
      ((presheafToSheaf J (Type u)).obj (yoneda.obj V))).hom.app (op V)
        (((sheafificationAdjunction J (Type u)).unit.app (yoneda.obj V)).app (op V) (𝟙 V))
    let a := ((RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso) ≪≫
      RingedToposMorphism.inverseImageIdentityComparison J).symm.app A
    f ≫ 𝟙 B = a.hom ≫ φ ∧
      (∀ {D : Sheaf J CommRingCat.{u}} (p : (ringedInverseImage G.geometric).obj A ⟶ D)
        (V : C), cotangentPulledBackRingSections G.geometric p (pt V) =
          ((a.hom ≫ p).hom.app (op V)).hom) ∧
      ∀ V : C, cotangentPulledBackRingSections G.geometric G.structureMap (pt V) =
        ((𝟙 B : B ⟶ B).hom.app (op V)).hom := by
  intro φ pt a
  let u₀ : ringedInverseImage (RingedToposMorphism.id B).geometric ≅ 𝟭 _ :=
    RingedToposMorphism.inverseImageIdentityComparison J
  let k := RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso
  let l := k ≪≫ u₀
  have hB : l.hom.app B = G.structureMap := e.structureMap_compat
  have he {X D : Sheaf J CommRingCat.{u}} (p : (ringedInverseImage G.geometric).obj X ⟶ D)
      (V : C) : cotangentPulledBackRingSections G.geometric p (pt V) =
          ((l.inv.app X ≫ p).hom.app (op V)).hom := by
    refine RingHom.ext fun x => ?_
    let H := sheafCompose J (forget CommRingCat.{u})
    let Y := (presheafToSheaf J (Type u)).obj (yoneda.obj V)
    let adj := sheafificationAdjunction J (Type u)
    let m : Y ⟶ H.obj X := (adj.homEquiv _ _).symm (yonedaEquiv.symm x)
    let y := (adj.unit.app (yoneda.obj V)).app (op V) (𝟙 V)
    have hm : m.hom.app (op V) y = x := by
      have h := (adj.homEquiv (yoneda.obj V) (H.obj X)).apply_symm_apply (yonedaEquiv.symm x)
      exact (congrArg (@yonedaEquiv C _ V (H.obj X).obj) h).trans (Equiv.apply_symm_apply _ _)
    have hn : e.toGeometricIso.alpha.inv.app Y ≫ G.geometric.L.map m =
        m ≫ H.map (l.inv.app X) := by
      have hu : H.map (u₀.hom.app X) = 𝟙 (H.obj X) := by
        change H.map ((RingedToposMorphism.inverseImageIdentityComparison J).hom.app X) = _
        rw [RingedToposMorphism.inverseImageIdentityComparison_hom_app]
        rfl
      have hl : H.map (l.hom.app X) = e.toGeometricIso.alpha.hom.app (H.obj X) := by
        change H.map (k.hom.app X ≫ u₀.hom.app X) = _
        rw [H.map_comp, hu]
        exact Category.comp_id (H.map (k.hom.app X))
      refine (e.toGeometricIso.alpha.inv.naturality m).symm.trans ?_
      apply congrArg (fun t => m ≫ t)
      apply (cancel_mono (H.map (l.hom.app X))).mp
      rw [← H.map_comp, Iso.inv_hom_id_app, hl, Iso.inv_hom_id_app]
      exact (H.map_id X).symm
    rw [← pulledBackRingSections_eval G.geometric p (pt V) x]
    have hp := congrArg (fun t : Y ⟶ H.obj D => t.hom.app (op V) y)
      (congrArg (fun t => t ≫ H.map p) hn)
    rw [Category.assoc, Category.assoc, ← H.map_comp] at hp
    exact hp.trans (congrArg (fun z => (H.map (l.inv.app X ≫ p)).hom.app (op V) z) hm)
  refine ⟨?_, fun p V => he p V, fun V => ?_⟩
  · change f ≫ 𝟙 B = l.inv.app A ≫ (ringedInverseImage G.geometric).map f ≫ G.structureMap
    rw [← hB, l.hom.naturality, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp,
      Category.comp_id]
    rfl
  · rw [he G.structureMap V, ← hB, Iso.inv_hom_id_app]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at the tautological point transported from the identity
realizes the inverse-image identification of the source algebra. -/
theorem affineObstruction_transfer_base
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {A B : Sheaf J CommRingCat.{u}} (f : A ⟶ B)
    (G : RingedToposMorphism B B) (e : RingedToposMorphism.Iso G (RingedToposMorphism.id B)) :
    let φ := (ringedInverseImage G.geometric).map f ≫ G.structureMap
    let pt (V : C) := (e.toGeometricIso.alpha.inv.app
      ((presheafToSheaf J (Type u)).obj (yoneda.obj V))).hom.app (op V)
        (((sheafificationAdjunction J (Type u)).unit.app (yoneda.obj V)).app (op V) (𝟙 V))
    ∃ a : A ≅ (ringedInverseImage G.geometric).obj A, f ≫ 𝟙 B = a.hom ≫ φ ∧
      (∀ {D : Sheaf J CommRingCat.{u}} (p : (ringedInverseImage G.geometric).obj A ⟶ D)
        (V : C), cotangentPulledBackRingSections G.geometric p (pt V) =
          ((a.hom ≫ p).hom.app (op V)).hom) ∧
      ∀ V : C, cotangentPulledBackRingSections G.geometric G.structureMap (pt V) =
        ((𝟙 B : B ⟶ B).hom.app (op V)).hom := by
  intro φ pt
  exact ⟨_, affineObstruction_transfer_base_fixed f G e⟩

end HodgeAtoms.Stack
