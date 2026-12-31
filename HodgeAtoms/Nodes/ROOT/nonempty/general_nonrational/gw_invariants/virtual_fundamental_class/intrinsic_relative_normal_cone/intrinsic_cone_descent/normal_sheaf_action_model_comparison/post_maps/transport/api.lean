module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_maps

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_squares
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map

import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift_snd.api

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι cartesianLift)
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map_comp_eq)


set_option quotPrecheck false in
local notation "RR(" B ")" => (commRingSheafUniverseLift.{1, 0, 0, 1}
  (AlgebraicGeometry.Scheme.bigStructureSheaf B)).obj

set_option backward.isDefEq.respectTransparency false in
theorem normalPostScalarNaturality {Base : Scheme.{0}}
    {A B C D : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (b : A ⟶ B) (a : B ⟶ D) (d : A ⟶ C) (c : C ⟶ D)
    (e : b ≫ a ≅ d ≫ c) {x y : A.CoGrothendieck} (f : x ⟶ y) :
    (map a).map ((map b).map f) ≫ (coGrothendieckMapIso e).hom.app y =
      (coGrothendieckMapIso e).hom.app x ≫ (map c).map ((map d).map f) := by
  let ac := eqToIso (map_comp_eq b a).symm ≪≫ coGrothendieckMapIso e ≪≫
    eqToIso (map_comp_eq d c)
  have nat := ac.hom.naturality f
  simp only [Functor.comp_map, ac, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, CategoryTheory.eqToHom_app] at nat
  erw [eqToHom_refl, eqToHom_refl, eqToHom_refl, eqToHom_refl] at nat
  repeat erw [Category.id_comp] at nat
  repeat erw [Category.comp_id] at nat
  exact nat

set_option backward.isDefEq.respectTransparency false in
theorem normalPostUnitPoint {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic)
    (L' : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic')
    (G : PicardStackMorphism Pic Pic'
      (fun z => L.monoidal z.as.unop) (fun z => L'.monoidal z.as.unop)
      (fun z => L.symmetric z.as.unop) (fun z => L'.symmetric z.as.unop)
      (fun f => L.restrictionMonoidal f) (fun f => L'.restrictionMonoidal f))
    (k : PicardStackScalarCompatibility L L' G)
    (z : (totalStack Pic).CoGrothendieck) :
    let H := map (totalStackMorphism G.toStrongTrans)
    let β := coGrothendieckMapIso (totalStackEquivariance L L' G k)
    H.map (HodgeAtoms.scalarEta L z) ≫
        β.hom.app ((map (scalarSection (R := RR(Base)) (P := Pic) true)).obj z) =
        HodgeAtoms.scalarEta L' (H.obj z) := by
  dsimp only
  rw [HodgeAtoms.scalarEta_apply, HodgeAtoms.scalarEta_apply, cgMap_ι_map,
    coGrothendieckMapIso_hom_app]
  have sq := (ι (totalStack Pic') z.base).congr_map
    (totalStackScalarComparison_one L L' G k ⟨op z.base⟩ z.fiber)
  simp only [Functor.map_comp] at sq
  dsimp only [Pseudofunctor.CoGrothendieck.map]
  exact sq

set_option backward.isDefEq.respectTransparency false in
theorem normalPostUnitPaste {Base : Scheme.{0}}
    {A B C D : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (b : A ⟶ B) (a : B ⟶ D) (d : A ⟶ C) (c : C ⟶ D)
    (e : b ≫ a ≅ d ≫ c)
    {x w : A.CoGrothendieck} {z y : B.CoGrothendieck}
    (u : x ⟶ w) (f : z ⟶ y) (g : y ⟶ (map b).obj x)
    {η : z ⟶ (map b).obj w}
    {η' : (map a).obj z ⟶ (map c).obj ((map d).obj w)}
    (h : f ≫ g ≫ (map b).map u = η)
    (p : (map a).map η ≫ (coGrothendieckMapIso e).hom.app w = η') :
    (map a).map f ≫ (map a).map g ≫ (coGrothendieckMapIso e).hom.app x ≫
      (map c).map ((map d).map u) = η' := by
  have nat := normalPostScalarNaturality b a d c e u
  have old := (map a).congr_map h
  simp only [Functor.map_comp] at old
  erw [← nat, ← p, ← old, Category.assoc, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem normalPostUnitWitness {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
    {πN : StackInGroupoids.Hom N X}
    {actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap}
    {A B C D : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (b : A ⟶ B) (a : B ⟶ D) (d : A ⟶ C) (c : C ⟶ D)
    (e : b ≫ a ≅ d ≫ c)
    {m : N.toSchPseudofunctor.CoGrothendieck ⥤ B.CoGrothendieck}
    {r : (Cones.actionDomain X N πN baseMap).CoGrothendieck ⥤ A.CoGrothendieck}
    {q : A.CoGrothendieck ⥤ B.CoGrothendieck}
    {sec : B.CoGrothendieck → A.CoGrothendieck}
    {σ : ∀ z, z ⟶ q.obj (sec z)}
    {η : ∀ z, z ⟶ (map b).obj (sec z)}
    {κ : map actN.action ⋙ m ≅ r ⋙ map b}
    {ρ : map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} _ πN) ⋙ m ≅ r ⋙ q}
    (h : UnitClauseFor (A := actN) m r (map b) q sec σ η κ ρ)
    (η' : ∀ z, (map a).obj z ⟶ (map c).obj ((map d).obj (sec z)))
    (p : ∀ z, (map a).map (η z) ≫ (coGrothendieckMapIso e).hom.app (sec z) = η' z)
    (T : Scheme.{0}) (y : N.toSchPseudofunctor.obj ⟨op T⟩) :
    let z := m.obj ((ι N.toSchPseudofunctor T).obj y)
    let t := (ι (Cones.actionDomain X N πN baseMap) T).obj
      ((Cones.scalarSectionOnTest πN baseMap T 1).obj y)
    ∃ u : r.obj t ≅ sec z, q.map u.hom = ρ.inv.app t ≫ σ z ∧
      (map a).map (m.map ((ι N.toSchPseudofunctor T).map ((actN.unitIso T).hom.app y))) ≫
        (map a).map (κ.hom.app t) ≫ (coGrothendieckMapIso e).hom.app (r.obj t) ≫
        (map c).map ((map d).map u.hom) = η' z := by
  intro z t
  obtain ⟨u, hu, hv⟩ := h.out T y
  refine ⟨u, hu, ?_⟩
  exact normalPostUnitPaste b a d c e u.hom
    (m.map ((ι N.toSchPseudofunctor T).map ((actN.unitIso T).hom.app y)))
    (κ.hom.app t) hv (p z)

end HodgeAtoms.Stack
