module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
public section

open CategoryTheory CategoryTheory.Sheaf Opposite

namespace HodgeAtoms.Stack

universe w

variable {C D C' D' : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory C']
  [SmallCategory D'] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}

set_option quotPrecheck false in
/-- The map from a sheafified representable given by a section. -/
local notation "SecMap" J:max U:max F:max x:max =>
  ((sheafificationAdjunction J (Type _)).homEquiv (yoneda.obj U) F).symm (yonedaEquiv.symm x)


set_option backward.isDefEq.respectTransparency false in
/-- Successive pullback of a ring section is evaluation on the corresponding
composite generalized point. -/
theorem chartRing_twice (g : GeometricMorphism J K) (h : GeometricMorphism K K')
    {A : Sheaf J CommRingCat.{w}} {A' : Sheaf K CommRingCat.{w}}
    {L : Sheaf K' CommRingCat.{w}}
    (a : (ringedInverseImage g).obj A ⟶ A') (b : (ringedInverseImage h).obj A' ⟶ L)
    {V : C} {U : D} {W : D'}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (q : (h.L.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj U))).obj.obj (op W))
    (z : A.obj.obj (op V)) :
    let Φ := g.L.map (SecMap J V ((sheafCompose J (forget CommRingCat.{w})).obj A) z) ≫
      (sheafCompose K (forget CommRingCat.{w})).map a
    let r := (h.L.map (SecMap K U (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) p)).hom.app (op W) q
    (h.L.map Φ ≫ (sheafCompose K' (forget CommRingCat.{w})).map b).hom.app (op W) r =
      cotangentPulledBackRingSections h b q (cotangentPulledBackRingSections g a p z) := by
  intro Φ r
  have h₁ : yonedaEquiv.symm (cotangentPulledBackRingSections g a p z) =
      yonedaEquiv.symm p ≫ Φ.hom := by
    apply yonedaEquiv.injective
    refine (Equiv.apply_symm_apply _ _).trans ?_
    refine (pulledBackRingSections_eval g a p z).symm.trans ?_
    refine Eq.trans ?_ (yonedaEquiv_comp (yonedaEquiv.symm p) Φ.hom).symm
    exact congrArg (Φ.hom.app (op U)) (Equiv.apply_symm_apply yonedaEquiv p).symm
  have h₂ := (congrArg ((sheafificationAdjunction K (Type w)).homEquiv (yoneda.obj U)
    ((sheafCompose K (forget CommRingCat.{w})).obj A')).symm h₁).trans
    ((sheafificationAdjunction K (Type w)).homEquiv_naturality_right_symm (yonedaEquiv.symm p) Φ)
  have h₃ := (congrArg h.L.map h₂).trans (h.L.map_comp _ _)
  refine Eq.trans ?_ (pulledBackRingSections_eval h b q (cotangentPulledBackRingSections g a p z))
  exact (congrArg (fun j => (j ≫ (sheafCompose K' (forget CommRingCat.{w})).map b).hom.app
    (op W) q) h₃).symm

set_option backward.isDefEq.respectTransparency false in
/-- The ring section along the first path of a square also computes the
inverse image on the other path, after inverse transport of its point. -/
theorem chartComposite_ring
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
    (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
    (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
    {V : C} (z : R.obj.obj (op V)) :
    let Y := (presheafToSheaf J (Type w)).obj (yoneda.obj V)
    let a := (RingedToposMorphism.squareBaseRingMap h g f f' (ringedToposIsoSymm e)).1
    ∃ t : (f.comp g).geometric.L.obj Y ⟶
        (sheafCompose K' (forget CommRingCat.{w})).obj ((ringedInverseImage g.geometric).obj S),
      (∀ (U : D) (W : D')
        (p : (f.geometric.L.obj Y).obj.obj (op U))
        (q : (g.geometric.L.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj U))).obj.obj (op W)),
        t.hom.app (op W) ((g.geometric.L.map (SecMap K U (f.geometric.L.obj Y) p)).hom.app (op W) q) =
          cotangentPulledBackRingSections g.geometric (𝟙 _) q
            (cotangentPulledBackRingSections f.geometric f.structureMap p z)) ∧
      ∀ (U : C') (W : D')
        (p : (h.geometric.L.obj Y).obj.obj (op U))
        (q : (f'.geometric.L.obj ((presheafToSheaf J' (Type w)).obj (yoneda.obj U))).obj.obj (op W)),
        t.hom.app (op W) ((e.toGeometricIso.alpha.inv.app Y).hom.app (op W)
          ((f'.geometric.L.map (SecMap J' U (h.geometric.L.obj Y) p)).hom.app (op W) q)) =
          cotangentPulledBackRingSections f'.geometric a q
            (cotangentPulledBackRingSections h.geometric (𝟙 _) p z) := by
  intro Y a
  let ℓ := SecMap J V ((sheafCompose J (forget CommRingCat.{w})).obj R) z
  let ρ := (sheafCompose K (forget CommRingCat.{w})).map f.structureMap
  let t := g.geometric.L.map (f.geometric.L.map ℓ ≫ ρ)
  refine ⟨t, ?_, ?_⟩
  · intro U W p q
    have hu := chartRing_twice f.geometric g.geometric f.structureMap (𝟙 _) p q z
    dsimp only at hu
    have ht := (congrArg (t ≫ ·) ((sheafCompose K' (forget CommRingCat.{w})).map_id
      ((ringedInverseImage g.geometric).obj S))).trans (Category.comp_id t)
    exact (congrArg (fun j => j.hom.app (op W)
      ((g.geometric.L.map (SecMap K U (f.geometric.L.obj Y) p)).hom.app (op W) q)) ht.symm).trans hu
  intro U W p q
  have ha := squareBaseRingMap_forget h g f f' (ringedToposIsoSymm e)
  rw [ringedToposIsoSymm_alpha, Iso.symm_hom] at ha
  have hn : e.toGeometricIso.alpha.inv.app Y ≫ g.geometric.L.map (f.geometric.L.map ℓ) =
      f'.geometric.L.map (h.geometric.L.map ℓ) ≫ e.toGeometricIso.alpha.inv.app _ :=
    (e.toGeometricIso.alpha.inv.naturality ℓ).symm
  have he : e.toGeometricIso.alpha.inv.app Y ≫ t =
      f'.geometric.L.map (h.geometric.L.map ℓ) ≫ (sheafCompose K' (forget CommRingCat.{w})).map a := by
    unfold t a
    rw [ha, Functor.map_comp, ← Category.assoc, hn, Category.assoc]
  have hu := chartRing_twice h.geometric f'.geometric (𝟙 _) a p q z
  dsimp only at hu
  have ht := (congrArg (h.geometric.L.map ℓ ≫ ·)
    ((sheafCompose J' (forget CommRingCat.{w})).map_id
      ((ringedInverseImage h.geometric).obj R))).trans (Category.comp_id _)
  have he' := he.trans (congrArg (fun j => f'.geometric.L.map j ≫
    (sheafCompose K' (forget CommRingCat.{w})).map a) ht.symm)
  exact (congrArg (fun j => j.hom.app (op W)
    ((f'.geometric.L.map (SecMap J' U (h.geometric.L.obj Y) p)).hom.app (op W) q)) he').trans hu
end HodgeAtoms.Stack
