module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import TauCeti.CategoryTheory.Adjunction.Mates

public section

open CategoryTheory CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

theorem chartSquare_transpose_comp {C D E : Type*} [Category C] [Category D] [Category E]
    {F : C ⥤ D} {G : D ⥤ C} {L : D ⥤ E} {R : E ⥤ D}
    (a : F ⊣ G) (b : L ⊣ R) {X : C} {Y : D} {Z : E}
    (i : F.obj X ⟶ Y) (j : L.obj Y ⟶ Z) :
    a.homEquiv _ _ i ≫ G.map (b.homEquiv _ _ j) =
      (a.comp b).homEquiv _ _ (L.map i ≫ j) := by
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, b.homEquiv_naturality_left,
    a.homEquiv_naturality_right]

universe w

set_option backward.isDefEq.respectTransparency false in
theorem chartSquare_ring_transpose
    {C D C' D' : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
    (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
    (e : RingedToposMorphism.Iso (f.comp g) (h.comp f')) :
    let U := sheafCompose J (forget CommRingCat.{w})
    let V := sheafCompose K (forget CommRingCat.{w})
    let U' := sheafCompose J' (forget CommRingCat.{w})
    let V' := sheafCompose K' (forget CommRingCat.{w})
    (U.map ((RingedToposMorphism.ringedInverseDirectAdjunction h.geometric).homEquiv _ _ h.structureMap) ≫
      h.geometric.R.map (U'.map ((RingedToposMorphism.ringedInverseDirectAdjunction
        f'.geometric).homEquiv _ _ f'.structureMap))) ≫
      e.toGeometricIso.beta.inv.app (V'.obj S') =
    U.map ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv _ _ f.structureMap) ≫
      f.geometric.R.map (V.map ((RingedToposMorphism.ringedInverseDirectAdjunction
        g.geometric).homEquiv _ _ g.structureMap)) := by
  intro U V U' V'
  have he := congrArg V'.map (RingedToposMorphism.squareBaseRingMap f f' h g e).2
  rw [Functor.map_comp, Functor.map_comp, squareBaseRingMap_forget f f' h g e,
    Category.assoc] at he
  have hh := chartSquare_transpose_comp h.geometric.adj f'.geometric.adj
    (U'.map h.structureMap) (V'.map f'.structureMap)
  have hf := chartSquare_transpose_comp f.geometric.adj g.geometric.adj
    (V.map f.structureMap) (V'.map g.structureMap)
  have hm := Adjunction.homEquiv_conjugateEquiv (h.comp f').geometric.adj
    (f.comp g).geometric.adj e.toGeometricIso.alpha.hom
    (f'.geometric.L.map (U'.map h.structureMap) ≫ V'.map f'.structureMap)
  have hb : e.toGeometricIso.beta.inv =
      conjugateEquiv (h.comp f').geometric.adj (f.comp g).geometric.adj e.toGeometricIso.alpha.hom := by
    rw [geometricIso_beta_eq_conjugate]
    rfl
  dsimp only [U, V, U', V']
  rw [RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget,
    RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget,
    RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget,
    RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget, hb]
  exact (congrArg (fun a => a ≫ (conjugateEquiv (h.comp f').geometric.adj (f.comp g).geometric.adj e.toGeometricIso.alpha.hom).app (V'.obj S')) hh).trans (hm.trans
    ((congrArg ((f.comp g).geometric.adj.homEquiv (U.obj R) (V'.obj S')) he.symm).trans hf.symm))

end HodgeAtoms.Stack
