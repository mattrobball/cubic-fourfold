module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- A comparison between two lifts of an atlas map over isomorphic scheme arrows
gives equality of the dependent pairs, since a scheme has discrete fibres. -/
theorem bigJFixed_atlas_pair
    {V U : Scheme.{u}} {X : SchPseudofunctor.{u}}
    {a : (schemeStack U).toSchPseudofunctor ⟶ X}
    {b : (schemeStack V).toSchPseudofunctor ⟶ X}
    {z p : V ⟶ U}
    (l : SchemeMap z ≫ a ≅ b) (r : SchemeMap p ≫ a ≅ b)
    (s : SchemeMap z ≅ SchemeMap p)
    (hs : l = whiskerRightIso s a ≪≫ r) :
    (⟨z, l⟩ : Σ k : V ⟶ U, SchemeMap k ≫ a ≅ b) = ⟨p, r⟩ := by
  have he : z = p := by
    apply eq_of_schemeStackMap_iso
    rw [schemeStackMap_def, schemeStackMap_def]
    exact s
  subst p
  have hu : s = Iso.refl _ := Iso.ext
    ((subsingleton_strongTrans_hom_schemeStack (C := V) (T := U) _ _).elim _ _)
  have h : l = r := by
    rw [hs, hu]
    apply Iso.ext
    erw [Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp]
  rw [h]

end HodgeAtoms.Stack
