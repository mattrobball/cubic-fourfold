module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.native_domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_projections

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.coordinate_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.coordinate_iso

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
theorem normalPostDomain {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    (α : Pic ⟶ Pic') (he : (map (totalStackMorphism α)).IsEquivalence) :
    (map (scalarDomainMorphism (R := RR(Base)) α)).IsEquivalence := by
  let A := scalarProdSnd (RR(Base)) Fbig
  let P := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1} A (totalStackProj Pic))
  let Q := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1} A (totalStackProj Pic'))
  let T := Pseudofunctor.CoGrothendieck.forget (totalStack Pic) ⋙ Over.forget Base
  let U := Pseudofunctor.CoGrothendieck.forget (totalStack Pic') ⋙ Over.forget Base
  let E := map (totalStackMorphism α)
  let D := map (scalarDomainMorphism (R := RR(Base)) α)
  have hD : D ⋙ Q = P ⋙ E := (normalPostProjections α).2
  have hE : E ⋙ U = T := rfl
  obtain ⟨hp, hm, ho⟩ := nativeActionDomain_coordinates (totalStackProj Pic)
  obtain ⟨hq, hn, ht⟩ := nativeActionDomain_coordinates (totalStackProj Pic')
  obtain ⟨S,h,hs⟩ := equivalence_of_section_coordinates_over P Q T U E hE
    (fun a => a.fiber.fst.1.as.down) (fun b => b.fiber.fst.1.as.down) hm hn ho ht
  let i := eqToIso (h.trans hD.symm)
  obtain ⟨j,_⟩ := iso_of_section_coordinates Q U (fun b => b.fiber.fst.1.as.down)
    hn S.functor D i (P ⋙ T) (fun a => a.fiber.fst.1.as.down)
    (fun a => (hs a).choose) (fun _ => rfl) (fun a => (hs a).choose_spec)
    (fun _ => rfl) (by
      intro a
      simp only [i, eqToIso.hom, eqToHom_app, eqToHom_map])
  exact Functor.isEquivalence_of_iso j

end HodgeAtoms.Stack
