module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restriction_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_coefficient
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))



/-- Pasting the pullbacks around a section preserved by a curve self-map. -/
theorem bigJFixed_node_paste {S U : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (hU : IsDeligneMumford U) (hS : IsDeligneMumford S) (hY : IsDeligneMumford (schemeStack Y))
    (F : StackInGroupoids.Hom U (schemeStack Y)) (k : StackInGroupoids.Hom U U)
    {G : StackInGroupoids.Hom U (schemeStack Y)} (ε : Cell(U,schemeStack Y; k.vcomp F,G))
    (z : StackInGroupoids.Hom S U) (n : Cell(S,U; z,z.vcomp k))
    {v : StackInGroupoids.Hom S (schemeStack Y)} (θ : Cell(S,schemeStack Y; z.vcomp F,v))
    (Z : D[schemeStack Y])
    (θ' : Cell(S,schemeStack Y; z.vcomp G,v)) :
    let L := (dmDerivedPullbackCompIso F z hY hU hS).symm ≪≫ dmEtaleDerivedTwoMorphism hY hS θ
    let E := (dmDerivedPullbackCompIso G z hY hU hS).symm ≪≫ dmEtaleDerivedTwoMorphism hY hS θ'
    let C := (dmDerivedPullbackCompIso F k hY hU hU).symm ≪≫ dmEtaleDerivedTwoMorphism hY hU ε
    let s := dmEtaleDerivedTwoMorphism hU hS n ≪≫ dmDerivedPullbackCompIso k z hU hU hS
    L.hom.app Z = s.hom.app _ ≫ (dmStackDerivedPullback z hU hS).map (C.hom.app Z) ≫ E.hom.app Z := by
  intro L E C s
  have ht : θ = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n F ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) z k F ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) z ε ≪≫ θ' := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro i
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext q
    exact HodgeAtoms.schemeStack_hom_subsingleton i _ _
  have hl := dmDerivedPullbackCompIso_whiskerLeft_app hY hU hS z ε Z
  have hr := dmDerivedPullbackCompIso_whiskerRight_app hY hU hS F n Z
  have ha := dmDerivedPullbackCompIso_assoc_app hY hU hU hS F k z Z
  simp only [L,E,s,C,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,Functor.map_comp]
  rw [ht,dmEtaleDerivedTwoMorphism_trans_app,dmEtaleDerivedTwoMorphism_trans_app,
    dmEtaleDerivedTwoMorphism_trans_app]
  exact bigJFixed_restriction_pasting
    ((dmDerivedPullbackCompIso F z hY hU hS).app Z)
    ((dmDerivedPullbackCompIso F (z.vcomp k) hY hU hS).app Z)
    ((dmDerivedPullbackCompIso (k.vcomp F) z hY hU hS).app Z)
    ((dmStackDerivedPullback z hU hS).mapIso ((dmDerivedPullbackCompIso F k hY hU hU).app Z))
    ((dmDerivedPullbackCompIso G z hY hU hS).app Z)
    _ _ _ _ _ _ _ hr ha hl

end HodgeAtoms.Stack
