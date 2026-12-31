module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_restrict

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

local notation "Id(" U ")" => Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor U)
local notation "L(" f ")" => Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f
local notation "R(" h "," f ")" => Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h f


variable {S : Scheme.{0}}
local notation "X" => (schemeStack S)

/-- Under the identification of the translated target with the original one the coefficient is the pullback of the given endomorphism. -/
theorem bigJFixed_single_coefficient {T U P : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hT : IsDeligneMumford T) (hU : IsDeligneMumford U)
    (p a : StackInGroupoids.Hom T X) (i : StackInGroupoids.Hom U T)
    {F : StackInGroupoids.Hom U X} (u : Cell(U,X;i.vcomp p,F)) (v : Cell(U,X;i.vcomp a,F))
    (K : D[X]) (α : (dmStackDerivedPullback a hX hT).obj K ⟶ (dmStackDerivedPullback p hX hT).obj K)
    (b : (dmStackDerivedPullback F hX hU).obj K ⟶ (dmStackDerivedPullback F hX hU).obj K)
    (hb : bigJFixed_target_coefficient hX hT hU p a i u v K α b)
    (hP : IsDeligneMumford P) (l : StackInGroupoids.Hom P U) (j : StackInGroupoids.Hom P T)
    (e : Cell(P,T;j,l.vcomp i))
    {G : StackInGroupoids.Hom P X} (u' : Cell(P,X;j.vcomp p,l.vcomp F)) (v' : Cell(P,X;j.vcomp a,G))
    (χ : (dmStackDerivedPullback G hX hP).obj K ⟶ (dmStackDerivedPullback (l.vcomp F) hX hP).obj K)
    (hχ : bigJFixed_target_coefficient hX hT hP p a j u' v' K α χ)
    (θ : Cell(P,X;G,l.vcomp F)) :
    let t := dmDerivedPullbackCompIso F l hX hU hP
    χ = (dmEtaleDerivedTwoMorphism hX hP θ).hom.app K ≫
      t.hom.app K ≫ (dmStackDerivedPullback l hU hP).map b ≫ t.inv.app K := by
  intro t
  have hx := bigJFixed_target_restrict hX hT hU p a i u v K α b hb hP l j e u' v' χ hχ
    (Iso.refl _) θ.symm
  have ht := dmEtaleDerivedTwoMorphism_symm_hom_app hX hP θ.symm K
  simp only [Iso.trans_inv,Iso.trans_hom,Iso.symm_inv,Iso.symm_hom,NatTrans.comp_app,
    dmEtaleDerivedTwoMorphism_refl_app,Category.assoc,Category.comp_id,← ht] at hx
  exact hx

end HodgeAtoms.Stack
