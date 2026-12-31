module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_expand
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translate_conjugate
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.action_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_transport
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


set_option cleanup.letToHave false in
/-- Restrict the character summand across a projection with
specified comparison cells on both faces of the action. -/
theorem bigJFixed_character_restrict {X Z W U : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (hW : IsDeligneMumford W) (hU : IsDeligneMumford U)
    (p a : StackInGroupoids.Hom Z X) (j : StackInGroupoids.Hom W Z)
    (τ : StackInGroupoids.Hom W X) (ep : Cell(W,X;j.vcomp p,τ)) (ea : Cell(W,X;j.vcomp a,τ))
    (w : StackInGroupoids.Hom U W) (k : StackInGroupoids.Hom U Z)
    (r : StackInGroupoids.Hom U X) (c : Cell(U,X;w.vcomp τ,r)) (α : Cell(U,Z;k,w.vcomp j))
    (jp : Cell(U,X;k.vcomp p,r)) (ja : Cell(U,X;k.vcomp a,r))
    (hp : jp = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α p ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w j p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ep ≪≫ c)
    (ha : ja = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α a ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w j a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ea ≪≫ c)
    (K : D[X]) (δ : (dmStackDerivedPullback p hX hZ).obj K ≅ (dmStackDerivedPullback a hX hZ).obj K) 
    {S : Scheme.{0}}
    (f : StackInGroupoids.Hom W (schemeStack (splitTorusOver S (ULift.{0} (Fin 1))).X.left))
    (g : StackInGroupoids.Hom U (schemeStack (splitTorusOver S (ULift.{0} (Fin 1))).X.left))
    (hg : w.vcomp f = g) (χ : TauCeti.SplitTorus.characterGroup (Fin 1))
    {N : D[W]} (P : Retract N ((dmStackDerivedPullback τ hX hW).obj K)) :
    let cmp := (dmEtaleDerivedTriangleComparison τ w r c hW hX hU).symm.app K
    let u := (dmEtaleDerivedTriangleComparison p j τ ep hZ hX hW).inv.app K ≫
      (dmStackDerivedPullback j hZ hW).map δ.hom ≫
      (dmEtaleDerivedTriangleComparison a j τ ea hZ hX hW).hom.app K
    let t := (dmEtaleDerivedTriangleComparison p k r jp hZ hX hU).inv.app K ≫
      (dmStackDerivedPullback k hZ hU).map δ.hom ≫
      (dmEtaleDerivedTriangleComparison a k r ja hZ hX hU).hom.app K

    bigJFixed_spectral_retract
      (u - derivedUnitAction (Z := W) (dmMonomialEndo f χ) ((dmStackDerivedPullback τ hX hW).obj K)) P →
    bigJFixed_spectral_retract
      (t - derivedUnitAction (Z := U) (dmMonomialEndo g χ) ((dmStackDerivedPullback r hX hU).obj K))
      ((P.map (dmStackDerivedPullback w hW hU)).trans cmp.symm.retract) := by
  intro cmp u t h
  have he : t = cmp.hom ≫ (dmStackDerivedPullback w hW hU).map u ≫ cmp.inv :=
    bigJFixed_action_restriction hX hZ hW hU p a j τ ep ea w k r c α jp ja hp ha K δ
  have hs := bigJFixed_spectral_transport _ cmp _ (bigJFixed_character_pull w hW hU f g hg χ P u h)
  rw [Preadditive.sub_comp,Preadditive.comp_sub,← he] at hs
  erw [derivedUnitAction_naturality (σ := dmMonomialEndo g χ) cmp.inv, cmp.hom_inv_id_assoc] at hs
  exact hs

end HodgeAtoms.Stack
