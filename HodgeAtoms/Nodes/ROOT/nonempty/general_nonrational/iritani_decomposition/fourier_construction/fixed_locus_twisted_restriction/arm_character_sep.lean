module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_cells_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_conjugate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_point_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.descent_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_action.api
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.def.stack_layer.group_scheme_action_product_map.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open scoped MonObj
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

variable {S : Scheme.{0}}  (F : FppfSliceStack S)
    {X TX : StackInGroupoids.{0}} (i : StackInGroupoids.Hom (OnBase F).X X)
    (p a : StackInGroupoids.Hom TX X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford (OnBase F).X)
    (hTX : IsDeligneMumford TX)
    (K : D[X])
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)

set_option cleanup.letToHave false in
/-- On a fixed arm, evaluating the ambient descent on the section gives
the weight projector as the kernel of the translation difference. -/
theorem bigJFixed_arm_character_sep :
    let G := splitTorusOver S (ULift.{0} (Fin 1))
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF
    let M := (dmStackDerivedPullback i hX hF).obj K
    let r := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    ∀ (h : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase F)).X TX)
      (b : Cell((groupSchemeActionProduct G.X (OnBase F)).X,X;r.vcomp i,h.vcomp p))
      (y : Cell((groupSchemeActionProduct G.X (OnBase F)).X,X;
        (trivialDmStackGroupAction G F).smul.vcomp i,h.vcomp a))
      (e : EquivariantActionGroupoidDescent S G.X hF (trivialDmStackGroupAction G F)
        ((dmStackDerivedPullback i hX hF).obj K) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)),
    e.descentIso = fixedObstructionDescentIso i h p a r (trivialDmStackGroupAction G F).smul
      b y hX hF hTX hTF K δ →
    ∀ (t : Over.mk (𝟙 S) ⟶ G.X) (s : StackInGroupoids.Hom (OnBase F).X (groupSchemeActionProduct G.X (OnBase F)).X)
      (u : Cell((OnBase F).X,(OnBase F).X;s.vcomp r,𝟙 (OnBase F).X.toSchPseudofunctor)),
    s.vcomp (actFst (G := G.X) (OnBase F).toBase) = (OnBase F).toBase.vcomp (schemeStackMap t.left) →
    (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) - 1)) →
    ∀ ψ : TauCeti.SplitTorus.characterGroup (Fin 1),
    let z := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) _ _
      (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k i)
        (trivialDmStackGroupAction_smul_eq_proj G F).symm) ≪≫ y
    let v := (Bicategory.associator (B := SchPseudofunctor.{0}) s r i).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) u i ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i
    let l := s.vcomp h
    let ep := Bicategory.associator (B := SchPseudofunctor.{0}) s h p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s b.symm ≪≫ v
    let ea := Bicategory.associator (B := SchPseudofunctor.{0}) s h a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s z.symm ≪≫ v
    let θ := dmEtaleDerivedTriangleComparison (X := TX) (S := X) (T := (OnBase F).X) p l i ep hTX hX hF
    let θ₂ := dmEtaleDerivedTriangleComparison (X := TX) (S := X) (T := (OnBase F).X) a l i ea hTX hX hF
    let d := (θ.inv.app K ≫ (dmStackDerivedPullback l hTX hF).map δ.hom ≫ θ₂.hom.app K) - derivedUnitAction (Z := (OnBase F).X) (dmMonomialEndo ((OnBase F).toBase.vcomp (schemeStackMap t.left)) ψ) M
    let π := derivedWeightProjector 1 F hF M e ψ
    π ≫ d = 0 ∧ d ≫ π = 0 ∧ IsIso (d + π) ∧ π ≫ π = π := by
  intro G hTF hGG M r h b y e hd t s u fst ht ψ z v l ep ea θ θ₂ d π
  have hz := bigJFixed_descent_cell hX hF hTX hTF i h p a r _ b y K δ
    (trivialDmStackGroupAction_smul_eq_proj G F)
  have ha := (congrArg (fun x => (x ≪≫ dmStackDerivedPullbackEqualityAppIso _ r
      (trivialDmStackGroupAction_smul_eq_proj G F) hF hTF M).hom) hd).trans hz
  let c := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G.X (OnBase F)).X) (S := (OnBase F).X) (T := (OnBase F).X) r s (𝟙 (OnBase F).X.toSchPseudofunctor) u hTF hF hF ≪≫
    dmDerivedPullbackIdentityIso (OnBase F).X hF
  have hi := bigJFixed_point_character F hF M e s c t fst ht ψ
  have he : d = bigJFixed_pointAction F hF M e s c - derivedUnitAction (Z := (OnBase F).X) (dmMonomialEndo ((OnBase F).toBase.vcomp (schemeStackMap t.left)) ψ) M := by
    unfold d
    rw [bigJFixed_pointAction_eq, trivialActionDescentAut_def 1 F hF M e]
    erw [ha]
    exact congrArg (fun x => x - derivedUnitAction (Z := (OnBase F).X) (dmMonomialEndo ((OnBase F).toBase.vcomp (schemeStackMap t.left)) ψ) M)
      (bigJFixed_section_conjugate (X := X) (F := (OnBase F).X) (TX := TX)
        (TF := (groupSchemeActionProduct G.X (OnBase F)).X) hX hF hTX hTF i h p a r s u b z K δ)
  rw [he]
  refine ⟨hi.1, hi.2.1, hi.2.2, ?_⟩
  let W := mkSplitTorusWeightSummandsObjData 1 F hF M e
  unfold π
  rw [← W.split_r_i, Category.assoc, ← Category.assoc (W.split ψ).i,
    (W.split ψ).retract, Category.id_comp]
end HodgeAtoms.Stack
