module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_section_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_arrows
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_action_result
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
    (K L : D[X])
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
    (ε : (dmStackDerivedPullback p hX hTX).obj L ≅ (dmStackDerivedPullback a hX hTX).obj L)
    (f : K ⟶ L)

set_option cleanup.letToHave false in
/-- Evaluate two restricted descents on one section, retaining the group
coordinate and the compatibility of their projection. -/
theorem bigJFixed_arm_pair {T : Over S} (fstX : StackInGroupoids.Hom TX (schemeStack T.left))
    (hf : (dmStackDerivedPullback p hX hTX).map f ≫ ε.hom =
      δ.hom ≫ (dmStackDerivedPullback a hX hTX).map f) :
    let G := splitTorusOver S (ULift.{0} (Fin 1))
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF
    let M := (dmStackDerivedPullback i hX hF).obj K
    let r := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    ∀ (ρ : G.X ⟶ T) (h : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase F)).X TX)
      (_hfst : h.vcomp fstX = (actFst (G := G.X) (OnBase F).toBase).vcomp (schemeStackMap ρ.left))
      (b : Cell((groupSchemeActionProduct G.X (OnBase F)).X,X;r.vcomp i,h.vcomp p))
      (y : Cell((groupSchemeActionProduct G.X (OnBase F)).X,X;
        (trivialDmStackGroupAction G F).smul.vcomp i,h.vcomp a))
      (e : EquivariantActionGroupoidDescent S G.X hF (trivialDmStackGroupAction G F)
        ((dmStackDerivedPullback i hX hF).obj K) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)),
    e.descentIso = fixedObstructionDescentIso i h p a r (trivialDmStackGroupAction G F).smul
      b y hX hF hTX hTF K δ →
    ∀ (e' : EquivariantActionGroupoidDescent S G.X hF (trivialDmStackGroupAction G F)
        ((dmStackDerivedPullback i hX hF).obj L) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)),
    e'.descentIso = fixedObstructionDescentIso i h p a r (trivialDmStackGroupAction G F).smul
      b y hX hF hTX hTF L ε →
    ∀ t : Over.mk (𝟙 S) ⟶ G.X,
    (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) - 1)) →
    ArmActionResult F i p a hX hF hTX K L δ ε f fstX ρ t (derivedWeightProjector 1 F hF M e 1) := by
  intro G hTF hGG M r ρ h hfst b y e hd e' he t ht
  obtain ⟨l,ep,ea,hl,sep⟩ := bigJFixed_arm_section_lift F i p a hX hF hTX fstX ρ h hfst b y t ht
  refine ⟨l,ep,ea,hl,?_⟩
  intro θ θ₂ u₁ v₁ H
  let W := mkSplitTorusWeightSummandsObjData 1 F hF (H.obj L) e'
  refine ⟨_, W.split 1, bigJFixed_split_difference u₁ (derivedWeightProjector 1 F hF M e 1) v₁ _ (H.map f) (W.split 1) (W.split_r_i 1) ?_ ?_ ?_⟩
  · exact sep K δ e hd
  · exact sep L ε e' he
  · rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id]
    exact congrArg (· - H.map f) (bigJFixed_translateSquare
      (P := dmStackDerivedPullback p hX hTX) (A := dmStackDerivedPullback a hX hTX)
      (dmStackDerivedPullback l hTX hF) θ θ₂ δ ε f hf)
end HodgeAtoms.Stack
