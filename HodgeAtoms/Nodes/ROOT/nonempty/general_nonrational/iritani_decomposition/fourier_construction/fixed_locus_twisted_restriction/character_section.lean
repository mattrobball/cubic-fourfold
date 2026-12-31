module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_character_sep
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_arrows
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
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
set_option cleanup.letToHave false in
/-- The lifted torus section and comparison cells work simultaneously
for every descent restricted along the same action square. -/
theorem bigJFixed_character_section {T : Over S} (fstX : StackInGroupoids.Hom TX (schemeStack T.left)) :
    let G := splitTorusOver S (ULift.{0} (Fin 1))
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF
    let r := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    ∀ (ρ : G.X ⟶ T) (h : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase F)).X TX)
      (_hfst : h.vcomp fstX = (actFst (G := G.X) (OnBase F).toBase).vcomp (schemeStackMap ρ.left))
      (b : Cell((groupSchemeActionProduct G.X (OnBase F)).X,X;r.vcomp i,h.vcomp p))
      (y : Cell((groupSchemeActionProduct G.X (OnBase F)).X,X;
        (trivialDmStackGroupAction G F).smul.vcomp i,h.vcomp a)),
    ∀ t : Over.mk (𝟙 S) ⟶ G.X,
    (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) - 1)) →
    ∃ (l : StackInGroupoids.Hom (OnBase F).X TX)
      (ep : Cell((OnBase F).X,X;l.vcomp p,i))
      (ea : Cell((OnBase F).X,X;l.vcomp a,i)),
    l.vcomp fstX = (OnBase F).toBase.vcomp (schemeStackMap (t.left ≫ ρ.left)) ∧
    let θ := dmEtaleDerivedTriangleComparison (X := TX) (S := X) (T := (OnBase F).X) p l i ep hTX hX hF
    let θ₂ := dmEtaleDerivedTriangleComparison (X := TX) (S := X) (T := (OnBase F).X) a l i ea hTX hX hF
    ∀ (K : D[X]) (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
      (e : EquivariantActionGroupoidDescent S G.X hF (trivialDmStackGroupAction G F)
        ((dmStackDerivedPullback i hX hF).obj K) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)),
    e.descentIso = fixedObstructionDescentIso i h p a r (trivialDmStackGroupAction G F).smul
      b y hX hF hTX hTF K δ →
    ∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1),
    let d := (θ.inv.app K ≫ (dmStackDerivedPullback l hTX hF).map δ.hom ≫ θ₂.hom.app K) -
      derivedUnitAction (Z := (OnBase F).X) (dmMonomialEndo ((OnBase F).toBase.vcomp (schemeStackMap t.left)) χ) ((dmStackDerivedPullback i hX hF).obj K)
    let π := derivedWeightProjector 1 F hF ((dmStackDerivedPullback i hX hF).obj K) e χ
    π ≫ d = 0 ∧ d ≫ π = 0 ∧ IsIso (d + π) ∧ π ≫ π = π := by
  intro G hTF hGG r ρ h hfst b y t ht
  obtain ⟨s,hs,fst⟩ := bigJFixed_point_section (OnBase F) G.X t
  let u : Cell((OnBase F).X,(OnBase F).X;s.vcomp r,𝟙 (OnBase F).X.toSchPseudofunctor) := eqToIso hs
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
  refine ⟨l,ep,ea,?_,?_⟩
  · have assoc {A B C D : StackInGroupoids.{0}} (x : StackInGroupoids.Hom A B)
        (y : StackInGroupoids.Hom B C) (w : StackInGroupoids.Hom C D) :
        (x.vcomp y).vcomp w = x.vcomp (y.vcomp w) :=
      Category.assoc (obj := StackInGroupoids.{0}) x y w
    change s.vcomp (actFst (G := G.X) (OnBase F).toBase) = _ at fst
    dsimp only [l]
    rw [assoc, hfst, ← assoc s, fst, schemeStackMap_comp_eq, assoc]
  intro θ θ₂ K δ e hd
  exact bigJFixed_arm_character_sep F i p a hX hF hTX K δ h b y e hd t s u fst ht
end HodgeAtoms.Stack
