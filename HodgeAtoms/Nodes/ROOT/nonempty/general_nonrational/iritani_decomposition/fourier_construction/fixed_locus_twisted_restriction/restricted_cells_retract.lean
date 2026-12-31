module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.descent_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_point_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_action.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_descent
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

variable {S : Scheme.{0}} {T : Over S} (F : FppfSliceStack S)
    {X TX : StackInGroupoids.{0}} (i : StackInGroupoids.Hom (OnBase F).X X)
    (p a : StackInGroupoids.Hom TX X)
    (f : StackInGroupoids.Hom TX (schemeStack T.left))
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford (OnBase F).X)
    (hTX : IsDeligneMumford TX)
    (K : D[X])
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)

/-- Retain the section and both comparison cells in the ordered splitting,
so that they can be compared after forgetting the map to the target. -/
theorem bigJFixed_restricted_cells_retract :
    let G := splitTorusOver S (ULift.{0} (Fin 1))
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF
    let M := (dmStackDerivedPullback i hX hF).obj K
    let r := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    ∀ (ρ : G.X ⟶ T)
      (h : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase F)).X TX)
      (_hf : h.vcomp f = (actFst (G := G.X) (OnBase F).toBase).vcomp (schemeStackMap ρ.left))
      (b : Cell((groupSchemeActionProduct G.X (OnBase F)).X,X;r.vcomp i,h.vcomp p))
      (y : Cell((groupSchemeActionProduct G.X (OnBase F)).X,X;
        (trivialDmStackGroupAction G F).smul.vcomp i,h.vcomp a))
      (e : EquivariantActionGroupoidDescent S G.X hF (trivialDmStackGroupAction G F)
        ((dmStackDerivedPullback i hX hF).obj K) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)),
    e.descentIso = fixedObstructionDescentIso i h p a r (trivialDmStackGroupAction G F).smul
      b y hX hF hTX hTF K δ →
    ∀ (W : SplitTorusWeightSummandsObjData 1 F hF M e)
      {N : D[(OnBase F).X]} (_β : N ≅ W.summand 1) (t : Over.mk (𝟙 S) ⟶ G.X),
    (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) - 1)) →
    ∀ {U : StackInGroupoids.{0}} (hU : IsDeligneMumford U) (q : StackInGroupoids.Hom U (OnBase F).X),
    let L := dmStackDerivedPullback q hF hU
    let V := (dmStackDerivedPullback (q.vcomp i) hX hU).obj K
    let cmp := (dmDerivedPullbackCompIso i q hX hF hU).app K
    ∃ (s : StackInGroupoids.Hom (OnBase F).X (groupSchemeActionProduct G.X (OnBase F)).X)
      (u : Cell((OnBase F).X,(OnBase F).X;s.vcomp r,𝟙 (OnBase F).X.toSchPseudofunctor)),
    s.vcomp (actFst (G := G.X) (OnBase F).toBase) = (OnBase F).toBase.vcomp (schemeStackMap t.left) ∧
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
    let j := q.vcomp l
    let jp := Bicategory.associator (B := SchPseudofunctor.{0}) q l p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q ep ≪≫ @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (q.vcomp i)
    let ja := Bicategory.associator (B := SchPseudofunctor.{0}) q l a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q ea ≪≫ @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (q.vcomp i)
    j.vcomp f =
      (q.vcomp (OnBase F).toBase).vcomp (schemeStackMap (t.left ≫ ρ.left)) ∧
    let θ := dmEtaleDerivedTriangleComparison (X := TX) (S := X) p j (q.vcomp i) jp hTX hX hU
    let θ₂ := dmEtaleDerivedTriangleComparison (X := TX) (S := X) a j (q.vcomp i) ja hTX hX hU
    let d := (θ.inv.app K ≫ (dmStackDerivedPullback j hTX hU).map δ.hom ≫ θ₂.hom.app K) - 𝟙 _
    ∃ P : Retract (L.obj N) V,
      P.r ≫ P.i = cmp.hom ≫ L.map (derivedWeightProjector 1 F hF M e 1) ≫ cmp.inv ∧
      P.i ≫ d = 0 ∧ d ≫ P.r = 0 ∧ IsIso (d + P.r ≫ P.i) := by
  intro G hTF hGG M r ρ h hf b y e hd W N β t ht U hU q L V cmp
  let z := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
    (F := (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor)
    (G := X.toSchPseudofunctor)) _ _
    (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k i)
      (trivialDmStackGroupAction_smul_eq_proj G F).symm) ≪≫ y
  have hz := bigJFixed_descent_cell hX hF hTX hTF i h p a r _ b y K δ
    (trivialDmStackGroupAction_smul_eq_proj G F)
  have ha := (congrArg (fun x => (x ≪≫ dmStackDerivedPullbackEqualityAppIso _ r
      (trivialDmStackGroupAction_smul_eq_proj G F) hF hTF M).hom) hd).trans hz
  obtain ⟨s,hs,fst⟩ := bigJFixed_point_section (OnBase F) G.X t
  let u : Cell((OnBase F).X,(OnBase F).X;s.vcomp r,𝟙 (OnBase F).X.toSchPseudofunctor) :=
    @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := (OnBase F).X.toSchPseudofunctor)
      (G := (OnBase F).X.toSchPseudofunctor)) _ _ hs
  let c := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G.X (OnBase F)).X) (S := (OnBase F).X) (T := (OnBase F).X) r s (𝟙 (OnBase F).X.toSchPseudofunctor) u hTF hF hF ≪≫
    dmDerivedPullbackIdentityIso (OnBase F).X hF
  have hP := bigJFixed_pull_point_retract F hF M e W β t s c fst ht hU q cmp
  have he := bigJFixed_section_transport hX hF hTX hTF hU i h p a r s u b z q K δ
  refine ⟨s,u,fst,?_⟩
  intro z₁ v l ep ea j jp ja
  let θ := dmEtaleDerivedTriangleComparison (X := TX) (S := X) p j (q.vcomp i) jp hTX hX hU
  let θ₂ := dmEtaleDerivedTriangleComparison (X := TX) (S := X) a j (q.vcomp i) ja hTX hX hU
  constructor
  · have assoc {A B C D : StackInGroupoids.{0}} (x : StackInGroupoids.Hom A B)
        (y : StackInGroupoids.Hom B C) (w : StackInGroupoids.Hom C D) :
        (x.vcomp y).vcomp w = x.vcomp (y.vcomp w) :=
      Category.assoc (obj := StackInGroupoids.{0}) x y w
    change s.vcomp (actFst (G := G.X) (OnBase F).toBase) = _ at fst
    dsimp only [j,l]
    rw [assoc, assoc, hf, ← assoc s, fst,
      schemeStackMap_comp_eq, assoc, assoc q]
  · have : L.Additive := dmStackDerivedPullback_additive q hF hU
    have eq : cmp.hom ≫ L.map (bigJFixed_pointAction F hF M e s c - 𝟙 _) ≫ cmp.inv =
        (θ.inv.app K ≫ (dmStackDerivedPullback j hTX hU).map δ.hom ≫ θ₂.hom.app K) - 𝟙 _ := by
      rw [L.map_sub, L.map_id, Preadditive.sub_comp, Preadditive.comp_sub]
      congr 1
      · rw [bigJFixed_pointAction_eq, trivialActionDescentAut_def 1 F hF M e]
        erw [ha]
        exact he.symm
      · exact (congrArg (cmp.hom ≫ ·) (Category.id_comp cmp.inv)).trans cmp.hom_inv_id
    rw [eq] at hP
    exact hP
end HodgeAtoms.Stack
