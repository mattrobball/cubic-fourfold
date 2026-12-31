module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_retract
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_descent
import HodgeAtoms.Nodes.def.stack_layer.group_scheme_action_product_map.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_fixed_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_hc
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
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

variable {S : Scheme.{0}} {T : Grp (Over S)}
    (F X : FppfSliceStack S) (i : StackOver.Hom (OnBase F) (OnBase X))
    (act : DmStackGroupAction (G := T.X) (OnBase X).X (OnBase X).toBase)
    {aX : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
    (fix : Cell((groupSchemeActionProduct T.X (OnBase F)).X,(OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
      (groupSchemeActionProductMap T.X i).left.vcomp aX))
    (θX : Cell((groupSchemeActionProduct T.X (OnBase X)).X,(OnBase X).X;aX,act.smul))
    (hX : IsDeligneMumford (OnBase X).X) (hF : IsDeligneMumford (OnBase F).X)
    (hTX : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase X)).X)
    (K : D[(OnBase X).X])
    (δ : (dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) hX hTX).obj K ≅
      (dmStackDerivedPullback act.smul hX hTX).obj K)

set_option cleanup.letToHave false in
/-- With the prestable comparison for the same pair of cells, the ordered fixed complex splits off the ambient complex. The action at the
chosen torus point minus the identity vanishes in both directions on this
summand and is invertible after adding its projector. -/
theorem bigJFixed_nocut_projector :
    let G := splitTorusOver S (ULift.{0} (Fin 1))
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF
    let M := (dmStackDerivedPullback i.left hX hF).obj K
    ∀ (ρ : G.X ⟶ T.X)
      (e : EquivariantActionGroupoidDescent S G.X hF (trivialDmStackGroupAction G F)
        ((dmStackDerivedPullback i.left hX hF).obj K) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)),
    @IsChangeGroupDescent S G T ρ F X i act aX fix θX hX hF hTX hTF K
      δ
      e.descentIso →
    ∀ (W : SplitTorusWeightSummandsObjData 1 F hF M e)
      {N : D[(OnBase F).X]} (_β : N ≅ W.summand 1) (t : Over.mk (𝟙 S) ⟶ G.X),
    (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) - 1)) →
    ∀ {U : StackOver S} (hU : IsDeligneMumford U.X) (q : StackOver.Hom U (OnBase F))
      {B : StackInGroupoids.{0}}
    {g p : StackInGroupoids.Hom (OnBase X).X B}
    (ψ : Cell((OnBase X).X,B;g,p))
    (hi : act.smul.vcomp p = (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)).vcomp p)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase X))
    (hT : IsSplitTorusOver T)
    (hu : ∀ (V : Scheme.{0}) (y : (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩),
      y.fst.down.as = y.fst.down.as ≫ T.X.hom ≫ (MonObj.one (X := T.X)).left →
        ∃ e, cellAt (fix ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
          (groupSchemeActionProductMap T.X i).left θX).hom ⟨op V⟩ y = eqToHom e)
    (hs : ((groupSchemeActionProductMap T.X q).left.vcomp (groupSchemeActionProductMap T.X i).left).vcomp act.smul =
          ((groupSchemeActionProductMap T.X q).left.vcomp (groupSchemeActionProductMap T.X i).left).vcomp
            (groupSchemeActionProjectionPseudofunctor T.X (OnBase X))),
    let c : Cell((groupSchemeActionProduct T.X (OnBase X)).X,B;
        (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)).vcomp g, act.smul.vcomp g) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) ψ ≪≫
      eqToIso hi.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) act.smul ψ.symm
    let L := dmStackDerivedPullback q.left hF hU
    let V := (dmStackDerivedPullback (q.left.vcomp i.left) hX hU).obj K
    let cmp := (dmDerivedPullbackCompIso i.left q.left hX hF hU).app K
    ∃ (j : StackInGroupoids.Hom U.X (groupSchemeActionProduct T.X (OnBase X)).X)
      (jp : Cell(U.X,(OnBase X).X;j.vcomp (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)),q.left.vcomp i.left))
      (ja : Cell(U.X,(OnBase X).X;j.vcomp act.smul,q.left.vcomp i.left)),
    j.vcomp (actFst (G := T.X) (OnBase X).toBase) =
      (q.left.vcomp (OnBase F).toBase).vcomp (schemeStackMap (t.left ≫ ρ.left)) ∧
    (Pseudofunctor.StrongTrans.associator j (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) g).inv ≫ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) jp g).hom =
      j ◁ c.hom ≫ (Pseudofunctor.StrongTrans.associator j act.smul g).inv ≫ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ja g).hom ∧
    let θ := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct T.X (OnBase X)).X) (S := (OnBase X).X) (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) j (q.left.vcomp i.left) jp hTX hX hU
    let θ₂ := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct T.X (OnBase X)).X) (S := (OnBase X).X) act.smul j (q.left.vcomp i.left) ja hTX hX hU
    let d := (θ.inv.app K ≫ (dmStackDerivedPullback j hTX hU).map δ.hom ≫ θ₂.hom.app K) - 𝟙 _
    ∃ P : Retract (L.obj N) V,
      P.r ≫ P.i = cmp.hom ≫ L.map (derivedWeightProjector 1 F hF M e 1) ≫ cmp.inv ∧
      P.i ≫ d = 0 ∧ d ≫ P.r = 0 ∧ IsIso (d + P.r ≫ P.i) := by
  intro G hTF hGG M ρ e hd W N β t ht U hU q B g p ψ hi hSep hT hu hs c L V cmp
  obtain ⟨s,u,_,hf,P,hproj,hl,hr,hiso⟩ :=
    bigJFixed_nocut_fixed_cells (T := T) F X i act fix θX hX hF hTX K δ ρ e hd W β t ht hU q.left
  have hc := bigJFixed_nocut_hc (G := G) (T := T) F X i act fix θX ρ q s u ψ hi hX hSep hT hu hs
  exact ⟨_,_,_,hf,hc,P,hproj,hl,hr,hiso⟩

end HodgeAtoms.Stack
