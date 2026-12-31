module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_normal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_node_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_carry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_character
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans ZeroObject

namespace HodgeAtoms.Stack

set_option quotPrecheck false
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] degreeStableMapProperty_isClosed
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "pr[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory
local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p
local notation "atQ(" j "," p ")" =>
  @CategoryStruct.comp (Over (schemeStack base)) inferInstance _ _ _ j p
local notation "Tr" => (splitTorusOver base (ULift.{0} (Fin 1))).X
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] stackFiniteLocallyFree_toEtale

seal dmStackDerivedPullback in
/-- The nodes of an ordered gluing on a test stack. For every arm the common value at the
attaching point, its two cells, the pulled node operator with its node action, and at every
nonzero character a spectral summand whose dual is the single module of the pulled normal weight. -/
theorem bigJFixed_series_nodes {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    {Y F : SmoothProjectiveComplexVariety}
    (hY : IsDeligneMumford (schemeStack Y.scheme))
    (K : D[schemeStack Y.scheme]) {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
    (hW : IsDeligneMumford GP(J,Y))
    (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act hY hW).obj (complexDual K) ⟶
      (dmStackDerivedPullback pr[J,Y] hY hW).obj (complexDual K))
    (f : F.over ⟶ Y.over) {n m h₀ : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h₀ → Fin m)
    (d : H₂(F)) (β : Fin n → H₂(Y)) (total : H₂(Y)) (X : FppfSliceStack base)
    (p : X.val ⟶ Degree(F, m+1, d))
    (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
    (gl : X.val ⟶ Degree(Y, h₀+1, total))
    (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 base) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
    (lift : ∀ (U : Over base) j,
      MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
    (glued : bigJFixed_isOrderedGluing f u σ d β total X p q gl tag lift)
    (ι : StackOver.Hom Q (OnBase X)) (z₀ : Over.mk (𝟙 base) ⟶ Tr)
    (l : (dmStackDerivedPullback (schemeStackMap f.left) hY (schemeStack_isDeligneMumford F.scheme)).obj (complexDual K) ⟶
      (dmStackDerivedPullback (schemeStackMap f.left) hY (schemeStack_isDeligneMumford F.scheme)).obj (complexDual K))
    (hl : bigJFixed_node_action (schemeStack_isDeligneMumford F.scheme) hY hW pr[J,Y] act (actFst (G := J) YS(Y).toBase)
      ((schemeStackMap F.structureMap).vcomp (schemeStackMap pt.left)) (complexDual K) α
      (schemeStackMap f.left) l)
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hpos : ∀ a : Wt, ∃ R : Retract (complexDual ((DerivedCategory.singleFunctor
        (DifferentialStackModules (schemeStack F.scheme)) 0).obj
        ((normalChartEtaleModule F.scheme).obj (V a).dual.obj)))
        ((dmStackDerivedPullback (schemeStackMap f.left) hY (schemeStack_isDeligneMumford F.scheme)).obj (complexDual K)),
      bigJFixed_spectral_retract (l - derivedUnitAction (Z := schemeStack F.scheme)
        (dmMonomialEndo ((schemeStackMap F.structureMap).vcomp (schemeStackMap z₀.left))
          (Finsupp.embDomain (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(a.val • χ))))
        ((dmStackDerivedPullback (schemeStackMap f.left) hY (schemeStack_isDeligneMumford F.scheme)).obj (complexDual K))) R)
    (hzero : ∀ v : Fin 1 →₀ ℤ, v ≠ 0 →
      v ∉ Set.range (fun a : Wt => Finsupp.embDomain
        (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(a.val • χ))) →
      ∃ R : Retract (complexDual (0 : D[schemeStack F.scheme]))
        ((dmStackDerivedPullback (schemeStackMap f.left) hY (schemeStack_isDeligneMumford F.scheme)).obj (complexDual K)),
      bigJFixed_spectral_retract (l - derivedUnitAction (Z := schemeStack F.scheme)
        (dmMonomialEndo ((schemeStackMap F.structureMap).vcomp (schemeStackMap z₀.left)) v)
        ((dmStackDerivedPullback (schemeStackMap f.left) hY (schemeStack_isDeligneMumford F.scheme)).obj (complexDual K))) R)
    (E₀ : Wt → StackFiniteLocallyFreeModule (schemeStack F.scheme))
    (he : ∀ a, Nonempty (EtaleOf (E₀ a) ≅ (normalChartEtaleModule F.scheme).obj (V a).obj))
    {D : StackOver base} (e : M(F,m+1,d) = D) {XX : StackInGroupoids.{0}}
    (hXX : IsDeligneMumford XX) (hC : IsDeligneMumford M(F,m+1,d).X)
    (hT : IsDeligneMumford (schemeStack (schemePower F.over (m+1)).left))
    (pQ : StackInGroupoids.Hom Q.X XX) (rD : StackInGroupoids.Hom XX D.X)
    (normals : Fin (m+1) → Wt → StackFiniteLocallyFreeModule D.X)
    (hm : ∀ l a, PB (eqToHom (congrArg StackOver.toOver e)).left (normals l a) =
      PB (evaluationProductMorphism F (m+1) d).left
        (PB (schemeStackMap (WidePullback.π (fun _ : Fin (m+1) => F.over.hom) l)) (E₀ a)))
    (cN : ∀ j, Nonempty (Cell(Q.X,schemeStack F.scheme;
      (((pQ.vcomp rD).vcomp (eqToHom (congrArg StackOver.toOver e.symm)).left).vcomp
        (evaluationProductMorphism F (m+1) d).left).vcomp
        (schemeStackMap (WidePullback.π (fun _ : Fin (m+1) => F.over.hom) (u j).castSucc)),
      (atQ(ι,real(X,F,m+1,d,p)) : StackOver.Hom Q M(F,m+1,d)).left.vcomp
        value(F,m+1,d,(u j).castSucc))))
    (hb : ∀ j, Nonempty (Cell(Q.X,schemeStack base;
      ((atQ(ι,real(X,F,m+1,d,p)) : StackOver.Hom Q M(F,m+1,d)).left.vcomp
        value(F,m+1,d,(u j).castSucc)).vcomp (schemeStackMap F.structureMap), Q.toBase))) :
    ∃ (t : Fin n → I(Q,Y))
      (_L : ∀ j, Cell(Q.X,schemeStack Y.scheme;
        (atQ(ι,real(X,F,m+1,d,p)) : StackOver.Hom Q M(F,m+1,d)).left.vcomp
          ev(F,m+1,d,f,(u j).castSucc),t j))
      (_R : ∀ j, Cell(Q.X,schemeStack Y.scheme;
        (atQ(ι,real(X,Y,(Finset.univ.filter fun a => σ a = u j).card+1,β j,q j)) :
          StackOver.Hom Q M(Y,(Finset.univ.filter fun a => σ a = u j).card+1,β j)).left.vcomp
          ev(Y,(Finset.univ.filter fun a => σ a = u j).card+1,β j,𝟙 Y.over,
            Fin.last (Finset.univ.filter fun a => σ a = u j).card),t j))
      (opZ : ∀ j, (dmStackDerivedPullback (t j) hY hQ.1).obj (complexDual K) ⟶
        (dmStackDerivedPullback (t j) hY hQ.1).obj (complexDual K)),
      (∀ j, bigJFixed_node_action hQ.1 hY hW pr[J,Y] act (actFst (G := J) YS(Y).toBase)
        (Q.toBase.vcomp (schemeStackMap pt.left)) (complexDual K) α (t j) (opZ j)) ∧
      ∀ i : Fin 1 →₀ ℤ, i ≠ 0 → ∀ j, ∃ (Nd : D[Q.X])
        (Tn : Retract Nd ((dmStackDerivedPullback (t j) hY hQ.1).obj (complexDual K))),
        bigJFixed_spectral_retract (opZ j - derivedUnitAction (Z := Q.X)
          (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) i)
          ((dmStackDerivedPullback (t j) hY hQ.1).obj (complexDual K))) Tn ∧
        ∃ Pn : DifferentialStackModules Q.X, FLF[Pn] ∧
          Nonempty (EtaleOf (Function.extend (fun a : Wt => Finsupp.embDomain
            (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(a.val • χ)))
            (fun a => PB pQ (PB rD (normals (u j).castSucc a)))
            (fun _ => stackFiniteLocallyFree_zero Q.X) i) ≅ Pn.dual) ∧
          Nonempty (complexDual Nd ≅ (DerivedCategory.singleFunctor _ 0).obj Pn) := by
  classical
  let xF : StackOver.Hom Q M(F,m+1,d) := atQ(ι,real(X,F,m+1,d,p))
  let rr : Fin n → StackInGroupoids.Hom Q.X (schemeStack F.scheme) :=
    fun j => xF.left.vcomp value(F,m+1,d,(u j).castSucc)
  let cc := fun j => Bicategory.associator (B := SchPseudofunctor.{0}) xF.left
    value(F,m+1,d,(u j).castSucc) (schemeStackMap f.left)
  let ee := fun j => (dmDerivedPullbackCompIso (schemeStackMap f.left) (rr j) hY (schemeStack_isDeligneMumford F.scheme) hQ.1).symm ≪≫
    dmEtaleDerivedTwoMorphism hY hQ.1 (cc j)
  have hp := fun j => (Bicategory.associator (B := SchPseudofunctor.{0}) (rr j)
      (schemeStackMap F.structureMap) (schemeStackMap pt.left)).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (hb j).some (schemeStackMap pt.left)
  have hg : ∀ j, (rr j).vcomp ((schemeStackMap F.structureMap).vcomp (schemeStackMap z₀.left)) =
      Q.toBase.vcomp (schemeStackMap z₀.left) := fun j =>
    HodgeAtoms.hom_schemeStack_eq_of_iso ((Bicategory.associator (B := SchPseudofunctor.{0}) (rr j)
      (schemeStackMap F.structureMap) (schemeStackMap z₀.left)).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (hb j).some (schemeStackMap z₀.left))
  have inj := (bigJFixed_central_character hWt χ hχ).1
  have hall : ∀ i : Fin 1 →₀ ℤ, i ≠ 0 → ∃ R : Retract
      (Function.extend (fun a : Wt => Finsupp.embDomain
        (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(a.val • χ)))
        (fun a => complexDual ((DerivedCategory.singleFunctor
          (DifferentialStackModules (schemeStack F.scheme)) 0).obj
          ((normalChartEtaleModule F.scheme).obj (V a).dual.obj)))
        (fun _ => complexDual (0 : D[schemeStack F.scheme])) i)
      ((dmStackDerivedPullback (schemeStackMap f.left) hY (schemeStack_isDeligneMumford F.scheme)).obj (complexDual K)),
      bigJFixed_spectral_retract (l - derivedUnitAction (Z := schemeStack F.scheme)
        (dmMonomialEndo ((schemeStackMap F.structureMap).vcomp (schemeStackMap z₀.left)) i)
        ((dmStackDerivedPullback (schemeStackMap f.left) hY (schemeStack_isDeligneMumford F.scheme)).obj (complexDual K))) R := by
    intro i hi
    by_cases h : ∃ a : Wt, Finsupp.embDomain
        (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(a.val • χ)) = i
    · obtain ⟨a,rfl⟩ := h
      obtain ⟨R,hR⟩ := hpos a
      rw [inj.extend_apply]
      exact ⟨R,hR⟩
    · obtain ⟨R,hR⟩ := hzero i hi (fun ⟨a,ha⟩ => h ⟨a,ha⟩)
      rw [Function.extend_apply' _ _ _ h]
      exact ⟨R,hR⟩
  refine ⟨fun j => xF.left.vcomp ev(F,m+1,d,f,(u j).castSucc), fun j => Iso.refl _,
    fun j => (bigJFixed_series_node_cell f u σ d β total X p q gl tag lift glued ι j).some,
    fun j => (ee j).inv.app (complexDual K) ≫
      (dmStackDerivedPullback (rr j) (schemeStack_isDeligneMumford F.scheme) hQ.1).map l ≫ (ee j).hom.app (complexDual K),
    fun j => bigJFixed_node_pull (schemeStack_isDeligneMumford F.scheme) hY hW _ _ _ _ (complexDual K) α (schemeStackMap f.left) l hl
      hQ.1 (rr j) (Q.toBase.vcomp (schemeStackMap pt.left)) (hp j) _ (cc j), ?_⟩
  intro i hi j
  obtain ⟨R,hR⟩ := hall i hi
  have hn := bigJFixed_series_normal (F := F.scheme) e hQ.1 hXX hC hT pQ rD
    (evaluationProductMorphism F (m+1) d).left
    (schemeStackMap (WidePullback.π (fun _ : Fin (m+1) => F.over.hom) (u j).castSucc)) (rr j)
    (cN j).some hWt χ hχ V E₀ (normals (u j).castSucc) (hm (u j).castSucc) he i
  refine ⟨_, (R.map (dmStackDerivedPullback (rr j) (schemeStack_isDeligneMumford F.scheme) hQ.1)).trans
    ((ee j).app (complexDual K)).retract, ?_, ?_⟩
  · exact bigJFixed_character_carry (S := base) (schemeStack_isDeligneMumford F.scheme) hQ.1 (rr j)
      ((schemeStackMap F.structureMap).vcomp (schemeStackMap z₀.left))
      (Q.toBase.vcomp (schemeStackMap z₀.left)) (hg j) i R l hR ((ee j).app (complexDual K))
  · exact ⟨_, hn.1, hn.2.1, hn.2.2⟩

end HodgeAtoms.Stack
