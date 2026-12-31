module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_pointwise
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_pointwise

public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Sheaf

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

open CategoryTheory.Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

universe u


local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local irreducible] instCategoryDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "π[" x "," y "]" => TauCeti.Stack.twoFiberProduct.fst.{1,0} x y
local notation "ρ[" x "," y "]" => TauCeti.Stack.twoFiberProduct.snd.{1,0} x y
local notation "U[" x "," y "," m "]" => (⟨twoFibreProductStack x y, (π[x,y]).vcomp (StackOver.toBase m)⟩ : StackOver _)
local notation "Base" S:arg => (⟨schemeStack S, 𝟙 (St (schemeStack S))⟩ : StackOver S)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A) (G := StackInGroupoids.toSchPseudofunctor B)) a b

local notation "Tor" S:max r:max => splitTorusOver S (ULift.{0} (Fin r))

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Res(" F "," hF "," N ")" =>
  EquivariantActionGroupoidDescent _ (Tor _ 1).X hF (trivialDmStackGroupAction (Tor _ 1) F)
    N (groupSchemeActionProduct_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _) (groupSchemeActionTriple_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _)


variable {S Y : Scheme.{0}} (T : Grp (Over S)) [Flat T.X.hom]
    {M : StackOver S} {B C : StackInGroupoids.{0}}
    {g p : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) g p)
    {a : DmStackGroupAction (G := T.X) M.X M.toBase}
    (hi : a.smul.vcomp p = (pr[T.X,M]).vcomp p)
    {y : Y ⟶ S} [Smooth y] {baseDim : ℤ}
    {lift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom (twoFibreProductStack g q) (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := twoFibreProductStack g q) y baseDim M g q π[g,q] ρ[g,q]
      (twoFibreProductComm g q) lift)
    (hGM : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
    (hf : M.toBase = g.vcomp D.b)
    {actS : DmStackGroupAction (G := T.X) (Base S).X (Base S).toBase}
    {m : EquivariantDmStackMorphism M.X (Base S).X M.toBase (Base S).toBase M.toBase a actS}
    (hS : IsAlgebraicStack (schemeStack S))
    (hV : IsAlgebraicStack (groupSchemeActionProduct T.X (Base S)).X)
    (E : EquivariantPerfectObstructionTheory (X := M) (Y := Base S) m D.hM hS hGM hV inferInstance)
    (B' : RelativeDmCotangentPresentation m.onProduct)
    (U : StackCotangentTransitivityForComposite g D.b D.hM D.hB hS D.pot.presentation
      (hf ▸ E.underlying.presentation))
    (A : StableMapAbsoluteObstructionTheory g D.b M.toBase hf D.hM D.hB hS D.pot E.underlying.presentation U)
    (e₀ : E.E ≅ A.homotopyFiber.fiber)
    (dE : EquivariantActionGroupoidDescent S T.X D.hM a (DerivedCategory.Q.obj D.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) E.linearization.hTriple (smallEtaleHasDerivedCategory _))

/-- Evaluate the comparison at a chosen section and its two fixing cells. -/
theorem bigJFixed_series_pointwise_iff :
    bigJFixed_series_pointwise T ψ hi D hGM hf hS hV E B' U A e₀ dE ↔
    ∀ {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (j : St Q ⟶ St (groupSchemeActionProduct T.X M).X) (τ : St Q ⟶ St M.X)
    (ep : j ≫ pr[T.X,M] ≅ τ) (ea : j ≫ a.smul ≅ τ)
    (z : Over.mk (𝟙 S) ⟶ T.X)
    (hj : j.vcomp (actFst (G := T.X) M.toBase) = τ.vcomp (M.toBase.vcomp (schemeStackMap z.left)))
    (η : τ ≫ g ≅ τ ≫ g),
    let f := τ ≫ g
    let c := (ρ_ f).symm
    let p₀ : St (groupSchemeActionProduct T.X M).X ⟶ St M.X := pr[T.X,M]
    let w : p₀ ≫ g ≅ a.smul ≫ g := whiskerLeftIso (B := SchPseudofunctor.{0}) p₀ ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) a.smul ψ.symm
    bigJFixed_domain_loop g p₀ a.smul w j τ ep ea f (𝟙 _) c η →
    let L := dmStackDerivedPullback j hGM hQ
    let V := DerivedCategory.Q.obj D.pot.resolution
    let K₀ := E.underlying.presentation.cotangentObject D.hM hS
    let δ := (dmCotangentActionDescent (X := M) (Y := Base S) (actX := a) (actY := actS)
      (f := M.toBase) m D.hM hS hGM hV E.underlying.presentation B' inferInstance E.linearization.hTriple).descentIso
    let ep' := dmEtaleDerivedTriangleComparison p₀ j τ ep hGM D.hM hQ
    let ea' := dmEtaleDerivedTriangleComparison a.smul j τ ea hGM D.hM hQ
    let _u₀ := ep'.inv.app E.E ≫ L.map E.sourceDescent.descentIso.hom ≫ ea'.hom.app E.E
    let _v₀ := ep'.inv.app V ≫ L.map dE.descentIso.hom ≫ ea'.hom.app V
    let _k := ep'.inv.app K₀ ≫ L.map δ.hom ≫ ea'.hom.app K₀
    let d := ea'.inv.app K₀ ≫ L.map δ.inv ≫ ep'.hom.app K₀
    bigJFixed_series_profile D.hM D.hB hS hQ D.b g τ η D.pot.presentation
      E.underlying.presentation E.underlying.morphism D.pot.morphism
      (e₀.hom ≫ A.homotopyFiber.inclusion) U.transitivity
      (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧') d _u₀ _v₀ _k := Iff.rfl

end HodgeAtoms.Stack
