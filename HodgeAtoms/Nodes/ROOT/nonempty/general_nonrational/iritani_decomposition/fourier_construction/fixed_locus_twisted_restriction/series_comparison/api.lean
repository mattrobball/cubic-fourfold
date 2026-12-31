module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_comparison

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


/-- Specialize the loop comparison to a presentation of the marked theory. -/
theorem bigJFixed_series_comparison_iff :
    bigJFixed_series_comparison ↔
    ∀ {S Y : Scheme.{0}} (T : Grp (Over S)) [Flat T.X.hom]
      {M : StackOver S} {B C : StackInGroupoids.{0}}
      {g p : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
      {ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) g p}
      {a : DmStackGroupAction (G := T.X) M.X M.toBase}
      {hi : a.smul.vcomp p = (pr[T.X,M]).vcomp p}
      (K : TwoFiberProductActionPackage g p q ψ a hi)
      {y : Y ⟶ S} [Smooth y] {baseDim : ℤ}
      {lift : StackInGroupoids.Hom C (schemeStack S) →
        StackInGroupoids.Hom (twoFibreProductStack g q) (schemeStack Y) → Prop}
      (D : StableMapRelativePOTData (U := twoFibreProductStack g q) y baseDim M g q π[g,q] ρ[g,q]
        (twoFibreProductComm g q) lift)
      {b : DmStackGroupAction (G := T.X) B D.b}
      (t : DmStackGroupAction (G := T.X) C D.h)
      (_ht : t.smul = pr[T.X,⟨C,D.h⟩])
      {actY : DmStackGroupAction (G := T.X) (schemeStack Y) (schemeStackMap y)}
      (mF : EquivariantDmStackMorphism (twoFibreProductStack g q) (schemeStack Y)
        ((π[g,q]).vcomp M.toBase) (schemeStackMap y) D.F K.action actY)
      (hGM : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
      (_hb : b.smul = pr[T.X,⟨B,D.b⟩])
      (hf : M.toBase = g.vcomp D.b)
      {actS : DmStackGroupAction (G := T.X) (Base S).X (Base S).toBase}
      {m : EquivariantDmStackMorphism M.X (Base S).X M.toBase (Base S).toBase M.toBase a actS}
      (_hs : actS.smul = pr[T.X,Base S])
      (hS : IsAlgebraicStack (schemeStack S))
      (hV : IsAlgebraicStack (groupSchemeActionProduct T.X (Base S)).X)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := Base S) m D.hM hS hGM hV inferInstance)
      (B' : RelativeDmCotangentPresentation m.onProduct)
      (U : StackCotangentTransitivityForComposite g D.b D.hM D.hB hS D.pot.presentation
        (hf ▸ E.underlying.presentation))
      (A : StableMapAbsoluteObstructionTheory g D.b M.toBase hf D.hM D.hB hS D.pot E.underlying.presentation U)
      (_ha' : E.underlying.presentation.base = schemeStackSmoothAtlas S)
      (e₀ : E.E ≅ A.homotopyFiber.fiber)
      (_hr₀ : HEq E.underlying.morphism (e₀.hom ≫ A.morphism))
      (dE : EquivariantActionGroupoidDescent S T.X D.hM a (DerivedCategory.Q.obj D.pot.resolution)
        hGM (smallEtaleHasDerivedCategory _) E.linearization.hTriple (smallEtaleHasDerivedCategory _))
      (_src : IsMarkedPostcompositionSource T hGM E.linearization.hTriple D K.projection mF dE)
      (_hi₀ : IsEquivariantDerivedHom D.hM a E.sourceDescent dE (e₀.hom ≫ A.homotopyFiber.inclusion)),
      bigJFixed_series_pointwise (M := M) T ψ hi D hGM hf hS hV E B' U A e₀ dE := Iff.rfl

end HodgeAtoms.Stack
