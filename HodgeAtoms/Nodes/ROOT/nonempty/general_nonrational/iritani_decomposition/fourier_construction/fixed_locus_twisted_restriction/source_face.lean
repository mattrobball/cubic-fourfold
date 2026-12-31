module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_faces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_domain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_arrows
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

universe u

set_option backward.isDefEq.respectTransparency false

local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local irreducible] instCategoryDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "π[" x "," y "]" => TauCeti.Stack.twoFiberProduct.fst.{1,0} x y
local notation "ρ[" x "," y "]" => TauCeti.Stack.twoFiberProduct.snd.{1,0} x y
local notation "U[" x "," y "," m "]" => (⟨twoFibreProductStack x y, (π[x,y]).vcomp (StackOver.toBase m)⟩ : StackOver _)
attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
variable {S Y : Scheme.{0}} (T : Grp (Over S)) [Flat T.X.hom]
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
    (ht : t.smul = pr[T.X,⟨C,D.h⟩])
    {actY : DmStackGroupAction (G := T.X) (schemeStack Y) (schemeStackMap y)}
    (mF : EquivariantDmStackMorphism (twoFibreProductStack g q) (schemeStack Y)
      ((π[g,q]).vcomp M.toBase) (schemeStackMap y) D.F K.action actY)
    (hGM : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
    (hW : IsDeligneMumford (tripDom (G := T.X) M.toBase))
    (hb : b.smul = pr[T.X,⟨B,D.b⟩])
include ht hb mF in
/-- The pulled relative obstruction map intertwines the actual marked
action with the compensating loop on the restricted presentation. -/
theorem bigJFixed_source_face (hf : M.toBase = g.vcomp D.b)
    (dE : EquivariantActionGroupoidDescent S T.X D.hM a (DerivedCategory.Q.obj D.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (src : IsMarkedPostcompositionSource T hGM hW D K.projection mF dE)
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (j : St Q ⟶ St (groupSchemeActionProduct T.X M).X) (τ : St Q ⟶ St M.X)
    (ep : j ≫ pr[T.X,M] ≅ τ) (ea : j ≫ a.smul ≅ τ)
    (z : Over.mk (𝟙 S) ⟶ T.X)
    (hj : j.vcomp (actFst (G := T.X) M.toBase) = τ.vcomp (M.toBase.vcomp (schemeStackMap z.left)))
    {f : St Q ⟶ St B} (c : τ ≫ g ≅ f ≫ 𝟙 _) (η : f ≅ f) :
    let p₀ : St (groupSchemeActionProduct T.X M).X ⟶ St M.X := pr[T.X,M]
    let w : p₀ ≫ g ≅ a.smul ≫ g := whiskerLeftIso (B := SchPseudofunctor.{0}) p₀ ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) a.smul ψ.symm
    (∀ V x, (g.app V).toFunctor.map (cellAt ep.hom V x) ≫ cellAt c.hom V x ≫ cellAt η.hom V x =
      cellAt w.hom V ((j.app V).toFunctor.obj x) ≫
        (g.app V).toFunctor.map (cellAt ea.hom V x) ≫ cellAt c.hom V x) →
    let H := dmStackDerivedPullback τ D.hM hQ
    let L := dmStackDerivedPullback j hGM hQ
    let l := H.map D.pot.morphism
    let V := DerivedCategory.Q.obj D.pot.resolution
    let e := dmEtaleDerivedTriangleComparison p₀ j τ ep hGM D.hM hQ
    let d := dmEtaleDerivedTriangleComparison a.smul j τ ea hGM D.hM hQ
    let v := e.inv.app V ≫ L.map dE.descentIso.hom ≫ d.hom.app V
    ∀ F : RelativeDmCotangentPresentation f,
      let δ := (RelativeDmCotangentDescent D.hM hQ D.hB D.hB g f τ (𝟙 _) c D.pot.presentation F).val
      let u := (dmDerivedPullbackIdentityIso Q hQ).inv.app (F.cotangentObject hQ D.hB) ≫
        (RelativeDmCotangentDescent hQ hQ D.hB D.hB f f (𝟙 _) (𝟙 _)
          ((λ_ f) ≪≫ η ≪≫ (ρ_ f).symm) F F).val
      v ≫ l ≫ δ = (l ≫ δ) ≫ u := by
  intro p₀ w hη H L l V e d v F δ u
  obtain ⟨hGB,r,R,dL,he,hm⟩ := bigJFixed_relative_faces (M := M) T K D t ht mF hGM hW hb hf dE src
  have hd := bigJFixed_dl_domain M ⟨B,D.b⟩ z D.hM hGM hQ D.hB hGB ψ hi r.onProduct_fst
    r.onProduct_snd hf hj ep ea c η D.pot.presentation R F dL.descentIso.hom hη hm
  have hv := bigJFixed_translateSquare
    (P := dmStackDerivedPullback p₀ D.hM hGM) (A := dmStackDerivedPullback a.smul D.hM hGM)
    L e d dE.descentIso dL.descentIso D.pot.morphism ((isEquivariantDerivedHom_iff _ _ _ _ _).mp he)
  rw [← Category.assoc, Category.assoc l]
  exact (congrArg (fun m => m ≫ δ) hv).trans
    ((Category.assoc _ _ _).trans (congrArg (l ≫ ·) hd))

end HodgeAtoms.Stack
