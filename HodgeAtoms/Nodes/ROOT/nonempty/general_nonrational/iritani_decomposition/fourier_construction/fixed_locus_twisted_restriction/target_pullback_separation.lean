module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_separation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_arrows
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms HodgeAtoms.Stack MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


set_option quotPrecheck false
local notation "P[" G "," A "]" => (groupSchemeActionProduct G A).X
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X

attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
attribute [local irreducible] instCategoryDerivedCategory
attribute [local instance_reducible] schemeStack
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
set_option cleanup.letToHave false in

/-- For the marked curve lift above the actual group point, the fixed
splitting of the target comparison induces one on the coefficient map. -/
theorem bigJFixed_target_pullback_separation {S : Scheme.{0}} {G : Over S} [GrpObj G]
    (U M : StackOver S) (Y : Over S)
    (π : StackInGroupoids.Hom U.X M.X) (F : StackInGroupoids.Hom U.X (schemeStack Y.left))
    {a : DmStackGroupAction (G := G) U.X U.toBase}
    {b : DmStackGroupAction (G := G) M.X M.toBase}
    {c : DmStackGroupAction (G := G) (schemeStack Y.left) (schemeStackMap Y.hom)}
    (mπ : EquivariantDmStackMorphism U.X M.X U.toBase M.toBase π a b)
    (mF : EquivariantDmStackMorphism U.X (schemeStack Y.left) U.toBase (schemeStackMap Y.hom) F a c)
    (t : 𝟙_ (Over S) ⟶ G) {Z W V : StackInGroupoids.{0}}
    (i : StackInGroupoids.Hom Z P[G,U]) (j : StackInGroupoids.Hom W P[G,M])
    (θ : StackInGroupoids.Hom Z U.X) (r : StackInGroupoids.Hom Z W)
    (τ : StackInGroupoids.Hom W M.X) (D : StackInGroupoids.Hom Z V)
    (g : StackInGroupoids.Hom V (schemeStack Y.left))
    (w : StackInGroupoids.Hom (schemeStack Y.left) P[G,(⟨schemeStack Y.left, schemeStackMap Y.hom⟩ : StackOver S)])
    (sq : Cell(Z,P[G,M];i.vcomp mπ.onProduct,r.vcomp j))
    (outer : Cell(Z,M.X;θ.vcomp π,r.vcomp τ))
    (e : Cell(Z,U.X;i.vcomp pr[G,U],θ))
    (H : Cell(Z,schemeStack Y.left;θ.vcomp F,D.vcomp g))
    (hj : j.vcomp (actFst (G := G) M.toBase) = (τ.vcomp M.toBase).vcomp (schemeStackMap t.left))
    (hw : w.vcomp (actFst (G := G) (schemeStackMap Y.hom)) = (schemeStackMap Y.hom).vcomp (schemeStackMap t.left))
    (ep : Cell(schemeStack Y.left,schemeStack Y.left;w.vcomp pr[G,(⟨schemeStack Y.left, schemeStackMap Y.hom⟩ : StackOver S)],𝟙 (schemeStack Y.left).toSchPseudofunctor))
    (e₂ : Cell(Z,U.X;i.vcomp a.smul,θ))
    (hY : IsDeligneMumford (schemeStack Y.left)) (hV : IsDeligneMumford V)
    (hZ : IsDeligneMumford Z) (hU : IsDeligneMumford U.X)
    (hGU : IsDeligneMumford P[G,U])
    (hGY : IsDeligneMumford P[G,(⟨schemeStack Y.left, schemeStackMap Y.hom⟩ : StackOver S)]) :
    let Y₀ : StackOver S := ⟨schemeStack Y.left, schemeStackMap Y.hom⟩
    let k : StackInGroupoids.Hom V P[G,Y₀] := g.vcomp w
    let p : StackInGroupoids.Hom P[G,Y₀] (schemeStack Y.left) := pr[G,Y₀]
    ∀ (β : Cell(V,Y₀.X;k.vcomp p,g)) (ea : Cell(V,Y₀.X;k.vcomp c.smul,g))
      (K : D[schemeStack Y.left]) (lin : (dmStackDerivedPullback (X := schemeStack Y.left) (X' := P[G,Y₀]) p hY hGY).obj K ≅
        (dmStackDerivedPullback (X := schemeStack Y.left) (X' := P[G,Y₀]) c.smul hY hGY).obj K),
    let act := (dmEtaleDerivedTriangleComparison (X := P[G,Y₀]) (S := schemeStack Y.left) (T := V) p k g β hGY hY hV).symm.app K ≪≫
      (dmStackDerivedPullback (X := P[G,Y₀]) (X' := V) k hGY hV).mapIso lin ≪≫
      (dmEtaleDerivedTriangleComparison (X := P[G,Y₀]) (S := schemeStack Y.left) (T := V) c.smul k g ea hGY hY hV).app K
    ∀ {L₀ : D[V]} (δ : (dmStackDerivedPullback g hY hV).obj K ⟶ L₀),
      (∃ s, s ≫ δ = 𝟙 L₀ ∧ act.inv ≫ δ = δ ∧ s ≫ act.inv = s ∧
        IsIso (act.inv - 𝟙 _ + δ ≫ s)) →
    let A := (dmStackDerivedPullback F hY hU).obj K
    let α := fixedObstructionDescentIso F mF.onProduct p c.smul (pr[G,U]) a.smul
      (eqc mF.onProduct_snd.symm) (eqc mF.smul_hom) hY hU hGY hGU K lin
    ∀ {B : D[U.X]} (f : B ≅ A) {h₃ : IsDeligneMumford (tripDom (G := G) U.toBase)}
      (dP : EquivariantActionGroupoidDescent S G hU a A hGU (smallEtaleHasDerivedCategory _) h₃
        (smallEtaleHasDerivedCategory _))
      (dA : EquivariantActionGroupoidDescent S G hU a B hGU (smallEtaleHasDerivedCategory _) h₃
        (smallEtaleHasDerivedCategory _)),
    dP.descentIso = α → IsEquivariantDerivedHom hU a dP dA f.inv →
    let ψ := (dmDerivedPullbackCompIso g D hY hV hZ).symm ≪≫
      (dmEtaleDerivedTwoMorphism hY hZ H).symm ≪≫ dmDerivedPullbackCompIso F θ hY hU hZ
    let J := dmStackDerivedPullback θ hU hZ
    let L := dmStackDerivedPullback D hV hZ
    ∀ {C : D[Z]} (u : J.obj B ≅ L.obj ((dmStackDerivedPullback g hY hV).obj K))
      (v : C ≅ L.obj L₀), u.hom = J.map f.hom ≫ ψ.inv.app K →
    let q := u.hom ≫ L.map δ ≫ v.inv
    let opT := (dmEtaleDerivedTriangleComparison (X := P[G,U]) (S := U.X) (T := Z) (pr[G,U]) i θ e hGU hU hZ).inv.app B ≫
      (dmStackDerivedPullback (X := P[G,U]) (X' := Z) i hGU hZ).map dA.descentIso.hom ≫
      (dmEtaleDerivedTriangleComparison (X := P[G,U]) (S := U.X) (T := Z) a.smul i θ e₂ hGU hU hZ).hom.app B
    ∃ s, s ≫ q = 𝟙 C ∧ opT ≫ q = q ∧ s ≫ opT = s ∧ IsIso (opT - 𝟙 _ + q ≫ s) := by
  intro Y₀ k p β ea K lin act L₀ δ hs A α B f h₃ dP dA hp hf ψ J L C u v hu
  obtain ⟨h⟩ := bigJFixed_torus_over U M Y π F mπ mF t i j θ r τ D g w sq outer e H hj hw ep
  have eq := (isEquivariantDerivedHom_iff hU a dP dA f.inv).mp hf
  rw [hp] at eq
  exact bigJFixed_section_separation hY hZ hU hGU hGY hV F mF.onProduct p c.smul
    (pr[G,U]) a.smul (eqc mF.onProduct_snd.symm) (eqc mF.smul_hom) i θ e e₂ g D H
    k β ea h K lin δ hs f dA.descentIso eq u v hu
end HodgeAtoms.Stack
