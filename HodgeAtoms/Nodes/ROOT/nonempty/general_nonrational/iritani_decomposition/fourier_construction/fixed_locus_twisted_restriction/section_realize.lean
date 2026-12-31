module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_loops.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_loops.api

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (St A).obj ⟨op S⟩
local notation "pt(" e "," S "," x ")" => ((e).hom.as.app ⟨op S⟩).toNatTrans.app x
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "U(" T ")" => twoFibreProductStack (PrestableTheory.p T) (PrestableTheory.q T)

open CategoryTheory.Bicategory MonoidalCategory
local notation "pr[" G "," Z "]" => groupSchemeActionProjectionPseudofunctor G Z
local notation "GP(" G "," Z ")" => (groupSchemeActionProduct G Z).X
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "YS(" Y ")" => (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y), schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver (Spec (.of ℂ)))

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "gen(" g "," Q "," r ")" => (fun (V : Scheme.{0}) t =>
  (ap(g,V)).obj (((St Q).map (Quiver.Hom.op t).toLoc).toFunctor.obj r))
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(Y)}
    {Q : StackOver (Spec (.of ℂ))} {W : StackInGroupoids.{0}}
    (l : St W ⟶ St Q.X) (w : St Q.X ⟶ St W)
    {s : St Q.X ⟶ St W} (us : s ≫ l ≅ 𝟙 (St Q.X))
    {L : Over (Spec (.of ℂ))} [GrpObj L]
    (aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (t : St W ⟶ St (schemeStack L.left))
    (g : StackOver.Hom Q M(Y,k,β)) (T : PrestableTheory Y k β)

/-- A normalized loop for the chosen lift specializes into the full predicate of section loops. -/
theorem bigJFixed_section_realize
    (Z : Over (Spec (.of ℂ))) [GrpObj Z]
    (bY : DmStackGroupAction (G := Z) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (δ : Z ⟶ L)
    (_ha : bY.smul = (groupSchemeActionProductChangeGroup δ YS(Y)).vcomp aY.smul)
    (p' : St M(Y,k,β).X ⟶ St T.B) (ψ : (show St M(Y,k,β).X ⟶ St T.B from T.p) ≅ p')
    (act : DmStackGroupAction (G := Z) M(Y,k,β).X M(Y,k,β).toBase)
    (hi : act.smul.vcomp p' = (pr[Z,M(Y,k,β)]).vcomp p')
    (K : TwoFiberProductActionPackage (M := M(Y,k,β)) (B := T.B) (C := T.C) T.p p' T.q ψ act hi)
    (_mF : EquivariantDmStackMorphism U(T) (schemeStack Y.scheme)
      (fst(T.p,T.q).vcomp M(Y,k,β).toBase) (schemeStackMap Y.structureMap) T.theory.F K.action bY)
    (j : St W ⟶ St GP(Z,M(Y,k,β))) (ep : j ≫ pr[Z,M(Y,k,β)] ≅ l ≫ g.left)
    (_hg : (j.vcomp (actFst (G := Z) M(Y,k,β).toBase)).vcomp (schemeStackMap δ.left) = t) :
    let u := whiskerLeftIso pr[Z,M(Y,k,β)] ψ ≪≫ @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := St GP(Z,M(Y,k,β))) (G := St T.B)) _ _ hi.symm ≪≫ whiskerLeftIso act.smul ψ.symm
    ∀ (ea : j ≫ act.smul ≅ l ≫ g.left) v,
      bigJFixed_normalized_loop T.p pr[Z,M(Y,k,β)] act.smul u j (l ≫ g.left) ep ea w v →
    ∃ V, bigJFixed_section_loops l w us aY t g T V ∧
      V (bigJFixed_section_loop us (g.left.vcomp T.p) ((α_ l g.left T.p).symm ≪≫ v ≪≫ (α_ l g.left T.p))) := by
  intro u ea v hv
  let P := fun v => ∃ ea : j ≫ act.smul ≅ l ≫ g.left,
    bigJFixed_normalized_loop T.p pr[Z,M(Y,k,β)] act.smul u j (l ≫ g.left) ep ea w v
  have hp : bigJFixed_family_loops l w aY t g T P :=
    (bigJFixed_family_loops_iff ..).mpr
      ⟨Z,inferInstance,bY,δ,_ha,p',ψ,act,hi,K,_mF,j,ep,_hg,fun _ => Iff.rfl⟩
  refine ⟨fun v' => ∃ v, P v ∧
    bigJFixed_section_loop us (g.left.vcomp T.p) ((α_ l g.left T.p).symm ≪≫ v ≪≫ (α_ l g.left T.p)) = v',
    (bigJFixed_section_loops_iff ..).mpr ⟨P,hp,fun _ => Iff.rfl⟩, v, ⟨ea,hv⟩,rfl⟩

end HodgeAtoms.Stack
