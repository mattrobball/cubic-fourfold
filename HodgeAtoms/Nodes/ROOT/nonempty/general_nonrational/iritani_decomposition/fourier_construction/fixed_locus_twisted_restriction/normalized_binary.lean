module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_changed_binary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_loop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_lift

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
section Assembly
variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {Q D : StackOver (Spec (.of ℂ))}
    {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂} {T : PrestableTheory Y k β}
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (a₁ : StackOver.Hom D T₁.base) (a₂ : StackOver.Hom D T₂.base)
    (x' : StackOver.Hom Q M(Y,n₁,β₁)) (y' : StackOver.Hom Q M(Y,n₂,β₂)) (g : StackOver.Hom Q M(Y,k,β))
    (G : OneNodeCutGluing Y i₁ i₂ e x' y' g) (q : StackOver.Hom Q D) (γ : StackOver.Hom D T.base)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, T₁.B; x'.left.vcomp T₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, T₂.B; y'.left.vcomp T₂.p, q.left.vcomp a₂.left))
    (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left)) (hcell : IsGluedCell μ μ₁ μ₂ G H e₁ e₂ c)


include hcell in
seal stableMapDMRealization in
set_option cleanup.letToHave false in
/-- On the product of the two prestable bases glue the chosen normalized domain loops and retain their two projections. -/
theorem bigJFixed_normalized_binary {W : StackInGroupoids.{0}} (l : St W ⟶ St Q.X)
    {L : Over (Spec (.of ℂ))} [GrpObj L]
    {aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (t : St W ⟶ St (schemeStack L.left))
    {Z : Over (Spec (.of ℂ))} [GrpObj Z]
    {bY : DmStackGroupAction (G := Z) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (δ : Z ⟶ L)
    (ha : bY.smul = (groupSchemeActionProductChangeGroup δ YS(Y)).vcomp aY.smul)
    {p' : St M(Y,k,β).X ⟶ St T.B} {ψ : (show St M(Y,k,β).X ⟶ St T.B from T.p) ≅ p'}
    {act : DmStackGroupAction (G := Z) M(Y,k,β).X M(Y,k,β).toBase}
    {hi : act.smul.vcomp p' = (pr[Z,M(Y,k,β)]).vcomp p'}
    (K : TwoFiberProductActionPackage (M := M(Y,k,β)) (B := T.B) (C := T.C) T.p p' T.q ψ act hi)
    (mF : EquivariantDmStackMorphism U(T) (schemeStack Y.scheme)
      (fst(T.p,T.q).vcomp M(Y,k,β).toBase) (schemeStackMap Y.structureMap) T.theory.F K.action bY)
    (j : St W ⟶ St GP(Z,M(Y,k,β))) (ep : j ≫ pr[Z,M(Y,k,β)] ≅ l ≫ g.left)
    (hg : (j.vcomp (actFst (G := Z) M(Y,k,β).toBase)).vcomp (schemeStackMap δ.left) = t)
    {Z₁ : Over (Spec (.of ℂ))} [GrpObj Z₁]
    {bY₁ : DmStackGroupAction (G := Z₁) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (δ₁ : Z₁ ⟶ L)
    (ha₁ : bY₁.smul = (groupSchemeActionProductChangeGroup δ₁ YS(Y)).vcomp aY.smul)
    {p'₁ : St M(Y,n₁,β₁).X ⟶ St T₁.B} {ψ₁ : (show St M(Y,n₁,β₁).X ⟶ St T₁.B from T₁.p) ≅ p'₁}
    {act₁ : DmStackGroupAction (G := Z₁) M(Y,n₁,β₁).X M(Y,n₁,β₁).toBase}
    {hi₁ : act₁.smul.vcomp p'₁ = (pr[Z₁,M(Y,n₁,β₁)]).vcomp p'₁}
    (K₁ : TwoFiberProductActionPackage (M := M(Y,n₁,β₁)) (B := T₁.B) (C := T₁.C) T₁.p p'₁ T₁.q ψ₁ act₁ hi₁)
    (mF₁ : EquivariantDmStackMorphism U(T₁) (schemeStack Y.scheme)
      (fst(T₁.p,T₁.q).vcomp M(Y,n₁,β₁).toBase) (schemeStackMap Y.structureMap) T₁.theory.F K₁.action bY₁)
    (j₁ : St W ⟶ St GP(Z₁,M(Y,n₁,β₁))) (ep₁ : j₁ ≫ pr[Z₁,M(Y,n₁,β₁)] ≅ l ≫ x'.left)
    (hg₁ : (j₁.vcomp (actFst (G := Z₁) M(Y,n₁,β₁).toBase)).vcomp (schemeStackMap δ₁.left) = t)
    {Z₂ : Over (Spec (.of ℂ))} [GrpObj Z₂]
    {bY₂ : DmStackGroupAction (G := Z₂) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (δ₂ : Z₂ ⟶ L)
    (ha₂ : bY₂.smul = (groupSchemeActionProductChangeGroup δ₂ YS(Y)).vcomp aY.smul)
    {p'₂ : St M(Y,n₂,β₂).X ⟶ St T₂.B} {ψ₂ : (show St M(Y,n₂,β₂).X ⟶ St T₂.B from T₂.p) ≅ p'₂}
    {act₂ : DmStackGroupAction (G := Z₂) M(Y,n₂,β₂).X M(Y,n₂,β₂).toBase}
    {hi₂ : act₂.smul.vcomp p'₂ = (pr[Z₂,M(Y,n₂,β₂)]).vcomp p'₂}
    (K₂ : TwoFiberProductActionPackage (M := M(Y,n₂,β₂)) (B := T₂.B) (C := T₂.C) T₂.p p'₂ T₂.q ψ₂ act₂ hi₂)
    (mF₂ : EquivariantDmStackMorphism U(T₂) (schemeStack Y.scheme)
      (fst(T₂.p,T₂.q).vcomp M(Y,n₂,β₂).toBase) (schemeStackMap Y.structureMap) T₂.theory.F K₂.action bY₂)
    (j₂ : St W ⟶ St GP(Z₂,M(Y,n₂,β₂))) (ep₂ : j₂ ≫ pr[Z₂,M(Y,n₂,β₂)] ≅ l ≫ y'.left)
    (hg₂ : (j₂.vcomp (actFst (G := Z₂) M(Y,n₂,β₂).toBase)).vcomp (schemeStackMap δ₂.left) = t)
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (w : St Q.X ⟶ St W)
    (ea₁ : j₁ ≫ act₁.smul ≅ l ≫ x'.left) (ea₂ : j₂ ≫ act₂.smul ≅ l ≫ y'.left)
    (v₁ : (l ≫ x'.left) ≫ T₁.p ≅ (l ≫ x'.left) ≫ T₁.p)
    (v₂ : (l ≫ y'.left) ≫ T₂.p ≅ (l ≫ y'.left) ≫ T₂.p) :
    let u := whiskerLeftIso pr[Z,M(Y,k,β)] ψ ≪≫ @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := St GP(Z,M(Y,k,β))) (G := St T.B)) _ _ hi.symm ≪≫ whiskerLeftIso act.smul ψ.symm
    let ec := (α_ l g.left T.p) ≪≫ whiskerLeftIso l c ≪≫ (α_ l q.left γ.left).symm
    let u₁ := whiskerLeftIso pr[Z₁,M(Y,n₁,β₁)] ψ₁ ≪≫ @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := St GP(Z₁,M(Y,n₁,β₁))) (G := St T₁.B)) _ _ hi₁.symm ≪≫ whiskerLeftIso act₁.smul ψ₁.symm
    let ec₁ := (α_ l x'.left T₁.p) ≪≫ whiskerLeftIso l e₁ ≪≫ (α_ l q.left a₁.left).symm
    let u₂ := whiskerLeftIso pr[Z₂,M(Y,n₂,β₂)] ψ₂ ≪≫ @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := St GP(Z₂,M(Y,n₂,β₂))) (G := St T₂.B)) _ _ hi₂.symm ≪≫ whiskerLeftIso act₂.smul ψ₂.symm
    let ec₂ := (α_ l y'.left T₂.p) ≪≫ whiskerLeftIso l e₂ ≪≫ (α_ l q.left a₂.left).symm
    bigJFixed_normalized_loop T₁.p pr[Z₁,M(Y,n₁,β₁)] act₁.smul u₁ j₁ (l ≫ x'.left) ep₁ ea₁ w v₁ →
    bigJFixed_normalized_loop T₂.p pr[Z₂,M(Y,n₂,β₂)] act₂.smul u₂ j₂ (l ≫ y'.left) ep₂ ea₂ w v₂ →
    ∃ (ea : j ≫ act.smul ≅ l ≫ g.left) (v : (l ≫ g.left) ≫ T.p ≅ (l ≫ g.left) ≫ T.p)
      (η : l ≫ q.left ≅ l ≫ q.left),
      bigJFixed_normalized_loop T.p pr[Z,M(Y,k,β)] act.smul u j (l ≫ g.left) ep ea w v ∧
      ec ≪≫ whiskerRightIso η γ.left = v ≪≫ ec ∧
      ec₁ ≪≫ whiskerRightIso η a₁.left = v₁ ≪≫ ec₁ ∧
      ec₂ ≪≫ whiskerRightIso η a₂.left = v₂ ≪≫ ec₂ := by
  intro u ec u₁ ec₁ u₂ ec₂ h₁ h₂
  obtain ⟨h₁,l₁⟩ := (bigJFixed_normalized_loop_iff ..).mp h₁
  obtain ⟨h₂,l₂⟩ := (bigJFixed_normalized_loop_iff ..).mp h₂
  obtain ⟨η,hη₁,hη₂⟩ := bigJFixed_prefix_loop (Q := W) cart ec₁ ec₂ v₁ v₂
  have hw := bigJFixed_prefix_unit (Q := W) cart ec₁ ec₂ v₁ v₂ η hη₁ hη₂ w h₁ h₂
  have hz := bigJFixed_prefix_changed_binary μ μ₁ μ₂ a₁ a₂ x' y' g G q γ H e₁ e₂ c hcell l t
    δ ha K mF j ep hg δ₁ ha₁ K₁ mF₁ j₁ ep₁ hg₁ δ₂ ha₂ K₂ mF₂ j₂ ep₂ hg₂ η
  obtain ⟨ea,he⟩ := hz.mpr ⟨⟨ea₁,(l₁ _ _ ec₁ η).mpr hη₁⟩,⟨ea₂,(l₂ _ _ ec₂ η).mpr hη₂⟩⟩
  obtain ⟨v,hv,hη⟩ := bigJFixed_normalized_lift T.p _ _ u j _ ep ea _ _ ec η he w hw
  exact ⟨ea,v,η,hv,hη,hη₁,hη₂⟩
end Assembly
end HodgeAtoms.Stack
