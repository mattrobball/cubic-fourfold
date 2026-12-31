module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_loops.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_binary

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
/-- On an actual one-node cut two realized loops produce a realized loop on the union with both projection equations. -/
theorem bigJFixed_family_binary {W : StackInGroupoids.{0}} (l : St W ⟶ St Q.X)
    {L : Over (Spec (.of ℂ))} [GrpObj L]
    {aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (t : St W ⟶ St (schemeStack L.left))
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (w : St Q.X ⟶ St W)
    {P : ((l ≫ g.left) ≫ T.p ≅ (l ≫ g.left) ≫ T.p) → Prop}
    {P₁ : ((l ≫ x'.left) ≫ T₁.p ≅ (l ≫ x'.left) ≫ T₁.p) → Prop}
    {P₂ : ((l ≫ y'.left) ≫ T₂.p ≅ (l ≫ y'.left) ≫ T₂.p) → Prop}
    (h : bigJFixed_family_loops l w aY t g T P)
    (h₁ : bigJFixed_family_loops l w aY t x' T₁ P₁)
    (h₂ : bigJFixed_family_loops l w aY t y' T₂ P₂)
    {v₁ : (l ≫ x'.left) ≫ T₁.p ≅ (l ≫ x'.left) ≫ T₁.p}
    {v₂ : (l ≫ y'.left) ≫ T₂.p ≅ (l ≫ y'.left) ≫ T₂.p}
    (hv₁ : P₁ v₁) (hv₂ : P₂ v₂) :
    let ec := (α_ l g.left T.p) ≪≫ whiskerLeftIso l c ≪≫ (α_ l q.left γ.left).symm
    let ec₁ := (α_ l x'.left T₁.p) ≪≫ whiskerLeftIso l e₁ ≪≫ (α_ l q.left a₁.left).symm
    let ec₂ := (α_ l y'.left T₂.p) ≪≫ whiskerLeftIso l e₂ ≪≫ (α_ l q.left a₂.left).symm
    ∃ (v : (l ≫ g.left) ≫ T.p ≅ (l ≫ g.left) ≫ T.p) (η : l ≫ q.left ≅ l ≫ q.left),
      P v ∧ ec ≪≫ whiskerRightIso η γ.left = v ≪≫ ec ∧
      ec₁ ≪≫ whiskerRightIso η a₁.left = v₁ ≪≫ ec₁ ∧
      ec₂ ≪≫ whiskerRightIso η a₂.left = v₂ ≪≫ ec₂ := by
  intro ec ec₁ ec₂
  obtain ⟨Z,hz,bY,δ,ha,p',ψ,act,hi,K,mF,j,ep,hg,hh⟩ := (bigJFixed_family_loops_iff ..).mp h
  obtain ⟨Z₁,hz₁,bY₁,δ₁,ha₁,p'₁,ψ₁,act₁,hi₁,K₁,mF₁,j₁,ep₁,hg₁,hh₁⟩ := (bigJFixed_family_loops_iff ..).mp h₁
  obtain ⟨Z₂,hz₂,bY₂,δ₂,ha₂,p'₂,ψ₂,act₂,hi₂,K₂,mF₂,j₂,ep₂,hg₂,hh₂⟩ := (bigJFixed_family_loops_iff ..).mp h₂
  obtain ⟨ea₁,hv₁⟩ := (hh₁ v₁).mp hv₁
  obtain ⟨ea₂,hv₂⟩ := (hh₂ v₂).mp hv₂
  obtain ⟨ea,v,η,hv,hη⟩ := bigJFixed_normalized_binary μ μ₁ μ₂ a₁ a₂ x' y' g G q γ H e₁ e₂ c hcell
    l t δ ha K mF j ep hg δ₁ ha₁ K₁ mF₁ j₁ ep₁ hg₁ δ₂ ha₂ K₂ mF₂ j₂ ep₂ hg₂ cart w
    ea₁ ea₂ v₁ v₂ hv₁ hv₂
  exact ⟨v,η,(hh v).mpr ⟨ea,hv⟩,hη⟩
end Assembly
end HodgeAtoms.Stack
