module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_loops.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_binary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_presentation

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
/-- At the chosen group point the same loop on the product of prestable bases realizes the glued action and both component actions. -/
theorem bigJFixed_family_sections {W : StackInGroupoids.{0}} (l : St W ⟶ St Q.X)
    {L : Over (Spec (.of ℂ))} [GrpObj L]
    {aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (t : St W ⟶ St (schemeStack L.left))
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (w : St Q.X ⟶ St W)
    {s : St Q.X ⟶ St W} (us : s ≫ l ≅ 𝟙 (St Q.X))
    {P : (Cell(Q.X,T.B;g.left.vcomp T.p,g.left.vcomp T.p)) → Prop}
    {P₁ : (Cell(Q.X,T₁.B;x'.left.vcomp T₁.p,x'.left.vcomp T₁.p)) → Prop}
    {P₂ : (Cell(Q.X,T₂.B;y'.left.vcomp T₂.p,y'.left.vcomp T₂.p)) → Prop}
    (h : bigJFixed_section_loops l w us aY t g T P)
    (h₁ : bigJFixed_section_loops l w us aY t x' T₁ P₁)
    (h₂ : bigJFixed_section_loops l w us aY t y' T₂ P₂)
    {v₁ : Cell(Q.X,T₁.B;x'.left.vcomp T₁.p,x'.left.vcomp T₁.p)}
    {v₂ : Cell(Q.X,T₂.B;y'.left.vcomp T₂.p,y'.left.vcomp T₂.p)}
    (hv₁ : P₁ v₁) (hv₂ : P₂ v₂) :
    ∃ (v : Cell(Q.X,T.B;g.left.vcomp T.p,g.left.vcomp T.p)) (η : Cell(Q.X,D.X;q.left,q.left)),
      P v ∧ c ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) η γ.left = v ≪≫ c ∧
      e₁ ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) η a₁.left = v₁ ≪≫ e₁ ∧
      e₂ ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) η a₂.left = v₂ ≪≫ e₂ := by
  obtain ⟨R,hR,hp⟩ := (bigJFixed_section_loops_iff ..).mp h
  obtain ⟨R₁,hR₁,hp₁⟩ := (bigJFixed_section_loops_iff ..).mp h₁
  obtain ⟨R₂,hR₂,hp₂⟩ := (bigJFixed_section_loops_iff ..).mp h₂
  obtain ⟨u₁,hu₁,rfl⟩ := (hp₁ v₁).mp hv₁
  obtain ⟨u₂,hu₂,rfl⟩ := (hp₂ v₂).mp hv₂
  obtain ⟨u,η,hu,he,he₁,he₂⟩ := bigJFixed_family_binary μ μ₁ μ₂ a₁ a₂ x' y' g G q γ H e₁ e₂ c
    hcell l t cart w hR hR₁ hR₂ hu₁ hu₂
  exact ⟨_,bigJFixed_section_loop us q.left η,(hp _).mpr ⟨u,hu,rfl⟩,
    bigJFixed_section_presentation us c u η he,
    bigJFixed_section_presentation us e₁ u₁ η he₁,
    bigJFixed_section_presentation us e₂ u₂ η he₂⟩
end Assembly
end HodgeAtoms.Stack
