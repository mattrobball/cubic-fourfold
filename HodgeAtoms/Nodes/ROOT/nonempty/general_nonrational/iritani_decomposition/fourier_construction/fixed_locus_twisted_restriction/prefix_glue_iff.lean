module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_translates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_compare
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack


set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
open CategoryTheory.Pseudofunctor (CoGrothendieck)

open MarkedCurveSections
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (StackInGroupoids.toSchPseudofunctor A).obj ⟨op S⟩
local notation "dom(" a "," d ")" => (ap(Over.Hom.left a,_)).obj d
local notation "pt(" e "," S "," x ")" => ((e).hom.as.app ⟨op S⟩).toNatTrans.app x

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

local notation "cutAt(" S "," d ")" => H.glue (CoGrothendieck.mk S d)
local notation "u₁(" S "," r "," h ")" => pt(e₁,S,r) ≫ (ap(a₁.left,S)).map h
local notation "u₂(" S "," r "," h ")" => pt(e₂,S,r) ≫ (ap(a₂.left,S)).map h


open MonoidalCategory
local notation "base(" m "," a "," r ")" =>
  ((m).family ((ap(Over.Hom.left a,_)).obj dom(q,r))).space
include hcell in
/-- At an arbitrary parameter, a translated map agrees with transport
by a loop if and only if this holds for both translated pieces. -/
theorem bigJFixed_prefix_glue_iff (S : Scheme.{0}) (r : ob(Q.X,S))
    (h : dom(q,r) ⟶ dom(q,r)) {L : Over (Spec (.of ℂ))} [GrpObj L]
    {aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    {t : ∀ V : Scheme.{0}, (V ⟶ S) → ob(schemeStack L.left,V)}
    {B : base(μ,γ,r).left.obj ⟶ yoneda.obj Y.scheme}
    {B₁ : base(μ₁,a₁,r).left.obj ⟶ yoneda.obj Y.scheme}
    {B₂ : base(μ₂,a₂,r).left.obj ⟶ yoneda.obj Y.scheme}
    (hB : bigJFixed_prefix_translates aY t base(μ,γ,r).hom.hom
      (μ.domainValue dom(g,r) (pt(c,S,r))) B)
    (hB₁ : bigJFixed_prefix_translates aY t base(μ₁,a₁,r).hom.hom
      (μ₁.domainValue dom(x',r) (pt(e₁,S,r))) B₁)
    (hB₂ : bigJFixed_prefix_translates aY t base(μ₂,a₂,r).hom.hom
      (μ₂.domainValue dom(y',r) (pt(e₂,S,r))) B₂) :
    μ.domainValue dom(g,r) (pt(c,S,r) ≫ (ap(γ.left,S)).map h) = B ↔
    μ₁.domainValue dom(x',r) (u₁(S,r,h)) = B₁ ∧
    μ₂.domainValue dom(y',r) (u₂(S,r,h)) = B₂ := by
  have initial := gluedMaps_compare μ μ₁ μ₂ a₁ a₂ x' y' g G q γ H e₁ e₂ c hcell S r
    dom(q,r) (𝟙 _) (μ.domainValue dom(g,r) (pt(c,S,r)))
  erw [(ap(γ.left,S)).map_id,Category.comp_id,(ap(a₁.left,S)).map_id,Category.comp_id,
    (ap(a₂.left,S)).map_id,Category.comp_id] at initial
  obtain ⟨h₁,h₂⟩ := initial.mp rfl
  have el := bigJFixed_prefix_restrict hB hB₁ (cutAt(S,dom(q,r))).left.left.hom
    (congrArg (fun a => a.hom) (cutAt(S,dom(q,r))).left.w) h₁
  have er := bigJFixed_prefix_restrict hB hB₂ (cutAt(S,dom(q,r))).right.left.hom
    (congrArg (fun a => a.hom) (cutAt(S,dom(q,r))).right.w) h₂
  rw [el,er]
  exact gluedMaps_compare μ μ₁ μ₂ a₁ a₂ x' y' g G q γ H e₁ e₂ c hcell S r dom(q,r) h B
end Assembly
end HodgeAtoms.Stack
