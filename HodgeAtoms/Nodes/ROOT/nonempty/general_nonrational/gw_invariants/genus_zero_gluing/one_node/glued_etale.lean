module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_full
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_objects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_restriction

import HodgeAtoms.Nodes.def.stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.open_image
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)
/-- The value of the stable maps at the mark `i`. -/
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)
open CategoryTheory.Pseudofunctor (CoGrothendieck)

open MarkedCurveSections
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (StackInGroupoids.toSchPseudofunctor A).obj ⟨op S⟩
local notation "dom(" a "," d ")" => (ap(Over.Hom.left a,_)).obj d
local notation "pt(" e "," S "," x ")" => ((e).hom.as.app ⟨op S⟩).toNatTrans.app x

section Assembly
variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {P Q D : StackOver (Spec (.of ℂ))}
    (x : StackOver.Hom P M(Y,n₁,β₁)) (y : StackOver.Hom P M(Y,n₂,β₂))
    (hPcart : IsTwoCartesian x.left y.left M(Y,n₁,β₁).toBase M(Y,n₂,β₂).toBase)
    {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂} {T : PrestableTheory Y k β}
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (a₁ : StackOver.Hom D T₁.base) (a₂ : StackOver.Hom D T₂.base)
    (hDcart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (test : StackOver.Hom P (schemeOverStack sq(Y.over)))
    (i : StackOver.Hom (schemeOverStack Y.over) (schemeOverStack sq(Y.over)))
    (hi : i.left = schemeStackMap (pullback.lift (𝟙 Y.over.left) (𝟙 Y.over.left) rfl))
    (hcellx : Nonempty (Cell(P.X, schemeStack Y.over.left;
      test.left.vcomp (schemeStackMap (pullback.fst Y.over.hom Y.over.hom)),
      x.left.vcomp value(Y,n₁,β₁,i₁))))
    (hcelly : Nonempty (Cell(P.X, schemeStack Y.over.left;
      test.left.vcomp (schemeStackMap (pullback.snd Y.over.hom Y.over.hom)),
      y.left.vcomp value(Y,n₂,β₂,i₂))))
    (j : StackOver.Hom Q (StackOver.twoFibreProduct test i)) (hj : j.left.IsFiberwiseEquiv)
    (x' : StackOver.Hom Q M(Y,n₁,β₁)) (y' : StackOver.Hom Q M(Y,n₂,β₂)) (g : StackOver.Hom Q M(Y,k,β))
    (hx'cell : Nonempty (Cell(Q.X, M(Y,n₁,β₁).X; j.left.vcomp matched(test,i,x,M(Y,n₁,β₁)).left, x'.left)))
    (hy'cell : Nonempty (Cell(Q.X, M(Y,n₂,β₂).X; j.left.vcomp matched(test,i,y,M(Y,n₂,β₂)).left, y'.left)))
    (G : OneNodeCutGluing Y i₁ i₂ e x' y' g) (q : StackOver.Hom Q D) (γ : StackOver.Hom D T.base)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, T₁.B; x'.left.vcomp T₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, T₂.B; y'.left.vcomp T₂.p, q.left.vcomp a₂.left))
    (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left)) (hcell : IsGluedCell μ μ₁ μ₂ G H e₁ e₂ c)

local notation "Target" => twoFibreProductStack T.p γ.left
local notation "phi" => twoFibreProductLift.{0,1} T.p γ.left g.left q.left c
local notation "cutAt(" S "," d ")" => H.glue (CoGrothendieck.mk S d)
local notation "u₁(" S "," r "," h ")" => pt(e₁,S,r) ≫ (ap(a₁.left,S)).map h
local notation "u₂(" S "," r "," h ")" => pt(e₂,S,r) ≫ (ap(a₂.left,S)).map h

include hPcart hi hcellx hcelly hj hx'cell hy'cell hDcart hcell in
/-- On an identified cut, a stable map comes from a matching pair exactly when the restriction to each marked piece is realized by a stable map of its prescribed class. -/
theorem gluedMaps_realizes (S : Scheme.{0}) (w : ob(Target,S)) :
    (∃ r : ob(Q.X,S), Nonempty ((ap(phi,S)).obj r ≅ w)) ↔
    μ₁.realizesDomainMap dom(a₁,w.snd) ((cutAt(S,w.snd)).left.left.hom ≫ μ.domainValue w.fst w.iso.hom) ∧
    μ₂.realizesDomainMap dom(a₂,w.snd) ((cutAt(S,w.snd)).right.left.hom ≫ μ.domainValue w.fst w.iso.hom) := by
  let v := μ.domainValue w.fst w.iso.hom
  have criterion (r : ob(Q.X,S)) (h : dom(q,r) ⟶ w.snd) :=
    gluedMaps_compare μ μ₁ μ₂ a₁ a₂ x' y' g G q γ H e₁ e₂ c hcell S r w.snd h v
  constructor
  · rintro ⟨r,⟨b⟩⟩
    have hw : (ap(T.p,S)).map b.hom.fst ≫ w.iso.hom =
        pt(c,S,r) ≫ (ap(γ.left,S)).map b.hom.snd := b.hom.w
    have he := (μ.domainValue_lift (x := dom(g,r)) (x' := w.fst)
      (pt(c,S,r) ≫ (ap(γ.left,S)).map b.hom.snd) w.iso.hom).mpr ⟨b.hom.fst,hw⟩
    obtain ⟨L,R⟩ := (criterion r b.hom.snd).mp he
    exact ⟨⟨dom(x',r),u₁(S,r,b.hom.snd),L⟩,⟨dom(y',r),u₂(S,r,b.hom.snd),R⟩⟩
  · rintro ⟨l,r⟩
    obtain ⟨z,h,hl,hr⟩ := matchingPairObjects x y hPcart μ μ₁ μ₂ a₁ a₂ hDcart test i hi
      hcellx hcelly j hj x' y' hx'cell hy'cell q γ H e₁ e₂ S w.snd v l r
    obtain ⟨f,hf⟩ := (μ.domainValue_lift (x := dom(g,z)) (x' := w.fst)
      (pt(c,S,z) ≫ (ap(γ.left,S)).map h) w.iso.hom).mp ((criterion z h).mpr ⟨hl,hr⟩)
    let t : (ap(phi,S)).obj z ⟶ w := { fst := f, snd := h, w := hf }
    exact ⟨z,⟨asIso t⟩⟩

include hPcart hi hcellx hcelly hj hx'cell hy'cell hDcart hcell in
/-- The locus of lifts is the intersection of the two open loci for the restricted maps. -/
theorem gluedMaps_image (S : Scheme.{0}) (w : ob(Target,S)) :
    ∃ O : S.Opens, ∀ (V : Scheme.{0}) (p : V ⟶ S),
      (∃ r : ob(Q.X,V), Nonempty ((ap(phi,V)).obj r ≅
        ((Target).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj w)) ↔ Set.range p ⊆ O := by
  let v := μ.domainValue w.fst w.iso.hom
  have hv := μ.domainValue_over w.fst w.iso.hom
  have hb₁ : ((ap(T₁.theory.b,S)).obj dom(a₁,w.snd)).down.as =
      ((ap(T.theory.b,S)).obj dom(γ,w.snd)).down.as :=
    congrArg (fun f : StackInGroupoids.Hom D.X (schemeStack (Spec (.of ℂ))) =>
      ((ap(f,S)).obj w.snd).down.as) ((Over.w a₁).trans (Over.w γ).symm)
  have hc₁ : (cutAt(S,w.snd)).left.left.hom ≫ (μ.family dom(γ,w.snd)).space.hom.hom =
      (μ₁.family dom(a₁,w.snd)).space.hom.hom :=
    congrArg (fun k => k.hom) (Over.w (cutAt(S,w.snd)).left)
  obtain ⟨O₁,hO₁⟩ := μ₁.domainMapOpen markedMapOnFamilyOpen (fun {_} => μ₁.realizesDomainMap_iff) dom(a₁,w.snd)
    ((cutAt(S,w.snd)).left.left.hom ≫ v) (by
      unfold v
      rw [Category.assoc, hv, ← Category.assoc, hc₁, hb₁])
  have hb₂ : ((ap(T₂.theory.b,S)).obj dom(a₂,w.snd)).down.as =
      ((ap(T.theory.b,S)).obj dom(γ,w.snd)).down.as :=
    congrArg (fun f : StackInGroupoids.Hom D.X (schemeStack (Spec (.of ℂ))) =>
      ((ap(f,S)).obj w.snd).down.as) ((Over.w a₂).trans (Over.w γ).symm)
  have hc₂ : (cutAt(S,w.snd)).right.left.hom ≫ (μ.family dom(γ,w.snd)).space.hom.hom =
      (μ₂.family dom(a₂,w.snd)).space.hom.hom :=
    congrArg (fun k => k.hom) (Over.w (cutAt(S,w.snd)).right)
  obtain ⟨O₂,hO₂⟩ := μ₂.domainMapOpen markedMapOnFamilyOpen (fun {_} => μ₂.realizesDomainMap_iff) dom(a₂,w.snd)
    ((cutAt(S,w.snd)).right.left.hom ≫ v) (by
      unfold v
      rw [Category.assoc, hv, ← Category.assoc, hc₂, hb₂])
  refine ⟨O₁ ⊓ O₂, fun V p => ?_⟩
  let w' := ((Target).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj w
  let t : CoGrothendieck.mk V w' ⟶ CoGrothendieck.mk S w := ⟨p,𝟙 _⟩
  let d := (CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1,0} T.p γ.left)).map t
  have nat := μ.domainValue_natural γ.left t
  have hl := hO₁ V dom(a₁,w'.snd) ((CoGrothendieck.map a₁.left).map d)
  have hr := hO₂ V dom(a₂,w'.snd) ((CoGrothendieck.map a₂.left).map d)
  obtain ⟨eq₁,eq₂⟩ := cutRestriction_natural μ μ₁ μ₂ a₁ a₂ γ H (z := w.snd) (z' := w'.snd)
    d v (μ.domainValue w'.fst w'.iso.hom) nat
  erw [eq₁] at hl
  erw [eq₂] at hr
  exact (gluedMaps_realizes x y hPcart μ μ₁ μ₂ a₁ a₂ hDcart test i hi hcellx hcelly
    j hj x' y' g hx'cell hy'cell G q γ H e₁ e₂ c hcell V w').trans
      ((and_congr hl hr).trans Set.subset_inter_iff.symm)

end Assembly

/-- The matching stack maps étale to the stack of stable maps equipped with an ordered cut of their domain. Full faithfulness and the two open degree and stability conditions exhibit an open immersion. -/
theorem gluedMaps_etale {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} (_hβsum : β₁ + β₂ = β)
    {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {P Q D : StackOver (Spec (.of ℂ))} (_ : IsSeparatedDMFiniteType P) (_ : IsAlgebraicStack D.X)
    (x : StackOver.Hom P M(Y,n₁,β₁)) (y : StackOver.Hom P M(Y,n₂,β₂))
    (hPcart : IsTwoCartesian x.left y.left M(Y,n₁,β₁).toBase M(Y,n₂,β₂).toBase)
    {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂} {T : PrestableTheory Y k β}
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (a₁ : StackOver.Hom D T₁.base) (a₂ : StackOver.Hom D T₂.base)
    (hDcart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (test : StackOver.Hom P (schemeOverStack sq(Y.over)))
    (i : StackOver.Hom (schemeOverStack Y.over) (schemeOverStack sq(Y.over)))
    (hi : i.left = schemeStackMap (pullback.lift (𝟙 Y.over.left) (𝟙 Y.over.left) rfl))
    (hcellx : Nonempty (Cell(P.X, schemeStack Y.over.left;
      test.left.vcomp (schemeStackMap (pullback.fst Y.over.hom Y.over.hom)),
      x.left.vcomp value(Y,n₁,β₁,i₁))))
    (hcelly : Nonempty (Cell(P.X, schemeStack Y.over.left;
      test.left.vcomp (schemeStackMap (pullback.snd Y.over.hom Y.over.hom)),
      y.left.vcomp value(Y,n₂,β₂,i₂))))
    (j : StackOver.Hom Q (StackOver.twoFibreProduct test i)) (hj : j.left.IsFiberwiseEquiv)
    (x' : StackOver.Hom Q M(Y,n₁,β₁)) (y' : StackOver.Hom Q M(Y,n₂,β₂)) (g : StackOver.Hom Q M(Y,k,β))
    (hx'cell : Nonempty (Cell(Q.X, M(Y,n₁,β₁).X; j.left.vcomp matched(test,i,x,M(Y,n₁,β₁)).left, x'.left)))
    (hy'cell : Nonempty (Cell(Q.X, M(Y,n₂,β₂).X; j.left.vcomp matched(test,i,y,M(Y,n₂,β₂)).left, y'.left)))
    (G : OneNodeCutGluing Y i₁ i₂ e x' y' g) (q : StackOver.Hom Q D) (γ : StackOver.Hom D T.base)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, T₁.B; x'.left.vcomp T₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, T₂.B; y'.left.vcomp T₂.p, q.left.vcomp a₂.left))
    (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left)) (hcell : IsGluedCell μ μ₁ μ₂ G H e₁ e₂ c) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (show Q.X.toSchPseudofunctor ⟶ (twoFibreProductStack T.p γ.left).toSchPseudofunctor from
        twoFibreProductLift.{0, 1} T.p γ.left g.left q.left c) := by
  apply isRepresentableWith_etale_of_representableOpenImmersion
  apply representableOpenImmersion_of_open_essential_image (A:=Q.X) (B:=twoFibreProductStack T.p γ.left)
    (twoFibreProductLift.{0,1} T.p γ.left g.left q.left c)
  · exact gluedMaps_full x y hPcart μ μ₁ μ₂ a₁ a₂ hDcart test i hi j hj x' y' g
      hx'cell hy'cell G q γ H e₁ e₂ c hcell
  · exact gluedMaps_faithful x y hPcart μ₁ μ₂ a₁ a₂ test i j hj x' y' g
      hx'cell hy'cell q γ e₁ e₂ c
  · exact gluedMaps_image x y hPcart μ μ₁ μ₂ a₁ a₂ hDcart test i hi hcellx hcelly
      j hj x' y' g hx'cell hy'cell G q γ H e₁ e₂ c hcell
end HodgeAtoms.Stack
