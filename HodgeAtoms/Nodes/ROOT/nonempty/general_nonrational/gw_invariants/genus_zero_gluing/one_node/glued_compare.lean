module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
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

include hcell in
theorem gluedMaps_compare (S : Scheme.{0}) (r : ob(Q.X,S)) (d : ob(D.X,S))
    (h : dom(q,r) ⟶ d) (v : (μ.family dom(γ,d)).space.left.obj ⟶ yoneda.obj Y.scheme) :
    μ.domainValue dom(g,r) (pt(c,S,r) ≫ (ap(γ.left,S)).map h) = v ↔
    μ₁.domainValue dom(x',r) (u₁(S,r,h)) = (cutAt(S,d)).left.left.hom ≫ v ∧
    μ₂.domainValue dom(y',r) (u₂(S,r,h)) = (cutAt(S,d)).right.left.hom ≫ v := by
  have famc : ∀ {m : ℕ} {βm : H₂(Y)} {Tm : PrestableTheory Y m βm} (mm : Tm.CurveModel)
      {a b c : ob(Tm.B, S)} (φ : a ⟶ b) (ψ : b ⟶ c),
      (mm.familyMap (φ ≫ ψ)).hom = (mm.familyMap φ).hom ≫ (mm.familyMap ψ).hom := by
    intro m βm Tm mm a b c φ ψ
    have e : (mm.familyMap (φ ≫ ψ)).hom =
        (familyHom ((mm.b.app ⟨op S⟩).toFunctor.map (φ ≫ ψ))).left.hom := rfl
    rw [e, CategoryTheory.Functor.map_comp, familyHom_comp_left_hom]
  have famid : ∀ {m : ℕ} {βm : H₂(Y)} {Tm : PrestableTheory Y m βm} (mm : Tm.CurveModel)
      {a : ob(Tm.B, S)}, (mm.familyMap (𝟙 a)).hom = 𝟙 _ := by
    intro m βm Tm mm a
    have e : (mm.familyMap (𝟙 a)).hom =
        (familyHom ((mm.b.app ⟨op S⟩).toFunctor.map (𝟙 a))).left.hom := rfl
    rw [e, CategoryTheory.Functor.map_id, familyHom_id]
    exact MarkedCurveFamily.id_left_hom (familyOf ((mm.b.app ⟨op S⟩).toFunctor.obj a))
  have fam_hom_inv : ∀ {m : ℕ} {βm : H₂(Y)} {Tm : PrestableTheory Y m βm} (mm : Tm.CurveModel)
      {a b : ob(Tm.B, S)} (φ : a ⟶ b),
      (mm.familyMap φ).hom ≫ (mm.familyMap (inv φ)).hom = 𝟙 _ := by
    intro m βm Tm mm a b φ
    rw [← famc, IsIso.hom_inv_id, famid]
  have fam_inv_hom : ∀ {m : ℕ} {βm : H₂(Y)} {Tm : PrestableTheory Y m βm} (mm : Tm.CurveModel)
      {a b : ob(Tm.B, S)} (φ : a ⟶ b),
      (mm.familyMap (inv φ)).hom ≫ (mm.familyMap φ).hom = 𝟙 _ := by
    intro m βm Tm mm a b φ
    rw [← famc, IsIso.inv_hom_id, famid]
  have famc_assoc : ∀ {m : ℕ} {βm : H₂(Y)} {Tm : PrestableTheory Y m βm} (mm : Tm.CurveModel)
      {a b c : ob(Tm.B, S)} (φ : a ⟶ b) (ψ : b ⟶ c) {W : SchemePresheaf}
      (t : (mm.family c).space.left.obj ⟶ W),
      (mm.familyMap φ).hom ≫ (mm.familyMap ψ).hom ≫ t = (mm.familyMap (φ ≫ ψ)).hom ≫ t := by
    intro m βm Tm mm a b c φ ψ W t
    rw [← Category.assoc, ← famc]
  have famhi_assoc : ∀ {m : ℕ} {βm : H₂(Y)} {Tm : PrestableTheory Y m βm} (mm : Tm.CurveModel)
      {a b : ob(Tm.B, S)} (φ : a ⟶ b) {W : SchemePresheaf} (t : (mm.family a).space.left.obj ⟶ W),
      (mm.familyMap φ).hom ≫ (mm.familyMap (inv φ)).hom ≫ t = t := by
    intro m βm Tm mm a b φ W t
    rw [famc_assoc, IsIso.hom_inv_id, famid, Category.id_comp]
  have famih_assoc : ∀ {m : ℕ} {βm : H₂(Y)} {Tm : PrestableTheory Y m βm} (mm : Tm.CurveModel)
      {a b : ob(Tm.B, S)} (φ : a ⟶ b) {W : SchemePresheaf} (t : (mm.family b).space.left.obj ⟶ W),
      (mm.familyMap (inv φ)).hom ≫ (mm.familyMap φ).hom ≫ t = t := by
    intro m βm Tm mm a b φ W t
    rw [famc_assoc, IsIso.inv_hom_id, famid, Category.id_comp]
  haveI famIsIso : ∀ {m : ℕ} {βm : H₂(Y)} {Tm : PrestableTheory Y m βm} (mm : Tm.CurveModel)
      {a b : ob(Tm.B, S)} (φ : a ⟶ b), IsIso (mm.familyMap φ).hom := by
    intro m βm Tm mm a b φ
    exact ⟨(mm.familyMap (inv φ)).hom, fam_hom_inv mm φ, fam_inv_hom mm φ⟩
  have hι : ∀ {m : ℕ} {βm : H₂(Y)} {Tm : PrestableTheory Y m βm} (mm : Tm.CurveModel)
      {D' : StackOver (Spec (.of ℂ))} (a : StackOver.Hom D' Tm.base)
      {p q₂ : ob(D'.X, S)} (f : p ⟶ q₂),
      HodgeAtoms.markedCurveTotalMap
        ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp a.left mm.b)).map
          ((CoGrothendieck.ι _ S).map f)) = (mm.familyMap ((ap(a.left, S)).map f)).hom := by
    intro m βm Tm mm D' a p q₂ f
    rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
    exact HodgeAtoms.markedCurveTotalMap_ι _
  have hHl : (H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom ≫
        (μ.familyMap ((ap(γ.left, S)).map h)).hom =
      (μ₁.familyMap ((ap(a₁.left, S)).map h)).hom ≫ (cutAt(S, d)).left.left.hom := by
    rw [← hι μ γ h, ← hι μ₁ a₁ h]
    exact H.left_comm ((CoGrothendieck.ι _ S).map h)
  have hHr : (H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom ≫
        (μ.familyMap ((ap(γ.left, S)).map h)).hom =
      (μ₂.familyMap ((ap(a₂.left, S)).map h)).hom ≫ (cutAt(S, d)).right.left.hom := by
    rw [← hι μ γ h, ← hι μ₂ a₂ h]
    exact H.right_comm ((CoGrothendieck.ι _ S).map h)
  have hHl_assoc : ∀ {W : SchemePresheaf} (t : (μ.family (dom(γ, d))).space.left.obj ⟶ W),
      (μ₁.familyMap ((ap(a₁.left, S)).map h)).hom ≫ (cutAt(S, d)).left.left.hom ≫ t =
        (H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom ≫
          (μ.familyMap ((ap(γ.left, S)).map h)).hom ≫ t := by
    intro W t
    rw [← Category.assoc ((μ₁.familyMap ((ap(a₁.left, S)).map h)).hom)
        ((cutAt(S, d)).left.left.hom) t, ← hHl,
      Category.assoc ((H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom)
        ((μ.familyMap ((ap(γ.left, S)).map h)).hom) t]
  have hHr_assoc : ∀ {W : SchemePresheaf} (t : (μ.family (dom(γ, d))).space.left.obj ⟶ W),
      (μ₂.familyMap ((ap(a₂.left, S)).map h)).hom ≫ (cutAt(S, d)).right.left.hom ≫ t =
        (H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom ≫
          (μ.familyMap ((ap(γ.left, S)).map h)).hom ≫ t := by
    intro W t
    rw [← Category.assoc ((μ₂.familyMap ((ap(a₂.left, S)).map h)).hom)
        ((cutAt(S, d)).right.left.hom) t, ← hHr,
      Category.assoc ((H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom)
        ((μ.familyMap ((ap(γ.left, S)).map h)).hom) t]
  have hHl' : (cutAt(S, d)).left.left.hom ≫ (μ.familyMap (inv ((ap(γ.left, S)).map h))).hom =
      (μ₁.familyMap (inv ((ap(a₁.left, S)).map h))).hom ≫
        (H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom := by
    apply (cancel_epi ((μ₁.familyMap ((ap(a₁.left, S)).map h)).hom)).mp
    simp only [Category.assoc, hHl_assoc, famhi_assoc, famih_assoc, fam_hom_inv,
      Category.id_comp]
    exact Category.comp_id _
  have hHr' : (cutAt(S, d)).right.left.hom ≫ (μ.familyMap (inv ((ap(γ.left, S)).map h))).hom =
      (μ₂.familyMap (inv ((ap(a₂.left, S)).map h))).hom ≫
        (H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom := by
    apply (cancel_epi ((μ₂.familyMap ((ap(a₂.left, S)).map h)).hom)).mp
    simp only [Category.assoc, hHr_assoc, famhi_assoc, famih_assoc, fam_hom_inv,
      Category.id_comp]
    exact Category.comp_id _
  have hHl'_assoc : ∀ {W : SchemePresheaf} (t : (μ.family (dom(γ, dom(q, r)))).space.left.obj ⟶ W),
      (cutAt(S, d)).left.left.hom ≫ (μ.familyMap (inv ((ap(γ.left, S)).map h))).hom ≫ t =
        (μ₁.familyMap (inv ((ap(a₁.left, S)).map h))).hom ≫
          (H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom ≫ t := by
    intro W t
    rw [← Category.assoc ((cutAt(S, d)).left.left.hom)
        ((μ.familyMap (inv ((ap(γ.left, S)).map h))).hom) t, hHl',
      Category.assoc ((μ₁.familyMap (inv ((ap(a₁.left, S)).map h))).hom)
        ((H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom) t]
  have hHr'_assoc : ∀ {W : SchemePresheaf} (t : (μ.family (dom(γ, dom(q, r)))).space.left.obj ⟶ W),
      (cutAt(S, d)).right.left.hom ≫ (μ.familyMap (inv ((ap(γ.left, S)).map h))).hom ≫ t =
        (μ₂.familyMap (inv ((ap(a₂.left, S)).map h))).hom ≫
          (H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom ≫ t := by
    intro W t
    rw [← Category.assoc ((cutAt(S, d)).right.left.hom)
        ((μ.familyMap (inv ((ap(γ.left, S)).map h))).hom) t, hHr',
      Category.assoc ((μ₂.familyMap (inv ((ap(a₂.left, S)).map h))).hom)
        ((H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom) t]
  have dv : ∀ {m : ℕ} {βm : H₂(Y)} {Tm : PrestableTheory Y m βm} (mm : Tm.CurveModel)
      (x : ob(M(Y, m, βm).X, S)) {dd : ob(Tm.B, S)}
      (b : (Tm.p.app ⟨op S⟩).toFunctor.obj x ⟶ dd),
      mm.domainValue x b = (mm.familyMap (inv b)).hom ≫
        (mm.total (CoGrothendieck.mk S x)).hom ≫
        yoneda.map (((stableMapFamily Y m βm).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            (((stableMapFamily Y m βm).obj (CoGrothendieck.mk S x)).base.hom)) :=
    by
    intro m βm Tm mm x dd b
    rfl
  have tgtL : yoneda.map (G.glue (CoGrothendieck.mk S r)).left ≫
        yoneda.map (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom)) =
      yoneda.map (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S (dom(x', r)))).fiber.of.obj.map ≫
        pullback.fst Y.structureMap
          (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S (dom(x', r)))).base.hom)) := by
    rw [← yoneda.map_comp]
    congr 1
    exact (G.glue (CoGrothendieck.mk S r)).left_map
  have tgtR : yoneda.map (G.glue (CoGrothendieck.mk S r)).right ≫
        yoneda.map (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom)) =
      yoneda.map (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S (dom(y', r)))).fiber.of.obj.map ≫
        pullback.fst Y.structureMap
          (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S (dom(y', r)))).base.hom)) := by
    rw [← yoneda.map_comp]
    congr 1
    exact (G.glue (CoGrothendieck.mk S r)).right_map
  have tgtL' : (G.glue (CoGrothendieck.mk S r)).left ≫
        (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom)) =
      ((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S (dom(x', r)))).fiber.of.obj.map ≫
        pullback.fst Y.structureMap
          (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S (dom(x', r)))).base.hom) :=
    (G.glue (CoGrothendieck.mk S r)).left_map
  have tgtR' : (G.glue (CoGrothendieck.mk S r)).right ≫
        (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom)) =
      ((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S (dom(y', r)))).fiber.of.obj.map ≫
        pullback.fst Y.structureMap
          (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S (dom(y', r)))).base.hom) :=
    (G.glue (CoGrothendieck.mk S r)).right_map
  have hcL := hcell.left (CoGrothendieck.mk S r)
  have hcR := hcell.right (CoGrothendieck.mk S r)
  have hcL' : (μ₁.familyMap (pt(e₁, S, r))).hom ≫
        (H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom =
      (μ₁.total (CoGrothendieck.mk S (dom(x', r)))).hom ≫
        yoneda.map (G.glue (CoGrothendieck.mk S r)).left ≫
        (μ.total (CoGrothendieck.mk S (dom(g, r)))).inv ≫ (μ.familyMap (pt(c, S, r))).hom := by
    calc (μ₁.familyMap (pt(e₁, S, r))).hom ≫
          (H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom
        = (μ₁.total (CoGrothendieck.mk S (dom(x', r)))).hom ≫
            (μ₁.total (CoGrothendieck.mk S (dom(x', r)))).inv ≫
            (μ₁.familyMap (pt(e₁, S, r))).hom ≫
            (H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom := by
          rw [Iso.hom_inv_id_assoc]
      _ = (μ₁.total (CoGrothendieck.mk S (dom(x', r)))).hom ≫
            yoneda.map (G.glue (CoGrothendieck.mk S r)).left ≫
            (μ.total (CoGrothendieck.mk S (dom(g, r)))).inv ≫ (μ.familyMap (pt(c, S, r))).hom :=
          congrArg ((μ₁.total (CoGrothendieck.mk S (dom(x', r)))).hom ≫ ·) hcL
  have hcR' : (μ₂.familyMap (pt(e₂, S, r))).hom ≫
        (H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom =
      (μ₂.total (CoGrothendieck.mk S (dom(y', r)))).hom ≫
        yoneda.map (G.glue (CoGrothendieck.mk S r)).right ≫
        (μ.total (CoGrothendieck.mk S (dom(g, r)))).inv ≫ (μ.familyMap (pt(c, S, r))).hom := by
    calc (μ₂.familyMap (pt(e₂, S, r))).hom ≫
          (H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom
        = (μ₂.total (CoGrothendieck.mk S (dom(y', r)))).hom ≫
            (μ₂.total (CoGrothendieck.mk S (dom(y', r)))).inv ≫
            (μ₂.familyMap (pt(e₂, S, r))).hom ≫
            (H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom := by
          rw [Iso.hom_inv_id_assoc]
      _ = (μ₂.total (CoGrothendieck.mk S (dom(y', r)))).hom ≫
            yoneda.map (G.glue (CoGrothendieck.mk S r)).right ≫
            (μ.total (CoGrothendieck.mk S (dom(g, r)))).inv ≫ (μ.familyMap (pt(c, S, r))).hom :=
          congrArg ((μ₂.total (CoGrothendieck.mk S (dom(y', r)))).hom ≫ ·) hcR
  have hcL'_assoc : ∀ {W : SchemePresheaf} (t : (μ.family (dom(γ, dom(q, r)))).space.left.obj ⟶ W),
      (μ₁.familyMap (pt(e₁, S, r))).hom ≫
        (H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom ≫ t =
      (μ₁.total (CoGrothendieck.mk S (dom(x', r)))).hom ≫
        yoneda.map (G.glue (CoGrothendieck.mk S r)).left ≫
        (μ.total (CoGrothendieck.mk S (dom(g, r)))).inv ≫ (μ.familyMap (pt(c, S, r))).hom ≫ t := by
    intro W t
    rw [← Category.assoc ((μ₁.familyMap (pt(e₁, S, r))).hom)
        ((H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom) t, hcL']
    simp only [Category.assoc]
  have hcR'_assoc : ∀ {W : SchemePresheaf} (t : (μ.family (dom(γ, dom(q, r)))).space.left.obj ⟶ W),
      (μ₂.familyMap (pt(e₂, S, r))).hom ≫
        (H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom ≫ t =
      (μ₂.total (CoGrothendieck.mk S (dom(y', r)))).hom ≫
        yoneda.map (G.glue (CoGrothendieck.mk S r)).right ≫
        (μ.total (CoGrothendieck.mk S (dom(g, r)))).inv ≫ (μ.familyMap (pt(c, S, r))).hom ≫ t := by
    intro W t
    rw [← Category.assoc ((μ₂.familyMap (pt(e₂, S, r))).hom)
        ((H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom) t, hcR']
    simp only [Category.assoc]
  have hK1 : (H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom ≫
        (μ.familyMap (inv (pt(c, S, r)))).hom ≫ (μ.total (CoGrothendieck.mk S (dom(g, r)))).hom =
      (μ₁.familyMap (inv (pt(e₁, S, r)))).hom ≫ (μ₁.total (CoGrothendieck.mk S (dom(x', r)))).hom ≫
        yoneda.map (G.glue (CoGrothendieck.mk S r)).left := by
    apply (cancel_epi ((μ₁.familyMap (pt(e₁, S, r))).hom)).mp
    simp only [Category.assoc, hcL'_assoc, famhi_assoc, famih_assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]
  have hK2 : (H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom ≫
        (μ.familyMap (inv (pt(c, S, r)))).hom ≫ (μ.total (CoGrothendieck.mk S (dom(g, r)))).hom =
      (μ₂.familyMap (inv (pt(e₂, S, r)))).hom ≫ (μ₂.total (CoGrothendieck.mk S (dom(y', r)))).hom ≫
        yoneda.map (G.glue (CoGrothendieck.mk S r)).right := by
    apply (cancel_epi ((μ₂.familyMap (pt(e₂, S, r))).hom)).mp
    simp only [Category.assoc, hcR'_assoc, famhi_assoc, famih_assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · have step1 : (cutAt(S, d)).left.left.hom ≫ v =
          (μ₁.familyMap (inv ((ap(a₁.left, S)).map h))).hom ≫
            (H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom ≫
            (μ.familyMap (inv (pt(c, S, r)))).hom ≫ (μ.total (CoGrothendieck.mk S (dom(g, r)))).hom ≫
            yoneda.map (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
              pullback.fst Y.structureMap
                (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom)) := by
        rw [← hv, dv μ (dom(g, r)) (pt(c, S, r) ≫ (ap(γ.left, S)).map h), IsIso.inv_comp]
        simp only [Category.assoc, ← famc_assoc, hHl'_assoc]
      have step2 : (μ₁.familyMap (inv ((ap(a₁.left, S)).map h))).hom ≫
            (H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom ≫
            (μ.familyMap (inv (pt(c, S, r)))).hom ≫ (μ.total (CoGrothendieck.mk S (dom(g, r)))).hom ≫
            yoneda.map (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
              pullback.fst Y.structureMap
                (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom)) =
          (μ₁.familyMap (inv ((ap(a₁.left, S)).map h))).hom ≫
            (μ₁.familyMap (inv (pt(e₁, S, r)))).hom ≫
            (μ₁.total (CoGrothendieck.mk S (dom(x', r)))).hom ≫
            yoneda.map (((stableMapFamily Y n₁ β₁).obj
              (CoGrothendieck.mk S (dom(x', r)))).fiber.of.obj.map ≫
              pullback.fst Y.structureMap
                (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S (dom(x', r)))).base.hom)) := by
        have hk := congrArg (· ≫ yoneda.map
          (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom))) hK1
        calc (μ₁.familyMap (inv ((ap(a₁.left, S)).map h))).hom ≫
              (H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom ≫
              (μ.familyMap (inv (pt(c, S, r)))).hom ≫ (μ.total (CoGrothendieck.mk S (dom(g, r)))).hom ≫
              yoneda.map (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
                pullback.fst Y.structureMap
                  (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom))
            = (μ₁.familyMap (inv ((ap(a₁.left, S)).map h))).hom ≫
                ((((H.glue (CoGrothendieck.mk S (dom(q, r)))).left.left.hom ≫
                    (μ.familyMap (inv (pt(c, S, r)))).hom) ≫
                  (μ.total (CoGrothendieck.mk S (dom(g, r)))).hom) ≫
                yoneda.map (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
                  pullback.fst Y.structureMap
                    (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom))) := by
              simp only [Category.assoc]
          _ = (μ₁.familyMap (inv ((ap(a₁.left, S)).map h))).hom ≫
                ((((μ₁.familyMap (inv (pt(e₁, S, r)))).hom ≫
                    (μ₁.total (CoGrothendieck.mk S (dom(x', r)))).hom) ≫
                  yoneda.map (G.glue (CoGrothendieck.mk S r)).left) ≫
                yoneda.map (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
                  pullback.fst Y.structureMap
                    (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom))) :=
              by
                have hk2 := congrArg ((μ₁.familyMap (inv ((ap(a₁.left, S)).map h))).hom ≫ ·) hk
                simpa only [Category.assoc] using hk2
          _ = (μ₁.familyMap (inv ((ap(a₁.left, S)).map h))).hom ≫
                (μ₁.familyMap (inv (pt(e₁, S, r)))).hom ≫
                (μ₁.total (CoGrothendieck.mk S (dom(x', r)))).hom ≫
                yoneda.map (((stableMapFamily Y n₁ β₁).obj
                  (CoGrothendieck.mk S (dom(x', r)))).fiber.of.obj.map ≫
                  pullback.fst Y.structureMap
                    (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S (dom(x', r)))).base.hom)) := by
              simp only [Category.assoc, tgtL]
      rw [step1, step2, dv μ₁ (dom(x', r)) (pt(e₁, S, r) ≫ (ap(a₁.left, S)).map h),
        IsIso.inv_comp, famc μ₁ (inv ((ap(a₁.left, S)).map h)) (inv (pt(e₁, S, r)))]
      simp only [Category.assoc]
    · have step1 : (cutAt(S, d)).right.left.hom ≫ v =
          (μ₂.familyMap (inv ((ap(a₂.left, S)).map h))).hom ≫
            (H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom ≫
            (μ.familyMap (inv (pt(c, S, r)))).hom ≫ (μ.total (CoGrothendieck.mk S (dom(g, r)))).hom ≫
            yoneda.map (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
              pullback.fst Y.structureMap
                (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom)) := by
        rw [← hv, dv μ (dom(g, r)) (pt(c, S, r) ≫ (ap(γ.left, S)).map h), IsIso.inv_comp]
        simp only [Category.assoc, ← famc_assoc, hHr'_assoc]
      have step2 : (μ₂.familyMap (inv ((ap(a₂.left, S)).map h))).hom ≫
            (H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom ≫
            (μ.familyMap (inv (pt(c, S, r)))).hom ≫ (μ.total (CoGrothendieck.mk S (dom(g, r)))).hom ≫
            yoneda.map (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
              pullback.fst Y.structureMap
                (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom)) =
          (μ₂.familyMap (inv ((ap(a₂.left, S)).map h))).hom ≫
            (μ₂.familyMap (inv (pt(e₂, S, r)))).hom ≫
            (μ₂.total (CoGrothendieck.mk S (dom(y', r)))).hom ≫
            yoneda.map (((stableMapFamily Y n₂ β₂).obj
              (CoGrothendieck.mk S (dom(y', r)))).fiber.of.obj.map ≫
              pullback.fst Y.structureMap
                (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S (dom(y', r)))).base.hom)) := by
        have hk := congrArg (· ≫ yoneda.map
          (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom))) hK2
        calc (μ₂.familyMap (inv ((ap(a₂.left, S)).map h))).hom ≫
              (H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom ≫
              (μ.familyMap (inv (pt(c, S, r)))).hom ≫ (μ.total (CoGrothendieck.mk S (dom(g, r)))).hom ≫
              yoneda.map (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
                pullback.fst Y.structureMap
                  (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom))
            = (μ₂.familyMap (inv ((ap(a₂.left, S)).map h))).hom ≫
                ((((H.glue (CoGrothendieck.mk S (dom(q, r)))).right.left.hom ≫
                    (μ.familyMap (inv (pt(c, S, r)))).hom) ≫
                  (μ.total (CoGrothendieck.mk S (dom(g, r)))).hom) ≫
                yoneda.map (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
                  pullback.fst Y.structureMap
                    (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom))) := by
              simp only [Category.assoc]
          _ = (μ₂.familyMap (inv ((ap(a₂.left, S)).map h))).hom ≫
                ((((μ₂.familyMap (inv (pt(e₂, S, r)))).hom ≫
                    (μ₂.total (CoGrothendieck.mk S (dom(y', r)))).hom) ≫
                  yoneda.map (G.glue (CoGrothendieck.mk S r)).right) ≫
                yoneda.map (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
                  pullback.fst Y.structureMap
                    (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom))) :=
              by
                have hk2 := congrArg ((μ₂.familyMap (inv ((ap(a₂.left, S)).map h))).hom ≫ ·) hk
                simpa only [Category.assoc] using hk2
          _ = (μ₂.familyMap (inv ((ap(a₂.left, S)).map h))).hom ≫
                (μ₂.familyMap (inv (pt(e₂, S, r)))).hom ≫
                (μ₂.total (CoGrothendieck.mk S (dom(y', r)))).hom ≫
                yoneda.map (((stableMapFamily Y n₂ β₂).obj
                  (CoGrothendieck.mk S (dom(y', r)))).fiber.of.obj.map ≫
                  pullback.fst Y.structureMap
                    (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S (dom(y', r)))).base.hom)) := by
              simp only [Category.assoc, tgtR]
      rw [step1, step2, dv μ₂ (dom(y', r)) (pt(e₂, S, r) ≫ (ap(a₂.left, S)).map h),
        IsIso.inv_comp, famc μ₂ (inv ((ap(a₂.left, S)).map h)) (inv (pt(e₂, S, r)))]
      simp only [Category.assoc]
  · intro hcon
    obtain ⟨h1, h2⟩ := hcon
    have hwA : ∃ w : ((stableMapCurve Y k β).obj (CoGrothendieck.mk S (dom(g, r)))) ⟶
        Y.scheme, yoneda.map w = (μ.total (CoGrothendieck.mk S (dom(g, r)))).inv ≫
          (μ.familyMap (pt(c, S, r) ≫ (ap(γ.left, S)).map h)).hom ≫ v :=
      ⟨yoneda.preimage _, yoneda.map_preimage _⟩
    obtain ⟨w, hw⟩ := hwA
    have keyL : ((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S (dom(x', r)))).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S (dom(x', r)))).base.hom) =
        (G.glue (CoGrothendieck.mk S r)).left ≫ w := by
      have h1' : (μ₁.total (CoGrothendieck.mk S (dom(x', r)))).hom ≫
            yoneda.map (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S (dom(x', r)))).fiber.of.obj.map ≫
              pullback.fst Y.structureMap
                (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S (dom(x', r)))).base.hom)) =
          (μ₁.familyMap (pt(e₁, S, r))).hom ≫ (μ₁.familyMap ((ap(a₁.left, S)).map h)).hom ≫
            (cutAt(S, d)).left.left.hom ≫ v := by
        calc (μ₁.total (CoGrothendieck.mk S (dom(x', r)))).hom ≫
              yoneda.map (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S (dom(x', r)))).fiber.of.obj.map ≫
                pullback.fst Y.structureMap
                  (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S (dom(x', r)))).base.hom))
            = ((μ₁.familyMap (pt(e₁, S, r) ≫ (ap(a₁.left, S)).map h)).hom ≫
                (μ₁.familyMap (inv (pt(e₁, S, r) ≫ (ap(a₁.left, S)).map h))).hom) ≫
                (μ₁.total (CoGrothendieck.mk S (dom(x', r)))).hom ≫
                yoneda.map (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S (dom(x', r)))).fiber.of.obj.map ≫
                  pullback.fst Y.structureMap
                    (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S (dom(x', r)))).base.hom)) := by
              rw [fam_hom_inv, Category.id_comp]
          _ = (μ₁.familyMap (pt(e₁, S, r) ≫ (ap(a₁.left, S)).map h)).hom ≫
                μ₁.domainValue (dom(x', r)) (pt(e₁, S, r) ≫ (ap(a₁.left, S)).map h) := by
              simp only [dv μ₁ (dom(x', r)) (pt(e₁, S, r) ≫ (ap(a₁.left, S)).map h),
                Category.assoc]
          _ = (μ₁.familyMap (pt(e₁, S, r) ≫ (ap(a₁.left, S)).map h)).hom ≫
                ((cutAt(S, d)).left.left.hom ≫ v) := by
              rw [h1]
          _ = (μ₁.familyMap (pt(e₁, S, r))).hom ≫ (μ₁.familyMap ((ap(a₁.left, S)).map h)).hom ≫
                (cutAt(S, d)).left.left.hom ≫ v := by
              rw [famc μ₁ (pt(e₁, S, r)) ((ap(a₁.left, S)).map h)]
              simp only [Category.assoc]
      have h1'' : yoneda.map (((stableMapFamily Y n₁ β₁).obj
            (CoGrothendieck.mk S (dom(x', r)))).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S (dom(x', r)))).base.hom)) =
          yoneda.map (G.glue (CoGrothendieck.mk S r)).left ≫
            ((μ.total (CoGrothendieck.mk S (dom(g, r)))).inv ≫
              (μ.familyMap (pt(c, S, r) ≫ (ap(γ.left, S)).map h)).hom ≫ v) := by
        apply (cancel_epi ((μ₁.total (CoGrothendieck.mk S (dom(x', r)))).hom)).mp
        simp only [Category.assoc, h1', hHl_assoc, hcL'_assoc, famc_assoc]
      apply yoneda.map_injective
      have hm : yoneda.map ((G.glue (CoGrothendieck.mk S r)).left ≫ w) =
          yoneda.map (G.glue (CoGrothendieck.mk S r)).left ≫
            ((μ.total (CoGrothendieck.mk S (dom(g, r)))).inv ≫
              (μ.familyMap (pt(c, S, r) ≫ (ap(γ.left, S)).map h)).hom ≫ v) := by
        rw [yoneda.map_comp, hw]
      rw [hm]
      exact h1''
    have keyR : ((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S (dom(y', r)))).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S (dom(y', r)))).base.hom) =
        (G.glue (CoGrothendieck.mk S r)).right ≫ w := by
      have h2' : (μ₂.total (CoGrothendieck.mk S (dom(y', r)))).hom ≫
            yoneda.map (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S (dom(y', r)))).fiber.of.obj.map ≫
              pullback.fst Y.structureMap
                (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S (dom(y', r)))).base.hom)) =
          (μ₂.familyMap (pt(e₂, S, r))).hom ≫ (μ₂.familyMap ((ap(a₂.left, S)).map h)).hom ≫
            (cutAt(S, d)).right.left.hom ≫ v := by
        calc (μ₂.total (CoGrothendieck.mk S (dom(y', r)))).hom ≫
              yoneda.map (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S (dom(y', r)))).fiber.of.obj.map ≫
                pullback.fst Y.structureMap
                  (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S (dom(y', r)))).base.hom))
            = ((μ₂.familyMap (pt(e₂, S, r) ≫ (ap(a₂.left, S)).map h)).hom ≫
                (μ₂.familyMap (inv (pt(e₂, S, r) ≫ (ap(a₂.left, S)).map h))).hom) ≫
                (μ₂.total (CoGrothendieck.mk S (dom(y', r)))).hom ≫
                yoneda.map (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S (dom(y', r)))).fiber.of.obj.map ≫
                  pullback.fst Y.structureMap
                    (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S (dom(y', r)))).base.hom)) := by
              rw [fam_hom_inv, Category.id_comp]
          _ = (μ₂.familyMap (pt(e₂, S, r) ≫ (ap(a₂.left, S)).map h)).hom ≫
                μ₂.domainValue (dom(y', r)) (pt(e₂, S, r) ≫ (ap(a₂.left, S)).map h) := by
              simp only [dv μ₂ (dom(y', r)) (pt(e₂, S, r) ≫ (ap(a₂.left, S)).map h),
                Category.assoc]
          _ = (μ₂.familyMap (pt(e₂, S, r) ≫ (ap(a₂.left, S)).map h)).hom ≫
                ((cutAt(S, d)).right.left.hom ≫ v) := by
              rw [h2]
          _ = (μ₂.familyMap (pt(e₂, S, r))).hom ≫ (μ₂.familyMap ((ap(a₂.left, S)).map h)).hom ≫
                (cutAt(S, d)).right.left.hom ≫ v := by
              rw [famc μ₂ (pt(e₂, S, r)) ((ap(a₂.left, S)).map h)]
              simp only [Category.assoc]
      have h2'' : yoneda.map (((stableMapFamily Y n₂ β₂).obj
            (CoGrothendieck.mk S (dom(y', r)))).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S (dom(y', r)))).base.hom)) =
          yoneda.map (G.glue (CoGrothendieck.mk S r)).right ≫
            ((μ.total (CoGrothendieck.mk S (dom(g, r)))).inv ≫
              (μ.familyMap (pt(c, S, r) ≫ (ap(γ.left, S)).map h)).hom ≫ v) := by
        apply (cancel_epi ((μ₂.total (CoGrothendieck.mk S (dom(y', r)))).hom)).mp
        simp only [Category.assoc, h2', hHr_assoc, hcR'_assoc, famc_assoc]
      apply yoneda.map_injective
      have hm : yoneda.map ((G.glue (CoGrothendieck.mk S r)).right ≫ w) =
          yoneda.map (G.glue (CoGrothendieck.mk S r)).right ≫
            ((μ.total (CoGrothendieck.mk S (dom(g, r)))).inv ≫
              (μ.familyMap (pt(c, S, r) ≫ (ap(γ.left, S)).map h)).hom ≫ v) := by
        rw [yoneda.map_comp, hw]
      rw [hm]
      exact h2''
    have htg : ((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            (((stableMapFamily Y k β).obj (CoGrothendieck.mk S (dom(g, r)))).base.hom) = w := by
      apply (G.glue (CoGrothendieck.mk S r)).isPushout.hom_ext
      · rw [tgtL', keyL]
      · rw [tgtR', keyR]
    rw [dv μ (dom(g, r)) (pt(c, S, r) ≫ (ap(γ.left, S)).map h), htg, hw]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, famih_assoc]

end Assembly
end HodgeAtoms.Stack
