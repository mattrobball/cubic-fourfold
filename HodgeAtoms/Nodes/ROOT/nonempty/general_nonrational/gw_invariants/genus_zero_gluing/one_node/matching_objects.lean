module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_descent_section
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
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

include hPcart hi hcellx hcelly hj hx'cell hy'cell hDcart in
theorem matchingPairObjects (S : Scheme.{0}) (d : ob(D.X,S))
    (v : (μ.family dom(γ,d)).space.left.obj ⟶ yoneda.obj Y.scheme)
    (l : μ₁.realizesDomainMap dom(a₁,d) ((cutAt(S,d)).left.left.hom ≫ v))
    (r : μ₂.realizesDomainMap dom(a₂,d) ((cutAt(S,d)).right.left.hom ≫ v)) :
    ∃ (z : ob(Q.X,S)) (h : dom(q,z) ⟶ d),
    μ₁.domainValue dom(x',z) (u₁(S,z,h)) = (cutAt(S,d)).left.left.hom ≫ v ∧
    μ₂.domainValue dom(y',z) (u₂(S,z,h)) = (cutAt(S,d)).right.left.hom ≫ v := by
  obtain ⟨x₁, b₁, hl⟩ := l
  obtain ⟨x₂, b₂, hr⟩ := r
  -- The two marks of a glued curve coincide after the inclusions of the pieces.
  have glue_mark : ∀ z : CoGrothendieck D.X.toSchPseudofunctor,
      ((familyOf ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b)).obj z).fiber).marking i₁).hom ≫
          (H.glue z).left.left.hom =
        ((familyOf ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)).obj z).fiber).marking i₂).hom ≫
          (H.glue z).right.left.hom := by
    intro z
    obtain ⟨𝒰, h𝒰⟩ := (H.glue z).etaleLocally
    apply yonedaEquiv.injective
    refine eq_of_forall_map_cover 𝒰.f ?_ ?_ ?_
    · have h0 : Sieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.etaleTopology z.base :=
        𝒰.mem_grothendieckTopology
      exact Scheme.etaleTopology_le_fppfTopology _ h0
    · exact (familyOf ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp γ.left μ.b)).obj z).fiber).space.left.property.isSheaf
    · intro i
      obtain ⟨P₁, P₂, P, c₁, c₂, c, a, b, ⟨hc₁, hc₂, -⟩, hpo, ha, hb, -, -⟩ := h𝒰 i
      have key : yoneda.map (𝒰.f i) ≫
            ((familyOf ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b)).obj z).fiber).marking i₁).hom ≫
            (H.glue z).left.left.hom =
          yoneda.map (𝒰.f i) ≫
            ((familyOf ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)).obj z).fiber).marking i₂).hom ≫
            (H.glue z).right.left.hom := by
        calc yoneda.map (𝒰.f i) ≫
              ((familyOf ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b)).obj z).fiber).marking i₁).hom ≫
              (H.glue z).left.left.hom
            = yoneda.map (P₁.marking i₁) ≫ c₁.inv ≫ pullback.fst _ _ ≫ (H.glue z).left.left.hom := by
              simp only [← Category.assoc, ← hc₁.marking i₁]
          _ = yoneda.map (P₁.marking i₁) ≫ yoneda.map a ≫ c.inv ≫ pullback.fst _ _ := by
              simp only [← Category.assoc, ← ha]
          _ = yoneda.map (P₂.marking i₂) ≫ yoneda.map b ≫ c.inv ≫ pullback.fst _ _ := by
              simp only [← Category.assoc, ← yoneda.map_comp, hpo.w]
          _ = yoneda.map (P₂.marking i₂) ≫ c₂.inv ≫ pullback.fst _ _ ≫ (H.glue z).right.left.hom := by
              simp only [← Category.assoc, ← hb]
          _ = yoneda.map (𝒰.f i) ≫
              ((familyOf ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)).obj z).fiber).marking i₂).hom ≫
              (H.glue z).right.left.hom := by
              simp only [← Category.assoc]
              exact congrArg (· ≫ (H.glue z).right.left.hom) (hc₂.marking i₂)
      rw [yonedaEquiv_naturality, yonedaEquiv_naturality]
      exact congrArg yonedaEquiv key
  have glue_markd : ((μ₁.family dom(a₁,d)).marking i₁).hom ≫
        (H.glue (CoGrothendieck.mk S d)).left.left.hom =
      ((μ₂.family dom(a₂,d)).marking i₂).hom ≫
        (H.glue (CoGrothendieck.mk S d)).right.left.hom :=
    glue_mark (CoGrothendieck.mk S d)
  -- The domain value at the node mark is the evaluation of the stable map there.
  have key1 : ((μ₁.family dom(a₁,d)).marking i₁).hom ≫ μ₁.domainValue x₁ b₁ =
      yoneda.map ((stableMapCurveMark i₁ (CoGrothendieck.mk S x₁)).1 ≫
        (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S x₁)).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            ((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S x₁)).base.hom)) := by
    have hmark : ((μ₁.family dom(a₁,d)).marking i₁).hom ≫ (μ₁.familyMap (inv b₁)).hom =
        ((μ₁.family ((ap(T₁.p,S)).obj x₁)).marking i₁).hom := by
      obtain ⟨φ, hφ, -, hm⟩ := exists_total_iso_of_familyHom
        ((μ₁.b.app ⟨op S⟩).toFunctor.map (inv b₁))
      show ((μ₁.family dom(a₁,d)).marking i₁).hom ≫
          (familyHom ((μ₁.b.app ⟨op S⟩).toFunctor.map (inv b₁))).left.hom = _
      rw [← hφ]
      exact hm i₁
    show ((μ₁.family dom(a₁,d)).marking i₁).hom ≫
        ((μ₁.familyMap (inv b₁)).hom ≫ (μ₁.total (CoGrothendieck.mk S x₁)).hom ≫
          yoneda.map (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S x₁)).fiber.of.obj.map ≫
            pullback.fst Y.structureMap _)) = _
    rw [← Category.assoc, hmark, Category.assoc]
    have htm : ((μ₁.family ((ap(T₁.p,S)).obj x₁)).marking i₁).hom ≫
        (μ₁.total (CoGrothendieck.mk S x₁)).hom =
        yoneda.map (stableMapCurveMark i₁ (CoGrothendieck.mk S x₁)).1 :=
      μ₁.total_mark (CoGrothendieck.mk S x₁) i₁
    exact (congrArg (· ≫ yoneda.map _) htm).trans (yoneda.map_comp _ _).symm
  have key2 : ((μ₂.family dom(a₂,d)).marking i₂).hom ≫ μ₂.domainValue x₂ b₂ =
      yoneda.map ((stableMapCurveMark i₂ (CoGrothendieck.mk S x₂)).1 ≫
        (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S x₂)).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            ((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S x₂)).base.hom)) := by
    have hmark : ((μ₂.family dom(a₂,d)).marking i₂).hom ≫ (μ₂.familyMap (inv b₂)).hom =
        ((μ₂.family ((ap(T₂.p,S)).obj x₂)).marking i₂).hom := by
      obtain ⟨φ, hφ, -, hm⟩ := exists_total_iso_of_familyHom
        ((μ₂.b.app ⟨op S⟩).toFunctor.map (inv b₂))
      show ((μ₂.family dom(a₂,d)).marking i₂).hom ≫
          (familyHom ((μ₂.b.app ⟨op S⟩).toFunctor.map (inv b₂))).left.hom = _
      rw [← hφ]
      exact hm i₂
    show ((μ₂.family dom(a₂,d)).marking i₂).hom ≫
        ((μ₂.familyMap (inv b₂)).hom ≫ (μ₂.total (CoGrothendieck.mk S x₂)).hom ≫
          yoneda.map (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S x₂)).fiber.of.obj.map ≫
            pullback.fst Y.structureMap _)) = _
    rw [← Category.assoc, hmark, Category.assoc]
    have htm : ((μ₂.family ((ap(T₂.p,S)).obj x₂)).marking i₂).hom ≫
        (μ₂.total (CoGrothendieck.mk S x₂)).hom =
        yoneda.map (stableMapCurveMark i₂ (CoGrothendieck.mk S x₂)).1 :=
      μ₂.total_mark (CoGrothendieck.mk S x₂) i₂
    exact (congrArg (· ≫ yoneda.map _) htm).trans (yoneda.map_comp _ _).symm
  -- Hence the evaluations at the two node marks agree.
  have hevMap : (stableMapCurveMark i₁ (CoGrothendieck.mk S x₁)).1 ≫
        (((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S x₁)).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            ((stableMapFamily Y n₁ β₁).obj (CoGrothendieck.mk S x₁)).base.hom) =
      (stableMapCurveMark i₂ (CoGrothendieck.mk S x₂)).1 ≫
        (((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S x₂)).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            ((stableMapFamily Y n₂ β₂).obj (CoGrothendieck.mk S x₂)).base.hom) := by
    apply yoneda.map_injective
    rw [← key1, hl, ← Category.assoc, glue_markd, Category.assoc, ← hr, key2]
  have hev : (value(Y,n₁,β₁,i₁).app ⟨op S⟩).toFunctor.obj x₁ =
      (value(Y,n₂,β₂,i₂).app ⟨op S⟩).toFunctor.obj x₂ := by
    apply ULift.ext
    have eval_down : ∀ {n : ℕ} {β : H₂(Y)} (i : Fin n) (x : ob(M(Y,n,β).X,S)),
        ((value(Y,n,β,i).app ⟨op S⟩).toFunctor.obj x).down.as =
          (stableMapCurveMark i (CoGrothendieck.mk S x)).1 ≫
            ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom := by
      intro n β i x
      letI := degreeStableMapProperty_isClosed Y n β
      obtain ⟨⟨B, η⟩, hB⟩ := x
      change B.left = S at hB
      subst hB
      let η' : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk B.hom)⟩ :=
        η
      let ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})).obj
          ⟨op (Over.mk B.hom)⟩ := η
      have heval : (ULift.down (((evaluationMorphisms Y n β i).app
            ⟨op (Over.mk B.hom)⟩).toFunctor.obj ξ)).as =
          η'.obj.of.obj.curve.marking i ≫
            η'.obj.of.obj.map ≫
            pullback.fst Y.structureMap (Over.mk B.hom).hom := by
        let t := ((universalSections Y n β i).app ⟨op (Over.mk B.hom)⟩).toFunctor.obj
          ξ
        change yoneda.preimage (t.snd.val.section_.hom ≫
            t.iso.inv.hom.iso.hom.1.left.hom) ≫
            t.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap (Over.mk B.hom).hom = _
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ pullback.fst Y.structureMap (Over.mk B.hom).hom)
            (universalSections_eval_section Y n β i (Over.mk B.hom) ξ)).trans
            (Category.assoc _ _ _))
      have hon : (((evaluationProductMorphism Y n β).left.app ⟨op B.left⟩).toFunctor.obj
            (⟨⟨B, η⟩, rfl⟩ : ob(M(Y,n,β).X, B.left))).down.as =
          (schemePowerLift Y.over n
            (fun j => degreeEvaluationOver Y n β (Over.mk B.hom) j η')).left :=
        by exact evaluationProductMorphism_onFamily Y n β B.left B.hom η'
      have hproj : (schemePowerLift Y.over n
            (fun j => degreeEvaluationOver Y n β (Over.mk B.hom) j η')).left ≫
            WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i =
          η'.obj.of.obj.curve.marking i ≫
            η'.obj.of.obj.map ≫
            pullback.fst Y.structureMap (Over.mk B.hom).hom := by
        calc (schemePowerLift Y.over n
              (fun j => degreeEvaluationOver Y n β (Over.mk B.hom) j η')).left ≫
              WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i
            = (degreeEvaluationOver Y n β (Over.mk B.hom) i η').left :=
              congrArg Over.Hom.left (schemePowerLift_proj Y.over n _ i)
          _ = (ULift.down (((evaluationMorphisms Y n β i).app
                ⟨op (Over.mk B.hom)⟩).toFunctor.obj ξ)).as :=
              degreeEvaluationOver_left_eq_eval Y n β (Over.mk B.hom) i _
          _ = η'.obj.of.obj.curve.marking i ≫
                η'.obj.of.obj.map ≫
                pullback.fst Y.structureMap (Over.mk B.hom).hom := heval
      show ((value(Y,n,β,i).app ⟨op B.left⟩).toFunctor.obj
          (⟨⟨B, η⟩, rfl⟩ : ob(M(Y,n,β).X, B.left))).down.as = _
      have h1 : ((value(Y,n,β,i).app ⟨op B.left⟩).toFunctor.obj
            (⟨⟨B, η⟩, rfl⟩ : ob(M(Y,n,β).X, B.left))).down.as =
          (((evaluationProductMorphism Y n β).left.app ⟨op B.left⟩).toFunctor.obj
            (⟨⟨B, η⟩, rfl⟩ : ob(M(Y,n,β).X, B.left))).down.as ≫
            WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i := rfl
      rw [h1, hon, hproj]
      simp only [stableMapCurveMark, stableMapFamily_base, eqToHom_refl, Category.id_comp,
        Category.assoc]
      rfl
    have key : ((value(Y,n₁,β₁,i₁).app ⟨op S⟩).toFunctor.obj x₁).down.as =
        ((value(Y,n₂,β₂,i₂).app ⟨op S⟩).toFunctor.obj x₂).down.as :=
      (eval_down i₁ x₁).trans (hevMap.trans (eval_down i₂ x₂).symm)
    exact congrArg Discrete.mk key
  -- Lift the pair to `P`, then through the diagonal and `j` to a point of `Q`.
  have hisoBase : (M(Y,n₁,β₁).toBase.app ⟨op S⟩).toFunctor.obj x₁ ≅
      (M(Y,n₂,β₂).toBase.app ⟨op S⟩).toFunctor.obj x₂ := by
    refine eqToIso ?_
    apply ULift.ext
    have hw1 : Pseudofunctor.StrongTrans.vcomp T₁.p T₁.theory.b = M(Y,n₁,β₁).toBase :=
      (congrArg (fun f => Pseudofunctor.StrongTrans.vcomp f T₁.theory.b)
        T₁.theory.hpOver).symm.trans (Over.w T₁.theory.pOver)
    have hw2 : Pseudofunctor.StrongTrans.vcomp T₂.p T₂.theory.b = M(Y,n₂,β₂).toBase :=
      (congrArg (fun f => Pseudofunctor.StrongTrans.vcomp f T₂.theory.b)
        T₂.theory.hpOver).symm.trans (Over.w T₂.theory.pOver)
    have e1 : ((M(Y,n₁,β₁).toBase.app ⟨op S⟩).toFunctor.obj x₁).down.as =
        ((T₁.theory.b.app ⟨op S⟩).toFunctor.obj ((T₁.p.app ⟨op S⟩).toFunctor.obj x₁)).down.as :=
      congrArg (fun f => ((f.app ⟨op S⟩).toFunctor.obj x₁).down.as) hw1.symm
    have e2 : ((T₂.theory.b.app ⟨op S⟩).toFunctor.obj ((T₂.p.app ⟨op S⟩).toFunctor.obj x₂)).down.as =
        ((M(Y,n₂,β₂).toBase.app ⟨op S⟩).toFunctor.obj x₂).down.as :=
      congrArg (fun f => ((f.app ⟨op S⟩).toFunctor.obj x₂).down.as) hw2
    have e3 : ((T₁.theory.b.app ⟨op S⟩).toFunctor.obj ((T₁.p.app ⟨op S⟩).toFunctor.obj x₁)).down.as =
        ((T₁.theory.b.app ⟨op S⟩).toFunctor.obj (dom(a₁,d))).down.as :=
      Discrete.Hom.eq ((T₁.theory.b.app ⟨op S⟩).toFunctor.map b₁)
    have e4 : ((T₂.theory.b.app ⟨op S⟩).toFunctor.obj ((T₂.p.app ⟨op S⟩).toFunctor.obj x₂)).down.as =
        ((T₂.theory.b.app ⟨op S⟩).toFunctor.obj (dom(a₂,d))).down.as :=
      Discrete.Hom.eq ((T₂.theory.b.app ⟨op S⟩).toFunctor.map b₂)
    have e5 : ((T₁.theory.b.app ⟨op S⟩).toFunctor.obj (dom(a₁,d))).down.as =
        ((D.toBase.app ⟨op S⟩).toFunctor.obj d).down.as :=
      congrArg (fun f => ((f.app ⟨op S⟩).toFunctor.obj d).down.as) (Over.w a₁)
    have e6 : ((T₂.theory.b.app ⟨op S⟩).toFunctor.obj (dom(a₂,d))).down.as =
        ((D.toBase.app ⟨op S⟩).toFunctor.obj d).down.as :=
      congrArg (fun f => ((f.app ⟨op S⟩).toFunctor.obj d).down.as) (Over.w a₂)
    have key : ((M(Y,n₁,β₁).toBase.app ⟨op S⟩).toFunctor.obj x₁).down.as =
        ((M(Y,n₂,β₂).toBase.app ⟨op S⟩).toFunctor.obj x₂).down.as :=
      e1.trans (e3.trans (e5.trans (e6.symm.trans (e4.symm.trans e2))))
    exact congrArg Discrete.mk key
  obtain ⟨pObj, ⟨hp1⟩, ⟨hp2⟩⟩ := hPcart.exists_obj_of_iso x₁ x₂ hisoBase
  obtain ⟨c1⟩ := hcellx
  obtain ⟨c2⟩ := hcelly
  have c1comp := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c1 ⟨op S⟩)).app pObj
  have c2comp := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c2 ⟨op S⟩)).app pObj
  let yObj := (value(Y,n₁,β₁,i₁).app ⟨op S⟩).toFunctor.obj x₁
  have hiso : (test.left.app ⟨op S⟩).toFunctor.obj pObj ≅ (i.left.app ⟨op S⟩).toFunctor.obj yObj :=
    eqToIso (by
      apply ULift.ext
      refine congrArg Discrete.mk (pullback.hom_ext ?_ ?_)
      · have step1 : ((test.left.app ⟨op S⟩).toFunctor.obj pObj).1.as ≫
              pullback.fst Y.over.hom Y.over.hom =
            ((value(Y,n₁,β₁,i₁).app ⟨op S⟩).toFunctor.obj
              ((x.left.app ⟨op S⟩).toFunctor.obj pObj)).1.as := by
          have e1 : ((test.left.app ⟨op S⟩).toFunctor.obj pObj).1.as ≫
                pullback.fst Y.over.hom Y.over.hom =
              (((test.left.vcomp (schemeStackMap (pullback.fst Y.over.hom Y.over.hom))).app
                ⟨op S⟩).toFunctor.obj pObj).1.as := rfl
          have e2 : ((value(Y,n₁,β₁,i₁).app ⟨op S⟩).toFunctor.obj
                ((x.left.app ⟨op S⟩).toFunctor.obj pObj)).1.as =
              (((x.left.vcomp value(Y,n₁,β₁,i₁)).app ⟨op S⟩).toFunctor.obj pObj).1.as := rfl
          exact e1.trans ((Discrete.Hom.eq c1comp.hom).trans e2.symm)
        have step2 : ((i.left.app ⟨op S⟩).toFunctor.obj yObj).1.as ≫
              pullback.fst Y.over.hom Y.over.hom = yObj.1.as := by
          have e3 : ((i.left.app ⟨op S⟩).toFunctor.obj yObj).1.as =
              yObj.1.as ≫ pullback.lift (𝟙 Y.over.left) (𝟙 Y.over.left) (by rfl) :=
            congrArg (fun f => ((f.app ⟨op S⟩).toFunctor.obj yObj).1.as) hi
          rw [e3, Category.assoc, pullback.lift_fst, Category.comp_id]
        have step3 : ((value(Y,n₁,β₁,i₁).app ⟨op S⟩).toFunctor.obj
              ((x.left.app ⟨op S⟩).toFunctor.obj pObj)).1.as = yObj.1.as :=
          Discrete.Hom.eq ((value(Y,n₁,β₁,i₁).app ⟨op S⟩).toFunctor.map hp1.hom)
        exact step1.trans (step3.trans step2.symm)
      · have step1 : ((test.left.app ⟨op S⟩).toFunctor.obj pObj).1.as ≫
              pullback.snd Y.over.hom Y.over.hom =
            ((value(Y,n₂,β₂,i₂).app ⟨op S⟩).toFunctor.obj
              ((y.left.app ⟨op S⟩).toFunctor.obj pObj)).1.as := by
          have e1 : ((test.left.app ⟨op S⟩).toFunctor.obj pObj).1.as ≫
                pullback.snd Y.over.hom Y.over.hom =
              (((test.left.vcomp (schemeStackMap (pullback.snd Y.over.hom Y.over.hom))).app
                ⟨op S⟩).toFunctor.obj pObj).1.as := rfl
          have e2 : ((value(Y,n₂,β₂,i₂).app ⟨op S⟩).toFunctor.obj
                ((y.left.app ⟨op S⟩).toFunctor.obj pObj)).1.as =
              (((y.left.vcomp value(Y,n₂,β₂,i₂)).app ⟨op S⟩).toFunctor.obj pObj).1.as := rfl
          exact e1.trans ((Discrete.Hom.eq c2comp.hom).trans e2.symm)
        have step2 : ((i.left.app ⟨op S⟩).toFunctor.obj yObj).1.as ≫
              pullback.snd Y.over.hom Y.over.hom = yObj.1.as := by
          have e3 : ((i.left.app ⟨op S⟩).toFunctor.obj yObj).1.as =
              yObj.1.as ≫ pullback.lift (𝟙 Y.over.left) (𝟙 Y.over.left) (by rfl) :=
            congrArg (fun f => ((f.app ⟨op S⟩).toFunctor.obj yObj).1.as) hi
          rw [e3, Category.assoc, pullback.lift_snd, Category.comp_id]
        have step3 : ((value(Y,n₂,β₂,i₂).app ⟨op S⟩).toFunctor.obj
              ((y.left.app ⟨op S⟩).toFunctor.obj pObj)).1.as = yObj.1.as :=
          (Discrete.Hom.eq ((value(Y,n₂,β₂,i₂).app ⟨op S⟩).toFunctor.map hp2.hom)).trans
            (congrArg (fun t => t.1.as) hev).symm
        exact step1.trans (step3.trans step2.symm))
  let tObj : (StackOver.twoFibreProduct test i).X.toSchPseudofunctor.obj ⟨op S⟩ :=
    CategoricalPullback.mk pObj yObj hiso
  haveI : ((j.left.app ⟨op S⟩).toFunctor).IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hj S
  let z := ((j.left.app ⟨op S⟩).toFunctor).objPreimage tObj
  have jz : (j.left.app ⟨op S⟩).toFunctor.obj z ≅ tObj :=
    ((j.left.app ⟨op S⟩).toFunctor).objObjPreimageIso tObj
  obtain ⟨cmx⟩ := hx'cell
  obtain ⟨cmy⟩ := hy'cell
  have compx := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cmx ⟨op S⟩)).app z
  have compy := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cmy ⟨op S⟩)).app z
  have fstjz : ((TauCeti.Stack.twoFiberProduct.fst test.left i.left).app ⟨op S⟩).toFunctor.obj
        ((j.left.app ⟨op S⟩).toFunctor.obj z) ≅ pObj :=
    ((TauCeti.Stack.twoFiberProduct.fst test.left i.left).app ⟨op S⟩).toFunctor.mapIso jz
  have u1z : (x'.left.app ⟨op S⟩).toFunctor.obj z ≅ x₁ :=
    compx.symm.trans (((x.left.app ⟨op S⟩).toFunctor.mapIso fstjz).trans hp1)
  have u2z : (y'.left.app ⟨op S⟩).toFunctor.obj z ≅ x₂ :=
    compy.symm.trans (((y.left.app ⟨op S⟩).toFunctor.mapIso fstjz).trans hp2)
  -- Vertical arrows transport domain values, by `total_map`.
  have dv_transport : ∀ {n : ℕ} {β : H₂(Y)} {T : PrestableTheory Y n β} (m : T.CurveModel)
      {x x' : ob(M(Y,n,β).X,S)} {d : ob(T.B,S)} (b : ap(T.p,S).obj x ⟶ d)
      (b' : ap(T.p,S).obj x' ⟶ d) (f : x ⟶ x'),
      ap(T.p,S).map f ≫ b' = b → m.domainValue x b = m.domainValue x' b' := by
    intro n β T m x x' d b b' f hf
    have fam_comp : ∀ {T' : Scheme.{0}} {u v w : ob(T.B,T')} (g : u ⟶ v) (h : v ⟶ w),
        (m.familyMap (g ≫ h)).hom = (m.familyMap g).hom ≫ (m.familyMap h).hom := by
      intro T' u v w g h
      show (familyHom ((m.b.app ⟨op T'⟩).toFunctor.map (g ≫ h))).left.hom = _
      rw [Functor.map_comp, familyHom_comp, Over.comp_left]
      rfl
    have htotal : markedCurveTotalMap ((CoGrothendieck.map
        (Pseudofunctor.StrongTrans.vcomp T.p m.b)).map
        ((CoGrothendieck.ι (M(Y,n,β).X.toSchPseudofunctor) S).map f)) ≫
        (m.total (CoGrothendieck.mk S x')).hom =
        (m.total (CoGrothendieck.mk S x)).hom ≫
          yoneda.map ((stableMapCurve Y n β).map
            ((CoGrothendieck.ι (M(Y,n,β).X.toSchPseudofunctor) S).map f)) :=
      m.total_map _
    have hι : markedCurveTotalMap ((CoGrothendieck.map
        (Pseudofunctor.StrongTrans.vcomp T.p m.b)).map
        ((CoGrothendieck.ι (M(Y,n,β).X.toSchPseudofunctor) S).map f)) =
        (m.familyMap (ap(T.p,S).map f)).hom := by
      rw [coGrothendieck_map_ι_map, HodgeAtoms.markedCurveTotalMap_ι]
      rfl
    have htarg : yoneda.map ((stableMapCurve Y n β).map
        ((CoGrothendieck.ι (M(Y,n,β).X.toSchPseudofunctor) S).map f)) ≫
        yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).base.hom) =
        yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom) := by
      rw [← yoneda.map_comp]
      congr 1
      exact (Category.assoc _ _ _).symm.trans
        (markedMapCurveMap_cartesian ((stableMapFamily Y n β).map
          ((CoGrothendieck.ι (M(Y,n,β).X.toSchPseudofunctor) S).map f))).2.2
    have hinv : inv b = inv b' ≫ inv (ap(T.p,S).map f) := by
      rw [← hf, IsIso.inv_comp]
    have fam_id : ∀ {T' : Scheme.{0}} {u : ob(T.B,T')}, (m.familyMap (𝟙 u)).hom = 𝟙 _ := by
      intro T' u
      show (familyHom ((m.b.app ⟨op T'⟩).toFunctor.map (𝟙 u))).left.hom = _
      rw [CategoryTheory.Functor.map_id, familyHom_id]
      rfl
    have hcancel : (m.familyMap (inv (ap(T.p,S).map f))).hom ≫
        (m.familyMap (ap(T.p,S).map f)).hom = 𝟙 _ := by
      rw [← fam_comp, IsIso.inv_hom_id, fam_id]
    show (m.familyMap (inv b)).hom ≫ (m.total (CoGrothendieck.mk S x)).hom ≫
        yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
          pullback.fst Y.structureMap _) =
      (m.familyMap (inv b')).hom ≫ (m.total (CoGrothendieck.mk S x')).hom ≫
        yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.map ≫
          pullback.fst Y.structureMap _)
    calc (m.familyMap (inv b)).hom ≫ (m.total (CoGrothendieck.mk S x)).hom ≫
          yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
            pullback.fst Y.structureMap _)
        = ((m.familyMap (inv b')).hom ≫ (m.familyMap (inv (ap(T.p,S).map f))).hom) ≫
            (m.total (CoGrothendieck.mk S x)).hom ≫
            yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
              pullback.fst Y.structureMap _) := by
          rw [hinv, fam_comp]
      _ = (((m.familyMap (inv b')).hom ≫ (m.familyMap (inv (ap(T.p,S).map f))).hom) ≫
            (m.total (CoGrothendieck.mk S x)).hom) ≫
            (yoneda.map ((stableMapCurve Y n β).map
              ((CoGrothendieck.ι (M(Y,n,β).X.toSchPseudofunctor) S).map f)) ≫
            yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.map ≫
              pullback.fst Y.structureMap _)) :=
          congrArg (fun t => (((m.familyMap (inv b')).hom ≫
            (m.familyMap (inv (ap(T.p,S).map f))).hom) ≫
            (m.total (CoGrothendieck.mk S x)).hom) ≫ t) htarg.symm
      _ = ((m.familyMap (inv b')).hom ≫ (m.familyMap (inv (ap(T.p,S).map f))).hom) ≫
            ((m.total (CoGrothendieck.mk S x)).hom ≫
              yoneda.map ((stableMapCurve Y n β).map
                ((CoGrothendieck.ι (M(Y,n,β).X.toSchPseudofunctor) S).map f))) ≫
            yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.map ≫
              pullback.fst Y.structureMap _) := by
          exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _))
      _ = ((m.familyMap (inv b')).hom ≫ (m.familyMap (inv (ap(T.p,S).map f))).hom) ≫
            ((m.familyMap (ap(T.p,S).map f)).hom ≫ (m.total (CoGrothendieck.mk S x')).hom) ≫
            yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.map ≫
              pullback.fst Y.structureMap _) := by
          rw [htotal.symm, hι]
      _ = (m.familyMap (inv b')).hom ≫ (m.total (CoGrothendieck.mk S x')).hom ≫
            yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.map ≫
              pullback.fst Y.structureMap _) := by
          simp only [← Category.assoc]
          rw [Category.assoc (m.familyMap (inv b')).hom
            (m.familyMap (inv (ap(T.p,S).map f))).hom (m.familyMap (ap(T.p,S).map f)).hom,
            hcancel, Category.comp_id]
  -- The arrow to `d`, from the two piece domain arrows adjusted by `e₁, e₂`.
  have ptinv1 : pt(e₁,S,z) ≫ ((e₁.inv.as.app ⟨op S⟩).toNatTrans.app z) = 𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, ← Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    exact congrArg (fun β => (β.as.app ⟨op S⟩).toNatTrans.app z) e₁.hom_inv_id
  have ptinv2 : pt(e₂,S,z) ≫ ((e₂.inv.as.app ⟨op S⟩).toNatTrans.app z) = 𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, ← Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    exact congrArg (fun β => (β.as.app ⟨op S⟩).toNatTrans.app z) e₂.hom_inv_id
  obtain ⟨h, ⟨hh1, hh2⟩, -⟩ := qrrMatchingLift hDcart S dom(q,z) d
    (((e₁.inv.as.app ⟨op S⟩).toNatTrans.app z) ≫ (ap(T₁.p,S)).map u1z.hom ≫ b₁)
    (((e₂.inv.as.app ⟨op S⟩).toNatTrans.app z) ≫ (ap(T₂.p,S)).map u2z.hom ≫ b₂)
  have hu1 : pt(e₁,S,z) ≫ (ap(a₁.left,S)).map h = (ap(T₁.p,S)).map u1z.hom ≫ b₁ := by
    rw [hh1]
    simp only [← Category.assoc, ptinv1, Category.id_comp]
  have hu2 : pt(e₂,S,z) ≫ (ap(a₂.left,S)).map h = (ap(T₂.p,S)).map u2z.hom ≫ b₂ := by
    rw [hh2]
    simp only [← Category.assoc, ptinv2, Category.id_comp]
  refine ⟨z, h, ?_, ?_⟩
  · exact (dv_transport μ₁ _ b₁ u1z.hom hu1.symm).trans hl
  · exact (dv_transport μ₂ _ b₂ u2z.hom hu2.symm).trans hr
end Assembly
end HodgeAtoms.Stack
