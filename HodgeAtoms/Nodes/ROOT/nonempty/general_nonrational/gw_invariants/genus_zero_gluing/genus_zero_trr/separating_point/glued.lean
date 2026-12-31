module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.node_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.scheme_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_disjoint
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_vertical
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.evaluation_coordinate

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "Fam(" Y "," n ")" =>
  Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) n)
/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x
set_option quotPrecheck false
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
/-- The value of an arrow between maps of stacks at an object over `T`. -/
local notation "cell(" c "," T "," x ")" =>
  (Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as c) ⟨op T⟩)).app x
/-- The identity of `W`, as an object of the stack of maps to `W`. -/
local notation "idt(" W "," r ")" =>
  (⟨⟨𝟙 W⟩⟩ : (StackOver.X (schemeOverStack (Over.mk r))).toSchPseudofunctor.obj ⟨op W⟩)

variable {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k}

/-- A family of stable maps over a base isomorphic to an affine scheme `W` with one point has a class and is the family
of a map from `W` to the stack of stable maps. -/
theorem exists_map_of_stable_family {n : ℕ} {W : Scheme.{0}} [Subsingleton W] [Nonempty W] [IsAffine W] {r : W ⟶ S₀}
    (P : Fam(Y,n)) (st : (stableMapObjectProperty Y.structureMap n).prop ⟨op P.base⟩ P.fiber) (b : W ≅ P.base.left)
    (hb : b.hom ≫ P.base.hom = r) :
    ∃ (δ : H₂(Y)) (_ : (degreeStableMapProperty Y n δ).prop ⟨op P.base⟩ P.fiber)
      (x : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n,δ))
      (f : (stableMapFamily Y n δ).obj at(W,val(x.left,W,idt(W,r))) ⟶ P),
      f.base.left = eqToHom (stableMapFamily_base at(W,val(x.left,W,idt(W,r)))) ≫ b.hom := by
  have : Subsingleton P.base.left := b.symm.schemeIsoToHomeo.toEquiv.subsingleton
  have : Nonempty P.base.left := b.symm.schemeIsoToHomeo.toEquiv.nonempty
  have : IsAffine P.base.left := .of_isIso b.inv
  obtain ⟨δ, hδ⟩ := exists_degree_of_stable Y n P.base P.fiber st
  obtain ⟨m, u, hm, hu⟩ := exists_stableMap_of_family P δ hδ b.hom
  obtain ⟨x, ⟨i⟩⟩ := exists_schemeOverStack_hom_of_str m r (hm.trans hb)
  refine ⟨δ, hδ, x, (stableMapFamily Y n δ).map ((CoGrothendieck.ι _ W).map i.hom) ≫ u, ?_⟩
  obtain ⟨q, hq⟩ := stableMapFamily_iota_map_base_left_eqToHom Y n δ W i.hom
  have hq' : ((stableMapFamily Y n δ).map ((CoGrothendieck.ι _ W).map i.hom)).base.left = eqToHom q := hq
  change ((stableMapFamily Y n δ).map ((CoGrothendieck.ι _ W).map i.hom)).base.left ≫ u.base.left = _
  rw [hq', hu, ← Category.assoc, eqToHom_trans]

/-- **A gluing of the same two pieces is the same stable map.** Let `W` have a gluing of the stable maps `x` and `y`, and
let `d` be a stable map over `W` that is glued from families isomorphic to those of `x` and `y`. Then the glued stable map
is isomorphic to `d`, by an isomorphism that matches the points where the pieces are glued. -/
theorem OneNodeCutGluing.exists_iso_of_glued {δ₁ δ₂ : H₂(Y)} {W : Scheme.{0}} {r : W ⟶ S₀}
    {x : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n₁,δ₁)}
    {y : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n₂,δ₂)}
    {g : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,k,β)} (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (d : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op W⟩) {P₁ : Fam(Y,n₁)} {P₂ : Fam(Y,n₂)}
    (gl : OneNodeGlued i₁ i₂ e P₁ P₂ ((stableMapFamily Y k β).obj at(W,d)))
    (f₁ : (stableMapFamily Y n₁ δ₁).obj at(W,val(x.left,W,idt(W,r))) ⟶ P₁)
    (f₂ : (stableMapFamily Y n₂ δ₂).obj at(W,val(y.left,W,idt(W,r))) ⟶ P₂)
    (hf₁ : f₁.base.left = eqToHom (stableMapFamily_base at(W,val(x.left,W,idt(W,r)))) ≫
      eqToHom (stableMapFamily_base at(W,d)).symm ≫ gl.baseLeft.inv.left)
    (hf₂ : f₂.base.left = eqToHom (stableMapFamily_base at(W,val(y.left,W,idt(W,r)))) ≫
      eqToHom (stableMapFamily_base at(W,d)).symm ≫ gl.baseRight.inv.left) :
    ∃ θ : val(g.left,W,idt(W,r)) ≅ d,
      ((stableMapCurveMark i₁ ((CoGrothendieck.map (Over.Hom.left x)).obj at(W,idt(W,r)))).1 ≫
        (G.glue at(W,idt(W,r))).left) ≫ (stableMapCurve Y k β).map ((CoGrothendieck.ι _ W).map θ.hom) =
      (eqToHom (stableMapFamily_base at(W,d)).symm ≫ gl.baseLeft.inv.left) ≫
        P₁.fiber.of.obj.curve.marking i₁ ≫ gl.left := by
  let D := (stableMapFamily Y k β).obj at(W,d)
  have hD : D.base.left = W := stableMapFamily_base at(W,d)
  let D' := (stableMapFamily Y k β).obj at(W,val(g.left,W,idt(W,r)))
  have hD' : D'.base.left = W := stableMapFamily_base at(W,val(g.left,W,idt(W,r)))
  let gl' : OneNodeGlued i₁ i₂ e ((stableMapFamily Y n₁ δ₁).obj at(W,val(x.left,W,idt(W,r))))
      ((stableMapFamily Y n₂ δ₂).obj at(W,val(y.left,W,idt(W,r)))) D' := G.glue at(W,idt(W,r))
  let t : D'.base ⟶ D.base := gl'.baseLeft.inv ≫ f₁.base ≫ gl.baseLeft.hom
  have t₁ : gl'.baseLeft.hom ≫ t = f₁.base ≫ gl.baseLeft.hom := gl'.baseLeft.hom_inv_id_assoc _
  have base {n : ℕ} {δ : H₂(Y)} {m : M(Y,n,δ).X.toSchPseudofunctor.obj ⟨op W⟩} {P : Fam(Y,n)}
      (f : (stableMapFamily Y n δ).obj at(W,m) ⟶ P) (b : P.base ≅ D.base)
      (hf : f.base.left = eqToHom (stableMapFamily_base at(W,m)) ≫ eqToHom hD.symm ≫ b.inv.left) :
      (f.base ≫ b.hom).left = eqToHom ((stableMapFamily_base at(W,m)).trans hD.symm) := by
    have hb : b.inv.left ≫ b.hom.left = 𝟙 _ := congrArg (·.left) b.inv_hom_id
    change f.base.left ≫ b.hom.left = _
    rw [hf, Category.assoc, Category.assoc, hb, Category.comp_id, eqToHom_trans]
  have ht : t.left = eqToHom (hD'.trans hD.symm) := by
    obtain ⟨q, hq⟩ := G.baseLeft at(W,idt(W,r))
    have hq' : gl'.baseLeft.hom.left = eqToHom q := hq
    have h := congrArg (·.left) t₁
    have h' : gl'.baseLeft.hom.left ≫ t.left = (f₁.base ≫ gl.baseLeft.hom).left := h
    rw [base f₁ gl.baseLeft hf₁, hq'] at h'
    rw [← cancel_epi (eqToHom q), h', eqToHom_trans]
  have t₂ : gl'.baseRight.hom ≫ t = f₂.base ≫ gl.baseRight.hom := by
    apply Over.OverMorphism.ext
    obtain ⟨q, hq⟩ := G.baseRight at(W,idt(W,r))
    have hq' : gl'.baseRight.hom.left = eqToHom q := hq
    refine Eq.trans ?_ (base f₂ gl.baseRight hf₂).symm
    change gl'.baseRight.hom.left ≫ t.left = _
    rw [hq', ht, eqToHom_trans]
  obtain ⟨φ, ⟨hφ, hl, -⟩, -⟩ := gl'.arrow gl f₁ f₂ t t₁ t₂
  obtain ⟨θ, hθ⟩ := exists_stableMap_hom_of_family φ ⟨_, (congrArg (·.left) hφ).trans ht⟩
  refine ⟨θ, ?_⟩
  refine (congrArg (_ ≫ ·) (congrArg markedMapCurveMap hθ)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ gl.left) (stableMap_value_of_family _ f₁ _ hf₁ i₁).1).trans (Category.assoc _ _ _)

/-- **Gluings over a point.** Let `W` be an affine scheme with one point and `ν` a map from `W` to the universal curve.
If the stable map under `ν` is glued from two stable maps at the point of its curve that `ν` defines, then `ν` is the
node of a gluing over all schemes over `W`. -/
theorem exists_isNode_of_glued {W : Scheme.{0}} [Subsingleton W] [Nonempty W] [IsAffine W] {r : W ⟶ S₀}
    {hM : IsDeligneMumford M(Y,k,β).X} (V : StableMapMarkedCotangentPresentation Y k β hM)
    (A : SectionStack (stableMapCurve Y k β) stableMapCurveBase stableMapCurve_isPullback
      (U := V.U.toSchPseudofunctor) V.π)
    [(degreeStableMapProperty Y k β).IsClosedUnderMapObj]
    (hA : ∀ (T : Scheme.{0}) (g : T ⟶ S₀) (ξ : (degreeStableMapProperty Y k β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
      (s : T ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T)
      (z : V.U.toSchPseudofunctor.obj ⟨op T⟩),
      let m : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op T⟩ :=
        (inclFibre (F := (degreeStableMapProperty Y k β).fullsubcategory) T g).obj ξ
      Nonempty ((ULiftHom.objUp.{1, 1} z : (V.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) ≅
        (V.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y k β).1) T g).obj
          (tautologicalCurvePoint Y k β (Over.mk g) (ULiftHom.objUp.{1, 1} ξ) s hs))) ↔
      ∃ θ : m ≅ val(V.π,T,z), (show T ⟶ (stableMapCurve Y k β).obj at(T,m) from s) ≫
        (stableMapCurve Y k β).map ((CoGrothendieck.ι _ T).map θ.hom) = (A.point at(T,z)).1)
    (ν : StackInGroupoids.Hom (schemeOverStack (Over.mk r)).X V.U)
    (hr : M(Y,k,β).str val(V.π,W,val(ν,W,idt(W,r))) = r) (P₁ : Fam(Y,n₁)) (P₂ : Fam(Y,n₂))
    (st₁ : (stableMapObjectProperty Y.structureMap n₁).prop ⟨op P₁.base⟩ P₁.fiber)
    (st₂ : (stableMapObjectProperty Y.structureMap n₂).prop ⟨op P₂.base⟩ P₂.fiber)
    (gl : OneNodeGlued i₁ i₂ e P₁ P₂ ((stableMapFamily Y k β).obj at(W,val(V.π,W,val(ν,W,idt(W,r))))))
    (node : (A.point at(W,val(ν,W,idt(W,r)))).1 =
      (eqToHom (stableMapFamily_base at(W,val(V.π,W,val(ν,W,idt(W,r))))).symm ≫ gl.baseLeft.inv.left) ≫
        P₁.fiber.of.obj.curve.marking i₁ ≫ gl.left) :
    ∃ (δ₁ δ₂ : H₂(Y)) (x : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n₁,δ₁))
      (y : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n₂,δ₂))
      (g : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,k,β)) (G : OneNodeCutGluing Y i₁ i₂ e x y g),
      G.IsNode V ν := by
  let D := (stableMapFamily Y k β).obj at(W,val(V.π,W,val(ν,W,idt(W,r))))
  have hD : D.base.left = W := stableMapFamily_base at(W,val(V.π,W,val(ν,W,idt(W,r))))
  have hDr : eqToHom hD.symm ≫ D.base.hom = r := by
    rw [← hr, ← stableMap_str val(V.π,W,val(ν,W,idt(W,r))), ← Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp]
  let j₁ : W ≅ P₁.base.left := eqToIso hD.symm ≪≫ ((Over.forget _).mapIso gl.baseLeft).symm
  let j₂ : W ≅ P₂.base.left := eqToIso hD.symm ≪≫ ((Over.forget _).mapIso gl.baseRight).symm
  obtain ⟨δ₁, h₁, x, f₁, hf₁⟩ := exists_map_of_stable_family (r := r) P₁ st₁ j₁
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w gl.baseLeft.inv)).trans hDr))
  obtain ⟨δ₂, h₂, y, f₂, hf₂⟩ := exists_map_of_stable_family (r := r) P₂ st₂ j₂
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w gl.baseRight.inv)).trans hDr))
  have : Nonempty D.base.left := ‹Nonempty W›.map (eqToHom hD.symm)
  have hβ : δ₁ + δ₂ = β := gl.class_add h₁ h₂ val(V.π,W,val(ν,W,idt(W,r))).1.fiber.property
  have w := congrArg (· ≫ D.fiber.of.obj.map ≫ pullback.fst Y.structureMap D.base.hom) gl.isPushout.w
  simp only [Category.assoc] at w
  rw [gl.left_map, gl.right_map] at w
  -- the two pieces have the same value at the node over all schemes over `W`
  obtain ⟨g, ⟨G⟩⟩ := exists_oneNodeCutGluing Y δ₁ δ₂ β hβ i₁ i₂ e x y (fun T q => by
    obtain ⟨⟨q⟩⟩ := q
    have a₁ := pt_schemeStack_hom_eq (Z := (schemePower Y.over n₁).left)
      (x.left ≫ (evaluationProductMorphism Y n₁ δ₁).left) q
    have a₂ := pt_schemeStack_hom_eq (Z := (schemePower Y.over n₂).left)
      (y.left ≫ (evaluationProductMorphism Y n₂ δ₂).left) q
    have b₁ := stableMapEvaluation_coordinate Y n₁ δ₁ W val(x.left,W,idt(W,r)) i₁
    have b₂ := stableMapEvaluation_coordinate Y n₂ δ₂ W val(y.left,W,idt(W,r)) i₂
    have c₁ := (stableMap_value_of_family _ f₁ _ hf₁ i₁).2
    have c₂ := (stableMap_value_of_family _ f₂ _ hf₂ i₂).2
    refine (congrArg (· ≫ _) a₁).trans (Eq.trans ?_ (congrArg (· ≫ _) a₂).symm)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (q ≫ ·) (b₁.trans (Eq.trans ?_ b₂.symm))
    refine ((Category.assoc _ _ _).symm.trans c₁).trans (Eq.trans ?_ (c₂.symm.trans (Category.assoc _ _ _)))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) w).trans (Category.assoc _ _ _).symm))
  obtain ⟨θ, hθ⟩ := G.exists_iso_of_glued _ gl f₁ f₂ hf₁ hf₂
  obtain ⟨c, hc⟩ := exists_cell_of_value_id g.left (show (schemeOverStack (Over.mk r)).X.toSchPseudofunctor ⟶
    M(Y,k,β).X.toSchPseudofunctor from ν.vcomp V.π) θ
  refine ⟨δ₁, δ₂, x, y, g, G, G.isNode_of_value_id V A hA ν c ?_⟩
  exact (congrArg (fun a => _ ≫ (stableMapCurve Y k β).map ((CoGrothendieck.ι _ W).map a)) hc).trans
    (hθ.trans node.symm)

/-- Over a point, the stable map under the node of a gluing is glued from two stable maps at the point that the node
defines. -/
theorem OneNodeCutGluing.IsNode.exists_glued {δ₁ δ₂ : H₂(Y)} {W : Scheme.{0}} {r : W ⟶ S₀}
    {x : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n₁,δ₁)}
    {y : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n₂,δ₂)}
    {g : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,k,β)} {G : OneNodeCutGluing Y i₁ i₂ e x y g}
    {hM : IsDeligneMumford M(Y,k,β).X} {V : StableMapMarkedCotangentPresentation Y k β hM}
    {ν : StackInGroupoids.Hom (schemeOverStack (Over.mk r)).X V.U} (h : G.IsNode V ν)
    (A : SectionStack (stableMapCurve Y k β) stableMapCurveBase stableMapCurve_isPullback
      (U := V.U.toSchPseudofunctor) V.π)
    [(degreeStableMapProperty Y k β).IsClosedUnderMapObj]
    (hA : ∀ (T : Scheme.{0}) (g : T ⟶ S₀) (ξ : (degreeStableMapProperty Y k β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
      (s : T ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T)
      (z : V.U.toSchPseudofunctor.obj ⟨op T⟩),
      let m : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op T⟩ :=
        (inclFibre (F := (degreeStableMapProperty Y k β).fullsubcategory) T g).obj ξ
      Nonempty ((ULiftHom.objUp.{1, 1} z : (V.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) ≅
        (V.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y k β).1) T g).obj
          (tautologicalCurvePoint Y k β (Over.mk g) (ULiftHom.objUp.{1, 1} ξ) s hs))) ↔
      ∃ θ : m ≅ val(V.π,T,z), (show T ⟶ (stableMapCurve Y k β).obj at(T,m) from s) ≫
        (stableMapCurve Y k β).map ((CoGrothendieck.ι _ T).map θ.hom) = (A.point at(T,z)).1) :
    M(Y,k,β).str val(V.π,W,val(ν,W,idt(W,r))) = r ∧ ∃ (P₁ : Fam(Y,n₁)) (P₂ : Fam(Y,n₂))
      (gl : OneNodeGlued i₁ i₂ e P₁ P₂ ((stableMapFamily Y k β).obj at(W,val(V.π,W,val(ν,W,idt(W,r)))))),
      (stableMapObjectProperty Y.structureMap n₁).prop ⟨op P₁.base⟩ P₁.fiber ∧
      (stableMapObjectProperty Y.structureMap n₂).prop ⟨op P₂.base⟩ P₂.fiber ∧
      (A.point at(W,val(ν,W,idt(W,r)))).1 =
        (eqToHom (stableMapFamily_base at(W,val(V.π,W,val(ν,W,idt(W,r))))).symm ≫ gl.baseLeft.inv.left) ≫
          P₁.fiber.of.obj.curve.marking i₁ ≫ gl.left := by
  obtain ⟨θ, hθ⟩ := h.exists_value_iso A hA W idt(W,r)
  let d : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op W⟩ := val(V.π,W,val(ν,W,idt(W,r)))
  let F := (CoGrothendieck.ι _ W) ⋙ stableMapFamily Y k β
  let D := (stableMapFamily Y k β).obj at(W,d)
  let P₁ := (stableMapFamily Y n₁ δ₁).obj at(W,val(x.left,W,idt(W,r)))
  let P₂ := (stableMapFamily Y n₂ δ₂).obj at(W,val(y.left,W,idt(W,r)))
  let gl' : OneNodeGlued i₁ i₂ e P₁ P₂ ((stableMapFamily Y k β).obj at(W,val(g.left,W,idt(W,r)))) :=
    G.glue at(W,idt(W,r))
  obtain ⟨gl, ⟨hb, -⟩, hl, -⟩ := gl'.transport (Iso.refl P₁) (Iso.refl P₂) (F.mapIso θ)
  have hl' : gl.left = gl'.left ≫ markedMapCurveMap ((stableMapFamily Y k β).map ((CoGrothendieck.ι _ W).map θ.hom)) :=
    hl.trans ((congrArg (· ≫ _) (markedMapCurveMap_id _)).trans (Category.id_comp _))
  refine ⟨?_, P₁, P₂, gl, degreeStableMapProperty_stable val(x.left,W,idt(W,r)).1.fiber.property,
    degreeStableMapProperty_stable val(y.left,W,idt(W,r)).1.fiber.property, ?_⟩
  · have h₁ := StackOver.Hom.str_app g W idt(W,r)
    have h₂ : M(Y,k,β).str val(g.left,W,idt(W,r)) = M(Y,k,β).str d :=
      congrArg (pt (yoneda.obj S₀)) (eq_of_hom_schemeFibre ((M(Y,k,β).toBase.app ⟨op W⟩).toFunctor.map θ.hom))
    exact h₂.symm.trans (h₁.trans (Category.id_comp r))
  · have hP : P₁.base.left = W := stableMapFamily_base at(W,val(x.left,W,idt(W,r)))
    have hD : D.base.left = W := stableMapFamily_base at(W,d)
    obtain ⟨q, hq⟩ := G.baseLeft at(W,idt(W,r))
    obtain ⟨q', hq'⟩ := stableMapFamily_iota_map_base_left_eqToHom Y k β W θ.hom
    have hc : gl.baseLeft.hom.left = eqToHom (hP.trans hD.symm) := by
      have a := congrArg (·.left) hb
      refine a.trans ?_
      change 𝟙 _ ≫ gl'.baseLeft.hom.left ≫ ((stableMapFamily Y k β).map ((CoGrothendieck.ι _ W).map θ.hom)).base.left = _
      have hq₁ : gl'.baseLeft.hom.left = eqToHom q := hq
      have hq₂ : ((stableMapFamily Y k β).map ((CoGrothendieck.ι _ W).map θ.hom)).base.left = eqToHom q' := hq'
      rw [hq₁, hq₂, Category.id_comp, eqToHom_trans]
    have hi : gl.baseLeft.inv.left = eqToHom (hD.trans hP.symm) := by
      have a : gl.baseLeft.hom.left ≫ gl.baseLeft.inv.left = 𝟙 _ := congrArg (·.left) gl.baseLeft.hom_inv_id
      rw [hc] at a
      rw [← cancel_epi (eqToHom (hP.trans hD.symm)), a, eqToHom_trans, eqToHom_refl]
    rw [hl', hi, eqToHom_trans]
    exact hθ.symm.trans ((congrArg (· ≫ _) (Category.assoc _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

end HodgeAtoms
