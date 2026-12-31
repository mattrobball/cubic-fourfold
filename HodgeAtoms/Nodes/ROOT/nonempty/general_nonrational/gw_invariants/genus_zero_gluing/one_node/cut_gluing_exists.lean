module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.family_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.evaluation_coordinate
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
/-- The value at the mark `i` of the stable map that `f` attaches to the object `q`. -/
local notation "val(" f "," Y "," n "," β "," i "," T "," q ")" =>
  pt (yoneda.obj (schemePower (SmoothProjectiveComplexVariety.over Y) n).left)
    (((evaluationProductMorphism Y n β).left.app ⟨op T⟩).toFunctor.obj
      (((Over.Hom.left f).app ⟨op T⟩).toFunctor.obj q)) ≫
    WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i
/-- The families of marked maps pulled back along a map to a stable-map stack. -/
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β

/-- **Gluings at one node exist.** Let a stack `Q` carry two stable maps to `Y`, of classes `β₁` and `β₂`, with the
same value at one mark of each. Then there is a map from `Q` to the stable maps of class `β₁ + β₂` whose families are
glued from the two given ones, compatibly with all arrows of `Q`. -/
theorem exists_oneNodeCutGluing (Y : SmoothProjectiveComplexVariety) (β₁ β₂ β : H₂(Y)) (hβ : β₁ + β₂ = β)
    {n₁ n₂ k : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k)
    {Q : StackOver (Spec (.of ℂ))} (x : StackOver.Hom Q M(Y,n₁,β₁)) (y : StackOver.Hom Q M(Y,n₂,β₂))
    (h : ∀ (T : Scheme.{0}) (q : Q.X.toSchPseudofunctor.obj ⟨op T⟩),
      val(x,Y,n₁,β₁,i₁,T,q) = val(y,Y,n₂,β₂,i₂,T,q)) :
    ∃ g : StackOver.Hom Q M(Y,k,β), Nonempty (OneNodeCutGluing Y i₁ i₂ e x y g) := by
  subst hβ
  let S (z : Q.X.toSchPseudofunctor.CoGrothendieck) : Over (Spec (.of ℂ)) := Over.mk (Q.str z.fiber)
  have hS {z w : Q.X.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ w) :
      f.base ≫ Q.str w.fiber = Q.str z.fiber :=
    (congrArg (fun t => (ULift.down t).as) (eq_of_hom_schemeFibre
      ((Pseudofunctor.CoGrothendieck.map Q.toBase).map f).fiber)).symm
  let s {z w : Q.X.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ w) : S z ⟶ S w :=
    Over.homMk f.base (hS f)
  have base {n : ℕ} {β : H₂(Y)} (p : StackOver.Hom Q M(Y,n,β)) :
      ∃ b : ∀ z, (fam(p,Y,n,β).obj z).base ≅ S z,
        (∀ z, ∃ hb, (b z).hom.left = eqToHom hb) ∧
        (∀ z w (f : z ⟶ w), (b z).hom ≫ s f = (fam(p,Y,n,β).map f).base ≫ (b w).hom) ∧
        (∀ z, (degreeStableMapProperty Y n β).prop ⟨op (fam(p,Y,n,β).obj z).base⟩
          (fam(p,Y,n,β).obj z).fiber) ∧
        ∀ z i, val(p,Y,n,β,i,z.base,z.fiber) =
          (b z).inv.left ≫ (fam(p,Y,n,β).obj z).fiber.of.obj.curve.marking i ≫
            (fam(p,Y,n,β).obj z).fiber.of.obj.map ≫
              pullback.fst Y.structureMap (fam(p,Y,n,β).obj z).base.hom := by
    have := degreeStableMapProperty_isClosed Y n β
    let u (z : Q.X.toSchPseudofunctor.CoGrothendieck) :=
      (p.left.app ⟨op z.base⟩).toFunctor.obj z.fiber
    have hu (z) : (fam(p,Y,n,β).obj z).base.left = z.base := (u z).2
    have hb (z) : eqToHom (hu z) ≫ Q.str z.fiber = (fam(p,Y,n,β).obj z).base.hom := by
      rw [← StackOver.Hom.str_app p z.base z.fiber]
      have key (T : Scheme.{0}) (v : (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj
          (degreeStableMapProperty Y n β).fullsubcategory).Fiber T) :
          eqToHom v.2 ≫ M(Y,n,β).str v = v.1.base.hom := by
        obtain ⟨v, hv⟩ := v
        subst hv
        exact Category.id_comp _
      exact key z.base (u z)
    refine ⟨fun z => Over.isoMk (eqToIso (hu z)) (hb z), fun z => ⟨hu z, rfl⟩,
      fun z w f => ?_, fun z => (u z).1.fiber.property, fun z i => ?_⟩
    · apply Over.OverMorphism.ext
      have k := sliceExtensionTotalComparison_map_base_left
        (degreeStableMapProperty Y n β).fullsubcategory
        ((Pseudofunctor.CoGrothendieck.map p.left).map f)
      have k' : f.base = eqToHom (hu z).symm ≫ (fam(p,Y,n,β).map f).base.left ≫ eqToHom (hu w) :=
        k.symm
      change eqToHom (hu z) ≫ f.base = (fam(p,Y,n,β).map f).base.left ≫ eqToHom (hu w)
      rw [k', ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    · exact stableMapEvaluation_coordinate Y n β z.base (u z) i
  obtain ⟨b₁, hb₁, nat₁, prop₁, val₁⟩ := base x
  obtain ⟨b₂, hb₂, nat₂, prop₂, val₂⟩ := base y
  have obj (z) := oneNodeGlued_exists Y β₁ β₂ i₁ i₂ e (fam(x,Y,n₁,β₁).obj z)
    (fam(y,Y,n₂,β₂).obj z) (S z) (b₁ z) (b₂ z) (prop₁ z) (prop₂ z)
    ((val₁ z i₁).symm.trans ((h z.base z.fiber).trans (val₂ z i₂)))
  choose ξ g hg gl gr using obj
  let A (z : Q.X.toSchPseudofunctor.CoGrothendieck) :
    Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.structureMap k) := ⟨S z, ξ z⟩
  let Good {z w : Q.X.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ w) (φ : A z ⟶ A w) : Prop :=
    φ.base = s f ∧
      (g z).left ≫ markedMapCurveMap φ = markedMapCurveMap (fam(x,Y,n₁,β₁).map f) ≫ (g w).left ∧
      (g z).right ≫ markedMapCurveMap φ = markedMapCurveMap (fam(y,Y,n₂,β₂).map f) ≫ (g w).right
  have arr {z w : Q.X.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ w) : ∃! φ, Good f φ :=
    (g z).arrow (g w) (fam(x,Y,n₁,β₁).map f) (fam(y,Y,n₂,β₂).map f) (s f)
      (by rw [gl, gl]; exact nat₁ z w f) (by rw [gr, gr]; exact nat₂ z w f)
  let φ {z w : Q.X.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ w) : A z ⟶ A w :=
    (arr f).exists.choose
  have hφ {z w : Q.X.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ w) : Good f (φ f) :=
    (arr f).exists.choose_spec
  let H : Q.X.toSchPseudofunctor.CoGrothendieck ⥤
      Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.structureMap k) :=
    { obj := A
      map := φ
      map_id := fun z => (arr (𝟙 z)).unique (hφ _) ⟨by apply Over.OverMorphism.ext; rfl, by
          rw [CategoryTheory.Functor.map_id, markedMapCurveMap_id, markedMapCurveMap_id, Category.comp_id,
            Category.id_comp], by
          rw [CategoryTheory.Functor.map_id, markedMapCurveMap_id, markedMapCurveMap_id, Category.comp_id,
            Category.id_comp]⟩
      map_comp := fun {z w t} f f' => (arr (f ≫ f')).unique (hφ _) ⟨by
          refine (congrArg₂ (· ≫ ·) (hφ f).1 (hφ f').1).trans ?_
          apply Over.OverMorphism.ext
          rfl, by
          rw [CategoryTheory.Functor.map_comp, markedMapCurveMap_comp, markedMapCurveMap_comp, ← Category.assoc,
            (hφ f).2.1, Category.assoc, (hφ f').2.1, Category.assoc], by
          rw [CategoryTheory.Functor.map_comp, markedMapCurveMap_comp, markedMapCurveMap_comp, ← Category.assoc,
            (hφ f).2.2, Category.assoc, (hφ f').2.2, Category.assoc]⟩ }
  have hH : H ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙ Over.forget _ =
      Pseudofunctor.CoGrothendieck.forget _ :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun z w f => by
      have k : (φ f).base.left = f.base := congrArg (fun t => t.left) (hφ f).1
      exact k.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
  obtain ⟨G, ε, hε⟩ := stableMapHom_of_family Y k (β₁ + β₂) H hH
    (fun z => (Category.id_comp _).symm) hg
  have tr (z) := (g z).transport (Iso.refl _) (Iso.refl _) (ε.app z).symm
  choose r hr rl rr using tr
  have inv (z) : ∃ h, (ε.inv.app z).base.left = eqToHom h := by
    obtain ⟨q, hq⟩ := hε z
    refine ⟨q.symm, ?_⟩
    have k : (ε.inv.app z).base.left ≫ (ε.hom.app z).base.left = 𝟙 _ :=
      congrArg (fun t => t.base.left) (ε.inv_hom_id_app z)
    rw [hq] at k
    rw [← cancel_mono (eqToHom q), k, eqToHom_trans, eqToHom_refl]
  have comb {W X Y Z : Scheme.{0}} (hW : W = X) (hX : X = Y) (hY : Y = Z) {a : W ⟶ X} {b : X ⟶ Y}
      {c : Y ⟶ Z} (ha : a = eqToHom hW) (hb : b = eqToHom hX) (hc : c = eqToHom hY) :
      a ≫ b ≫ c = eqToHom (hW.trans (hX.trans hY)) := by
    subst hW hX hY ha hb hc
    simp
  refine ⟨G,
    ⟨⟨r, fun z => ?_, fun z => ?_, fun {z w} f => ?_, fun {z w} f => ?_⟩⟩⟩
  · obtain ⟨q, hq⟩ := hb₁ z
    obtain ⟨q', hq'⟩ := inv z
    refine ⟨_, (congrArg (·.left) (hr z).1).trans (comb rfl q q' rfl ?_ hq')⟩
    exact (congrArg (·.left) (gl z)).trans hq
  · obtain ⟨q, hq⟩ := hb₂ z
    obtain ⟨q', hq'⟩ := inv z
    refine ⟨_, (congrArg (·.left) (hr z).2).trans (comb rfl q q' rfl ?_ hq')⟩
    exact (congrArg (·.left) (gr z)).trans hq
  · have n : markedMapCurveMap (ε.inv.app z) ≫ markedMapCurveMap (fam(G,Y,k,β₁+β₂).map f) =
        markedMapCurveMap (φ f) ≫ markedMapCurveMap (ε.inv.app w) := by
      rw [← markedMapCurveMap_comp, ← markedMapCurveMap_comp]
      exact congrArg markedMapCurveMap (ε.inv.naturality f).symm
    have a1 (z) : (r z).left = (g z).left ≫ markedMapCurveMap (ε.inv.app z) :=
      (rl z).trans ((congrArg (· ≫ _) (markedMapCurveMap_id _)).trans (Category.id_comp _))
    rw [a1, a1, Category.assoc, n, ← Category.assoc, (hφ f).2.1, Category.assoc]
  · have n : markedMapCurveMap (ε.inv.app z) ≫ markedMapCurveMap (fam(G,Y,k,β₁+β₂).map f) =
        markedMapCurveMap (φ f) ≫ markedMapCurveMap (ε.inv.app w) := by
      rw [← markedMapCurveMap_comp, ← markedMapCurveMap_comp]
      exact congrArg markedMapCurveMap (ε.inv.naturality f).symm
    have a1 (z) : (r z).right = (g z).right ≫ markedMapCurveMap (ε.inv.app z) :=
      (rr z).trans ((congrArg (· ≫ _) (markedMapCurveMap_id _)).trans (Category.id_comp _))
    rw [a1, a1, Category.assoc, n, ← Category.assoc, (hφ f).2.2, Category.assoc]

end HodgeAtoms
