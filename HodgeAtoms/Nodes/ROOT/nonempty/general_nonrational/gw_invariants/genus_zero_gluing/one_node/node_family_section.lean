module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.maps
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.map_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.map_comp

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_maps

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pull(" a "," q ")" => twoFibreProductStack a q
local notation "π(" a "," q ")" => pulledCurves a q

/-- The functor to curves with a section determined by the given section of the pulled-back
family over a fixed test scheme. -/
noncomputable def nodeFamilySectionFunctor {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B) {K : StackInGroupoids.{0}}
    (u : StackInGroupoids.Hom K D)
    (p : ∀ z : CoGrothendieck K.toSchPseudofunctor, AlgSpace.ofScheme.obj z.base ⟶
      (m.family (fib[a,⟨op z.base⟩].obj (fib[u,⟨op z.base⟩].obj z.fiber))).space.left)
    (hb : ∀ z, p z ≫ (m.family (fib[a,⟨op z.base⟩].obj (fib[u,⟨op z.base⟩].obj z.fiber))).space.hom = 𝟙 _)
    (hn : ∀ {z w : CoGrothendieck K.toSchPseudofunctor} (f : z ⟶ w),
      (p z).hom ≫ HodgeAtoms.markedCurveTotalMap
        ((CoGrothendieck.map (a.vcomp m.b)).map ((CoGrothendieck.map u).map f)) =
      yoneda.map f.base ≫ (p w).hom) (b0 : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    ↑(K.toSchPseudofunctor.obj b0) ⥤
      ↑((MarkedCurveSections.curvePseudofunctor.{0} n).obj b0) where
  obj x := Functor.elementsMk _ (fib[m.b, b0].obj (fib[a, b0].obj (fib[u, b0].obj x)))
    ⟨p ⟨b0.as.unop, x⟩, hb ⟨b0.as.unop, x⟩⟩
  map {x y} f := ⟨fib[m.b, b0].map (fib[a, b0].map (fib[u, b0].map f)), by
    apply SplitEpi.ext
    apply InducedCategory.hom_ext
    change (p ⟨b0.as.unop, x⟩).hom ≫
        (MarkedCurveSections.familyHom
          (((a.vcomp m.b).app b0).toFunctor.map ((u.app b0).toFunctor.map f))).left.hom =
      (p ⟨b0.as.unop, y⟩).hom
    have h := hn ((CoGrothendieck.ι K.toSchPseudofunctor b0.as.unop).map f)
    rw [coGrothendieck_map_ι_map u b0.as.unop f,
      coGrothendieck_map_ι_map (a.vcomp m.b) b0.as.unop
        ((u.app ⟨op b0.as.unop⟩).toFunctor.map f), HodgeAtoms.markedCurveTotalMap_ι] at h
    simp only [CoGrothendieck.ι_map_base, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h⟩
  map_id x := by
    apply Functor.Elements.hom_ext
    have e1 : (u.app b0).toFunctor.map (𝟙 x) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    have e2 : (a.app b0).toFunctor.map (𝟙 ((u.app b0).toFunctor.obj x)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    have e3 : (m.b.app b0).toFunctor.map
        (𝟙 ((a.app b0).toFunctor.obj ((u.app b0).toFunctor.obj x))) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    simp only [e1, e2, e3] <;> rfl
  map_comp {x y z} f g := by
    apply Functor.Elements.hom_ext
    simp only [Functor.map_comp] <;> rfl

/-- The naturality isomorphism for the section transformation: restriction of the given
section along an arrow agrees with the given section, by the naturality hypothesis. -/
noncomputable def nodeFamilySectionTransNat {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B) {K : StackInGroupoids.{0}}
    (u : StackInGroupoids.Hom K D)
    (p : ∀ z : CoGrothendieck K.toSchPseudofunctor, AlgSpace.ofScheme.obj z.base ⟶
      (m.family (fib[a,⟨op z.base⟩].obj (fib[u,⟨op z.base⟩].obj z.fiber))).space.left)
    (hb : ∀ z, p z ≫ (m.family (fib[a,⟨op z.base⟩].obj (fib[u,⟨op z.base⟩].obj z.fiber))).space.hom = 𝟙 _)
    (hn : ∀ {z w : CoGrothendieck K.toSchPseudofunctor} (f : z ⟶ w),
      (p z).hom ≫ HodgeAtoms.markedCurveTotalMap
        ((CoGrothendieck.map (a.vcomp m.b)).map ((CoGrothendieck.map u).map f)) =
      yoneda.map f.base ≫ (p w).hom) {b0 b1 : LocallyDiscrete Scheme.{0}ᵒᵖ} (g : b0 ⟶ b1) :
    (K.toSchPseudofunctor.map g ≫ (nodeFamilySectionFunctor m a u p hb hn b1).toCatHom) ≅
      ((nodeFamilySectionFunctor m a u p hb hn b0).toCatHom ≫
        (MarkedCurveSections.curvePseudofunctor.{0} n).map g) :=
    Cat.Hom.isoMk (NatIso.ofComponents (fun x =>
      Functor.Elements.isoMk ((Cat.Hom.toNatIso
          ((Pseudofunctor.StrongTrans.vcomp u
            (Pseudofunctor.StrongTrans.vcomp a m.b)).naturality g)).app x) (by
        set e := ((Cat.Hom.toNatIso
          ((Pseudofunctor.StrongTrans.vcomp u
            (Pseudofunctor.StrongTrans.vcomp a m.b)).naturality g)).app x).hom with he
        have heq : e = (((u ≫ a.vcomp m.b) :
            K.toSchPseudofunctor ⟶ markedCurveStack.{0} n).naturality g).hom.toNatTrans.app x :=
          rfl
        apply SplitEpi.ext
        apply InducedCategory.hom_ext
        apply pullback.hom_ext
        · have h := hn (show (⟨b1.as.unop,
              ((K.toSchPseudofunctor.map g).toFunctor.obj x)⟩ :
              CoGrothendieck K.toSchPseudofunctor) ⟶ ⟨b0.as.unop, x⟩ from
            ⟨g.as.unop, 𝟙 _⟩)
          rw [← coGrothendieck_map_comp_map] at h
          have heq2 : (((u ≫ a.vcomp m.b) :
              K.toSchPseudofunctor ⟶ markedCurveStack.{0} n).naturality
                g.as.unop.op.toLoc).hom.toNatTrans.app x = e := rfl
          simp only [HodgeAtoms.markedCurveTotalMap, CoGrothendieck.map_map_fiber,
            CoGrothendieck.map_map_base, AlgSpace.ofScheme_map_hom,
            CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc] at h
          rw [heq2] at h
          change (p ⟨b1.as.unop, ((K.toSchPseudofunctor.map g).toFunctor.obj x)⟩ ≫
              (MarkedCurveSections.familyHom e).left).hom ≫ pullback.fst _ _ = _
          simp only [InducedCategory.comp_hom, Category.assoc, AlgSpace.ofScheme_map_hom]
          exact h.trans (SplitEpi.pullback_section_fst
            (⟨(p ⟨b0.as.unop, x⟩).hom, congrArg InducedCategory.Hom.hom
              (hb ⟨b0.as.unop, x⟩)⟩ :
              SplitEpi (m.family (fib[a, ⟨op b0.as.unop⟩].obj
                (fib[u, ⟨op b0.as.unop⟩].obj x))).space.hom.hom)
            (AlgSpace.ofScheme.map g.as.unop).hom).symm
        · have hw : (MarkedCurveSections.familyHom e).left.hom ≫
              (MarkedCurveSections.familyOf
                (((markedCurveStack.{0} n).map g.as.toLoc).toFunctor.obj
                  (fib[m.b, b0].obj (fib[a, b0].obj (fib[u, b0].obj x))))).space.hom.hom =
            (MarkedCurveSections.familyOf (fib[m.b, b1].obj (fib[a, b1].obj (fib[u, b1].obj
              ((K.toSchPseudofunctor.map g).toFunctor.obj x))))).space.hom.hom := by
            exact congrArg InducedCategory.Hom.hom
              (Over.w (MarkedCurveSections.familyHom e))
          have h1 : (p ⟨b1.as.unop, ((K.toSchPseudofunctor.map g).toFunctor.obj x)⟩).hom ≫
              (m.family (fib[a, ⟨op b1.as.unop⟩].obj (fib[u, ⟨op b1.as.unop⟩].obj
                ((K.toSchPseudofunctor.map g).toFunctor.obj x)))).space.hom.hom = 𝟙 _ := by
            simpa using congrArg InducedCategory.Hom.hom
              (hb ⟨b1.as.unop, ((K.toSchPseudofunctor.map g).toFunctor.obj x)⟩)
          change (p ⟨b1.as.unop, ((K.toSchPseudofunctor.map g).toFunctor.obj x)⟩ ≫
              (MarkedCurveSections.familyHom e).left).hom ≫
            (MarkedCurveSections.familyOf
              (((markedCurveStack.{0} n).map g.as.toLoc).toFunctor.obj
                (fib[m.b, b0].obj (fib[a, b0].obj (fib[u, b0].obj x))))).space.hom.hom = _
          rw [InducedCategory.comp_hom, Category.assoc, hw, h1]
          exact (congrArg InducedCategory.Hom.hom
            (((MarkedCurveSections.curvePseudofunctor.{0} n).map g).toFunctor.obj
              ((nodeFamilySectionFunctor m a u p hb hn b0).obj x)).val.id).symm)) (by
      intro x y f
      apply Functor.Elements.hom_ext
      exact (Cat.Hom.toNatIso ((u ≫ a ≫ m.b).naturality g)).hom.naturality f))

/-- The strong transformation to the universal curve pseudofunctor determined by a map to the
base stack and a section of the pulled-back family: an object goes to its family together with
the given section. -/
noncomputable def nodeFamilySectionTrans {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B) {K : StackInGroupoids.{0}}
    (u : StackInGroupoids.Hom K D)
    (p : ∀ z : CoGrothendieck K.toSchPseudofunctor, AlgSpace.ofScheme.obj z.base ⟶
      (m.family (fib[a,⟨op z.base⟩].obj (fib[u,⟨op z.base⟩].obj z.fiber))).space.left)
    (hb : ∀ z, p z ≫ (m.family (fib[a,⟨op z.base⟩].obj (fib[u,⟨op z.base⟩].obj z.fiber))).space.hom = 𝟙 _)
    (hn : ∀ {z w : CoGrothendieck K.toSchPseudofunctor} (f : z ⟶ w),
      (p z).hom ≫ HodgeAtoms.markedCurveTotalMap
        ((CoGrothendieck.map (a.vcomp m.b)).map ((CoGrothendieck.map u).map f)) =
      yoneda.map f.base ≫ (p w).hom) :
    K.toSchPseudofunctor ⟶ MarkedCurveSections.curvePseudofunctor.{0} n where
  app b0 := (nodeFamilySectionFunctor m a u p hb hn b0).toCatHom
  naturality {b0 b1} g := nodeFamilySectionTransNat m a u p hb hn g
  naturality_naturality := by
    intro b0 b1 f g η
    have e := LocallyDiscrete.eq_of_hom η
    subst g
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    ext x
    apply Functor.Elements.hom_ext
    simp [nodeFamilySectionFunctor, Cat.Hom.toNatIso_hom]
  naturality_id := by
    intro b0
    ext x
    apply Functor.Elements.hom_ext
    have h := congrArg (fun μ => μ.toNatTrans.app x)
      ((u ≫ a ≫ m.b).naturality_id b0)
    exact h

  naturality_comp := by
    intro b0 b1 b2 f g
    ext x
    apply Functor.Elements.hom_ext
    have h := congrArg (fun μ => μ.toNatTrans.app x)
      ((u ≫ a ≫ m.b).naturality_comp f g)
    exact h

/-- The identification of the composite of `nodeFamilySectionTrans` with the projection to the
marked curve stack with the composite of the given maps, by identity components. -/
noncomputable def nodeFamilySectionTransIso {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B) {K : StackInGroupoids.{0}}
    (u : StackInGroupoids.Hom K D)
    (p : ∀ z : CoGrothendieck K.toSchPseudofunctor, AlgSpace.ofScheme.obj z.base ⟶
      (m.family (fib[a,⟨op z.base⟩].obj (fib[u,⟨op z.base⟩].obj z.fiber))).space.left)
    (hb : ∀ z, p z ≫ (m.family (fib[a,⟨op z.base⟩].obj (fib[u,⟨op z.base⟩].obj z.fiber))).space.hom = 𝟙 _)
    (hn : ∀ {z w : CoGrothendieck K.toSchPseudofunctor} (f : z ⟶ w),
      (p z).hom ≫ HodgeAtoms.markedCurveTotalMap
        ((CoGrothendieck.map (a.vcomp m.b)).map ((CoGrothendieck.map u).map f)) =
      yoneda.map f.base ≫ (p w).hom) :
    nodeFamilySectionTrans m a u p hb hn ≫ MarkedCurveSections.projection n ≅ u ≫ a ≫ m.b :=
  Pseudofunctor.StrongTrans.isoMk (fun b0 => Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => Iso.refl (((nodeFamilySectionTrans m a u p hb hn).app b0).toFunctor.obj x).obj)
    (fun {x y} f => by
      show (((nodeFamilySectionTrans m a u p hb hn) ≫
          MarkedCurveSections.projection n).app b0).toFunctor.map f ≫ 𝟙 _ =
        𝟙 _ ≫ ((u ≫ a ≫ m.b).app b0).toFunctor.map f
      rw [Category.id_comp, Category.comp_id]
      rfl))) (by
    intro b0 b1 g
    ext x
    let h := ((u ≫ a ≫ m.b).naturality g).hom.toNatTrans.app x
    change 𝟙 _ ≫ h = (𝟙 _ ≫ h ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
      ((markedCurveStack n).map g).toFunctor.map (𝟙 _)
    simp)

theorem nodeSectionPoint {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B) (T : Scheme.{0})
    (w : pull(a,q).toSchPseudofunctor.obj ⟨op T⟩)
    (d : D.toSchPseudofunctor.obj ⟨op T⟩) (x : C.toSchPseudofunctor.obj ⟨op T⟩)
    (y : (curvePseudofunctor n).obj ⟨op T⟩)
    (α : fib[π(a,q),⟨op T⟩].obj w ⟶ d)
    (β : fib[TauCeti.Stack.twoFiberProduct.snd.{1,0} a q,⟨op T⟩].obj w ⟶ x)
    (ε : fib[q,⟨op T⟩].obj x ⟶ fib[a,⟨op T⟩].obj d)
    (η : fib[m.c,⟨op T⟩].obj x ⟶ y) (ι : y.obj ⟶ fib[m.b,⟨op T⟩].obj (fib[a,⟨op T⟩].obj d))
    (he : fib[m.b,⟨op T⟩].map ε = cellAt m.comm.hom ⟨op T⟩ x ≫ η.hom ≫ ι)
    (hc : fib[a,⟨op T⟩].map α =
      cellAt (twoFibreProductComm a q).hom ⟨op T⟩ w ≫ fib[q,⟨op T⟩].map β ≫ ε) :
    m.point a T w ≫ m.familyMap (fib[a,⟨op T⟩].map α) = y.val.section_ ≫ (familyHom ι).left := by
  let L : Family n T ⥤ AlgSpace.{0} := {
    obj := fun z => (familyOf z).space.left
    map := fun l => (familyHom l).left
    map_id := fun z => by rw [familyHom_id]; rfl
    map_comp := fun f g => by rw [familyHom_comp, Over.comp_left] }
  let t := LocallyDiscrete.mk (op T)
  let z := fib[TauCeti.Stack.twoFiberProduct.snd.{1,0} a q,t].obj w
  let U := twoFibreProductComm a q
  have hi : cellAt U.inv t w ≫ cellAt U.hom t w = 𝟙 _ :=
    congrArg (fun r => cellAt r t w) U.inv_hom_id
  have hj : cellAt m.comm.inv t z ≫ cellAt m.comm.hom t z = 𝟙 _ :=
    congrArg (fun r => cellAt r t z) m.comm.inv_hom_id
  have hn : fib[m.b,t].map (fib[q,t].map β) ≫ cellAt m.comm.hom t x =
      cellAt m.comm.hom t z ≫ (fib[m.c,t].map β).hom :=
    (m.comm.hom.as.app t).toNatTrans.naturality β
  have eq : cellAt m.comm.inv t z ≫ fib[m.b,t].map (cellAt U.inv t w) ≫
      fib[m.b,t].map (fib[a,t].map α) = (fib[m.c,t].map β ≫ η).hom ≫ ι := by
    erw [← CategoryTheory.Functor.map_comp, hc, ← Category.assoc, hi, Category.id_comp,
      CategoryTheory.Functor.map_comp, he, ← Category.assoc (fib[m.b,t].map _), hn,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, hj, Category.id_comp, Category.assoc]
  have hs : (fib[m.c,t].obj z).val.section_ ≫ L.map (fib[m.c,t].map β ≫ η).hom = y.val.section_ :=
    congrArg (fun r : SplitEpi (familyOf y.obj).space.hom => r.section_) (fib[m.c,t].map β ≫ η).map_val
  rw [m.point_eq]
  change ((fib[m.c,t].obj z).val.section_ ≫ L.map (cellAt m.comm.inv t z) ≫
    L.map (fib[m.b,t].map (cellAt U.inv t w))) ≫ L.map (fib[m.b,t].map (fib[a,t].map α)) =
    y.val.section_ ≫ L.map ι
  rw [Category.assoc, Category.assoc, ← L.map_comp, ← L.map_comp, eq, L.map_comp,
    ← Category.assoc, hs]

theorem nodeProductTransport {K D B C G H : SchPseudofunctor.{0}} {S : Scheme.{0}}
    (q : C ⟶ B) (s : B ⟶ (schemeStack S).toSchPseudofunctor)
    (b : B ⟶ G) (c : C ⟶ H) (p : H ⟶ G) (e : q ≫ b ≅ c ≫ p)
    (hb : ∀ T, (fib[b,T].prod' fib[s,T]).IsEquivalence)
    (hc : ∀ T, (fib[c,T].prod' fib[q ≫ s,T]).IsEquivalence)
    (u : K ⟶ D) (a : D ⟶ B) (τ : K ⟶ H) (ι : τ ≫ p ≅ u ≫ a ≫ b) :
    ∃ (t : K ⟶ C) (η : t ≫ c ≅ τ) (ε : t ≫ q ≅ u ≫ a),
      ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : K.obj V),
        fib[b,V].map (cellAt ε.hom V w) = cellAt e.hom V (fib[t,V].obj w) ≫
          fib[p,V].map (cellAt η.hom V w) ≫ cellAt ι.hom V w := by
  obtain ⟨t, ⟨η⟩, ⟨hs⟩⟩ := exists_hom_of_product_over_scheme c (q ≫ s) hc τ ((u ≫ a) ≫ s)
  obtain ⟨ε, hε⟩ := exists_iso_of_product_over_scheme b s hb (t ≫ q) (u ≫ a)
    (α_ t q b ≪≫ Bicategory.whiskerLeftIso t e ≪≫ (α_ t c p).symm ≪≫
      Bicategory.whiskerRightIso η p ≪≫ ι ≪≫ (α_ u a b).symm) ⟨α_ t q s ≪≫ hs⟩
  refine ⟨t,η,ε,fun V w => (hε V w).trans ?_⟩
  change 𝟙 _ ≫ cellAt e.hom V (fib[t,V].obj w) ≫ 𝟙 _ ≫
    fib[p,V].map (cellAt η.hom V w) ≫ cellAt ι.hom V w ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

theorem nodeSectionProduct {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B) {K : StackInGroupoids.{0}}
    (u : StackInGroupoids.Hom K D)
    (τ : K.toSchPseudofunctor ⟶ curvePseudofunctor n)
    (ι : τ ≫ MarkedCurveSections.projection n ≅ u ≫ a ≫ m.b) :
    ∃ (t : K.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
      (η : t ≫ m.c ≅ τ) (ε : t ≫ q ≅ u ≫ a),
      ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : K.toSchPseudofunctor.obj V),
        fib[m.b,V].map (cellAt ε.hom V w) = cellAt m.comm.hom V (fib[t,V].obj w) ≫
          (cellAt η.hom V w).hom ≫ cellAt ι.hom V w := by
  exact nodeProductTransport (S := Spec (.of ℂ)) (K := K.toSchPseudofunctor)
    (D := D.toSchPseudofunctor) (B := B.toSchPseudofunctor) (C := C.toSchPseudofunctor)
    (G := markedCurveStack n) (H := curvePseudofunctor n) q s m.b m.c
    (MarkedCurveSections.projection n) m.comm m.base_equiv m.curve_equiv u a τ ι

theorem nodeSectionLift {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B) {K : StackInGroupoids.{0}}
    (u : StackInGroupoids.Hom K D)
    (p : ∀ z : CoGrothendieck K.toSchPseudofunctor, AlgSpace.ofScheme.obj z.base ⟶
      (m.family (fib[a,⟨op z.base⟩].obj (fib[u,⟨op z.base⟩].obj z.fiber))).space.left)
    (τ : K.toSchPseudofunctor ⟶ curvePseudofunctor n)
    (ι : τ ≫ MarkedCurveSections.projection n ≅ u ≫ a ≫ m.b)
    (hι : ∀ (T : Scheme.{0}) (w : K.toSchPseudofunctor.obj ⟨op T⟩),
      (fib[τ,⟨op T⟩].obj w).val.section_ ≫ (familyHom (cellAt ι.hom ⟨op T⟩ w)).left = p ⟨T,w⟩) :
    ∃ (l : StackInGroupoids.Hom K pull(a,q)) (o : Cell(K,D; u,l.vcomp π(a,q))),
      ∀ (T : Scheme.{0}) (w : K.toSchPseudofunctor.obj ⟨op T⟩),
        m.point a T (fib[l,⟨op T⟩].obj w) ≫
          m.familyMap (fib[a,⟨op T⟩].map ((o.inv.as.app ⟨op T⟩).toNatTrans.app w)) = p ⟨T,w⟩ := by
  obtain ⟨t,η,ε,hε⟩ := nodeSectionProduct m a u τ ι
  refine ⟨twoFibreProductLift a q u t ε.symm,
    (twoFibreProductLift_fstIso a q u t ε.symm).symm, fun T w => ?_⟩
  let V := LocallyDiscrete.mk (op T)
  let r := twoFibreProductLift a q u t ε.symm
  let α := twoFibreProductLift_fstIso a q u t ε.symm
  let β := twoFibreProductLift_sndIso a q u t ε.symm
  refine (nodeSectionPoint m a T (fib[r,V].obj w) (fib[u,V].obj w) (fib[t,V].obj w)
    (fib[τ,V].obj w) (cellAt α.hom V w) (cellAt β.hom V w) (cellAt ε.hom V w)
    (cellAt η.hom V w) (cellAt ι.hom V w) ?_ ?_).trans (hι T w)
  · exact hε V w
  · have e := congrArg (fun l => cellAt l V w) (twoFibreProductLift_comm a q u t ε.symm)
    change fib[a,V].map (cellAt α.hom V w) ≫ cellAt ε.inv V w =
      𝟙 _ ≫ cellAt (twoFibreProductComm a q).hom V (fib[r,V].obj w) ≫
        𝟙 _ ≫ fib[q,V].map (cellAt β.hom V w) at e
    have hi : cellAt ε.inv V w ≫ cellAt ε.hom V w = 𝟙 _ :=
      congrArg (fun l => cellAt l V w) ε.inv_hom_id
    rw [Category.id_comp, Category.id_comp] at e
    erw [← Category.assoc, ← e, Category.assoc, hi, Category.comp_id]

theorem nodeFamilySection {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B) {K : StackInGroupoids.{0}}
    (u : StackInGroupoids.Hom K D)
    (p : ∀ z : CoGrothendieck K.toSchPseudofunctor, AlgSpace.ofScheme.obj z.base ⟶
      (m.family (fib[a,⟨op z.base⟩].obj (fib[u,⟨op z.base⟩].obj z.fiber))).space.left)
    (hb : ∀ z, p z ≫ (m.family (fib[a,⟨op z.base⟩].obj (fib[u,⟨op z.base⟩].obj z.fiber))).space.hom = 𝟙 _)
    (hn : ∀ {z w : CoGrothendieck K.toSchPseudofunctor} (f : z ⟶ w),
      (p z).hom ≫ HodgeAtoms.markedCurveTotalMap
        ((CoGrothendieck.map (a.vcomp m.b)).map ((CoGrothendieck.map u).map f)) =
      yoneda.map f.base ≫ (p w).hom) :
    ∃ (l : StackInGroupoids.Hom K pull(a,q)) (o : Cell(K,D; u,l.vcomp π(a,q))),
      ∀ (T : Scheme.{0}) (w : K.toSchPseudofunctor.obj ⟨op T⟩),
        m.point a T (fib[l,⟨op T⟩].obj w) ≫
          m.familyMap (fib[a,⟨op T⟩].map ((o.inv.as.app ⟨op T⟩).toNatTrans.app w)) = p ⟨T,w⟩ := by
  let τ := nodeFamilySectionTrans m a u p hb hn
  let ι : τ ≫ MarkedCurveSections.projection n ≅ u ≫ a ≫ m.b :=
    nodeFamilySectionTransIso m a u p hb hn
  have hι (T : Scheme.{0}) (w : K.toSchPseudofunctor.obj ⟨op T⟩) :
      (fib[τ,⟨op T⟩].obj w).val.section_ ≫ (familyHom (cellAt ι.hom ⟨op T⟩ w)).left = p ⟨T,w⟩ := by
    change p ⟨T,w⟩ ≫ (familyHom (𝟙 (fib[m.b,⟨op T⟩].obj (fib[a,⟨op T⟩].obj (fib[u,⟨op T⟩].obj w))))).left = _
    rw [familyHom_id, Over.id_left, Category.comp_id]
  exact nodeSectionLift m a u p τ ι hι

end HodgeAtoms.Stack
