module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_curve_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_point
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_descent_section
import HodgeAtoms.Nodes.def.stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_total_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion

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

theorem nodeFamilyMeeting {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {B C B₁ C₁ B₂ C₂ D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {q₁ : StackInGroupoids.Hom C₁ B₁} {q₂ : StackInGroupoids.Hom C₂ B₂}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {s₁ : StackInGroupoids.Hom B₁ (schemeStack (Spec (.of ℂ)))}
    {s₂ : StackInGroupoids.Hom B₂ (schemeStack (Spec (.of ℂ)))}
    {m : CurveStackModel k q s} {m₁ : CurveStackModel n₁ q₁ s₁} {m₂ : CurveStackModel n₂ q₂ s₂}
    {γ : StackInGroupoids.Hom D B} {a₁ : StackInGroupoids.Hom D B₁} {a₂ : StackInGroupoids.Hom D B₂}
    (H : OneNodeCurveCutGluing (F := D.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁ m₁.b) (Pseudofunctor.StrongTrans.vcomp a₂ m₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ m.b))
    (l : StackInGroupoids.Hom pull(a₁,q₁) pull(γ,q))
    (r : StackInGroupoids.Hom pull(a₂,q₂) pull(γ,q))
    (σ : StackInGroupoids.Hom D pull(a₁,q₁))
    (t : StackInGroupoids.Hom D pull(a₂,q₂))
    (overL : Cell(pull(a₁,q₁), D; π(a₁,q₁), l.vcomp π(γ,q)))
    (overR : Cell(pull(a₂,q₂), D; π(a₂,q₂), r.vcomp π(γ,q)))
    (sectionL : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, σ.vcomp π(a₁,q₁)))
    (sectionR : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, t.vcomp π(a₂,q₂)))
    (left_point : ∀ (T : Scheme.{0}) (w : (twoFibreProductStack a₁ q₁).toSchPseudofunctor.obj ⟨op T⟩),
    m.point γ T (fib[l,⟨op T⟩].obj w) ≫
        m.familyMap (fib[γ,⟨op T⟩].map ((overL.inv.as.app ⟨op T⟩).toNatTrans.app w)) =
      m₁.point a₁ T w ≫ (H.glue (CoGrothendieck.mk T (fib[(pulledCurves a₁ q₁),⟨op T⟩].obj w))).left.left)
    (right_point : ∀ (T : Scheme.{0}) (w : (twoFibreProductStack a₂ q₂).toSchPseudofunctor.obj ⟨op T⟩),
    m.point γ T (fib[r,⟨op T⟩].obj w) ≫
        m.familyMap (fib[γ,⟨op T⟩].map ((overR.inv.as.app ⟨op T⟩).toNatTrans.app w)) =
      m₂.point a₂ T w ≫ (H.glue (CoGrothendieck.mk T (fib[(pulledCurves a₂ q₂),⟨op T⟩].obj w))).right.left)
    (left_mark : ∀ (T : Scheme.{0}) (d : D.toSchPseudofunctor.obj ⟨op T⟩),
    m₁.point a₁ T (fib[σ,⟨op T⟩].obj d) ≫
        m₁.familyMap (fib[a₁,⟨op T⟩].map ((sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d)) =
      (m₁.family (fib[a₁,⟨op T⟩].obj d)).marking i₁)
    (right_mark : ∀ (T : Scheme.{0}) (d : D.toSchPseudofunctor.obj ⟨op T⟩),
    m₂.point a₂ T (fib[t,⟨op T⟩].obj d) ≫
        m₂.familyMap (fib[a₂,⟨op T⟩].map ((sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d)) =
      (m₂.family (fib[a₂,⟨op T⟩].obj d)).marking i₂)
    : ∃ node : Cell(D, pull(γ,q); t.vcomp r, σ.vcomp l), sectionR ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) t overR ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) t r π(γ,q)).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) node π(γ,q) =
    sectionL ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) σ overL ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) σ l π(γ,q)).symm := by
  -- The prescribed comparison of the two projections to `D`, from the two sections.
  let cellR : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor,
      (t.vcomp r).vcomp π(γ,q)) :=
    sectionR ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) t overR ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) t r π(γ,q)).symm
  let cellL : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor,
      (σ.vcomp l).vcomp π(γ,q)) :=
    sectionL ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) σ overL ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) σ l π(γ,q)).symm
  let e1 : Cell(D, D; (t.vcomp r).vcomp π(γ,q), (σ.vcomp l).vcomp π(γ,q)) := cellR.symm ≪≫ cellL
  -- The two marks of a glued curve coincide after the inclusions of the pieces.
  have glue_mark : ∀ z : CoGrothendieck D.toSchPseudofunctor,
      ((familyOf ((CoGrothendieck.map (a₁.vcomp m₁.b)).obj z).fiber).marking i₁).hom ≫
          (H.glue z).left.left.hom =
        ((familyOf ((CoGrothendieck.map (a₂.vcomp m₂.b)).obj z).fiber).marking i₂).hom ≫
          (H.glue z).right.left.hom := by
    intro z
    obtain ⟨𝒰, h𝒰⟩ := (H.glue z).etaleLocally
    apply yonedaEquiv.injective
    refine eq_of_forall_map_cover 𝒰.f ?_ ?_ ?_
    · have h0 : Sieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.etaleTopology z.base :=
        𝒰.mem_grothendieckTopology
      exact Scheme.etaleTopology_le_fppfTopology _ h0
    · exact (familyOf ((CoGrothendieck.map (γ.vcomp m.b)).obj z).fiber).space.left.property.isSheaf
    · intro i
      obtain ⟨P₁, P₂, P, c₁, c₂, c, a, b, ⟨hc₁, hc₂, -⟩, hpo, ha, hb, -, -⟩ := h𝒰 i
      have key : yoneda.map (𝒰.f i) ≫
            ((familyOf ((CoGrothendieck.map (a₁.vcomp m₁.b)).obj z).fiber).marking i₁).hom ≫
            (H.glue z).left.left.hom =
          yoneda.map (𝒰.f i) ≫
            ((familyOf ((CoGrothendieck.map (a₂.vcomp m₂.b)).obj z).fiber).marking i₂).hom ≫
            (H.glue z).right.left.hom := by
        calc yoneda.map (𝒰.f i) ≫
              ((familyOf ((CoGrothendieck.map (a₁.vcomp m₁.b)).obj z).fiber).marking i₁).hom ≫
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
              ((familyOf ((CoGrothendieck.map (a₂.vcomp m₂.b)).obj z).fiber).marking i₂).hom ≫
              (H.glue z).right.left.hom := by
              simp only [← Category.assoc]
              exact congrArg (· ≫ (H.glue z).right.left.hom) (hc₂.marking i₂)
      rw [yonedaEquiv_naturality, yonedaEquiv_naturality]
      exact congrArg yonedaEquiv key
  -- Maps of curves compose and preserve identities.
  have fam_comp : ∀ {n : ℕ} {B' C' : StackInGroupoids.{0}} {q' : StackInGroupoids.Hom C' B'}
      {s' : StackInGroupoids.Hom B' (schemeStack (Spec (.of ℂ)))} (mm : CurveStackModel n q' s')
      {T : Scheme.{0}} {x y z : B'.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y) (g : y ⟶ z),
      mm.familyMap (f ≫ g) = mm.familyMap f ≫ mm.familyMap g := by
    intro n B' C' q' s' mm T x y z f g
    show (familyHom (fib[mm.b,⟨op T⟩].map (f ≫ g))).left = _
    rw [Functor.map_comp, familyHom_comp, Over.comp_left]
  have fam_id : ∀ {n : ℕ} {B' C' : StackInGroupoids.{0}} {q' : StackInGroupoids.Hom C' B'}
      {s' : StackInGroupoids.Hom B' (schemeStack (Spec (.of ℂ)))} (mm : CurveStackModel n q' s')
      {T : Scheme.{0}} {x : B'.toSchPseudofunctor.obj ⟨op T⟩},
      mm.familyMap (𝟙 x) = 𝟙 _ := by
    intro n B' C' q' s' mm T x
    show (familyHom (fib[mm.b,⟨op T⟩].map (𝟙 x))).left = _
    rw [CategoryTheory.Functor.map_id, familyHom_id]
    rfl
  -- The total map of a vertical arrow for a composite map to the marked curve stack.
  have fam_total_ι : ∀ {n : ℕ} {B' C' D' : StackInGroupoids.{0}} {q' : StackInGroupoids.Hom C' B'}
      {s' : StackInGroupoids.Hom B' (schemeStack (Spec (.of ℂ)))} (mm : CurveStackModel n q' s')
      (a : StackInGroupoids.Hom D' B') {T : Scheme.{0}}
      {x y : D'.toSchPseudofunctor.obj ⟨op T⟩} (h : x ⟶ y),
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp mm.b)).map
          ((CoGrothendieck.ι D'.toSchPseudofunctor T).map h)) =
        (mm.familyMap (fib[a,⟨op T⟩].map h)).hom := by
    intro n B' C' D' q' s' mm a T x y h
    rw [coGrothendieck_map_ι_map, HodgeAtoms.markedCurveTotalMap_ι]
    rfl
  -- Components of inverse cells are inverse arrows.
  have comp_inv_hom : ∀ {Y X : StackInGroupoids.{0}} {φ ψ : StackInGroupoids.Hom Y X}
      (α : Cell(Y, X; φ, ψ)) (T : Scheme.{0}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩),
      (α.inv.as.app ⟨op T⟩).toNatTrans.app y ≫ (α.hom.as.app ⟨op T⟩).toNatTrans.app y = 𝟙 _ := by
    intro Y X φ ψ α T y
    rw [← Cat.Hom₂.comp_app, ← Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    exact congrArg (fun β => (β.as.app ⟨op T⟩).toNatTrans.app y) α.inv_hom_id
  have comp_hom_inv : ∀ {Y X : StackInGroupoids.{0}} {φ ψ : StackInGroupoids.Hom Y X}
      (α : Cell(Y, X; φ, ψ)) (T : Scheme.{0}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩),
      (α.hom.as.app ⟨op T⟩).toNatTrans.app y ≫ (α.inv.as.app ⟨op T⟩).toNatTrans.app y = 𝟙 _ := by
    intro Y X φ ψ α T y
    rw [← Cat.Hom₂.comp_app, ← Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    exact congrArg (fun β => (β.as.app ⟨op T⟩).toNatTrans.app y) α.hom_inv_id
  -- The components of the prescribed comparison `e1`.
  have e1comp : ∀ (T : Scheme.{0}) (d : D.toSchPseudofunctor.obj ⟨op T⟩),
      (e1.hom.as.app ⟨op T⟩).toNatTrans.app d =
        ((overR.inv.as.app ⟨op T⟩).toNatTrans.app (fib[t,⟨op T⟩].obj d) ≫
            (sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d) ≫
          ((sectionL.hom.as.app ⟨op T⟩).toNatTrans.app d ≫
            (overL.hom.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d)) := by
    intro T d
    show (((cellR.symm ≪≫ cellL).hom.as.app ⟨op T⟩).toNatTrans.app d) = _
    simp only [cellR, cellL, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app, Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.Hom₂.comp_app, Category.id_comp,
      Category.comp_id]
    simp only [Cat.associator_inv_app, Cat.associator_hom_app, Cat.whiskerLeft_app, eqToHom_refl,
      Category.id_comp, Category.comp_id, Category.assoc]
    show 𝟙 _ ≫ (overR.inv.as.app ⟨op T⟩).toNatTrans.app (fib[t,⟨op T⟩].obj d) ≫
        (sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d ≫ (sectionL.hom.as.app ⟨op T⟩).toNatTrans.app d ≫
        (overL.hom.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d) ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  -- The point of a pulled-back curve is transported to the common glued point.
  have hstar : ∀ (T : Scheme.{0}) (d : D.toSchPseudofunctor.obj ⟨op T⟩),
      m.point γ T (fib[r,⟨op T⟩].obj (fib[t,⟨op T⟩].obj d)) ≫
          m.familyMap (fib[γ,⟨op T⟩].map ((e1.hom.as.app ⟨op T⟩).toNatTrans.app d)) =
        m.point γ T (fib[l,⟨op T⟩].obj (fib[σ,⟨op T⟩].obj d)) := by
    intro T d
    have eL : m.point γ T (fib[l,⟨op T⟩].obj (fib[σ,⟨op T⟩].obj d)) ≫
        m.familyMap (fib[γ,⟨op T⟩].map ((overL.inv.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d) ≫
          (sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d)) =
        (m₁.family (fib[a₁,⟨op T⟩].obj d)).marking i₁ ≫
          (H.glue (CoGrothendieck.mk T d)).left.left := by
      have h2 : (H.glue (CoGrothendieck.mk T (fib[π(a₁,q₁),⟨op T⟩].obj (fib[σ,⟨op T⟩].obj d)))).left.left ≫
          m.familyMap (fib[γ,⟨op T⟩].map ((sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d)) =
          m₁.familyMap (fib[a₁,⟨op T⟩].map ((sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d)) ≫
            (H.glue (CoGrothendieck.mk T d)).left.left := by
        apply InducedCategory.hom_ext
        show ((H.glue (CoGrothendieck.mk T (fib[π(a₁,q₁),⟨op T⟩].obj (fib[σ,⟨op T⟩].obj d)))).left.left).hom ≫
            (m.familyMap (fib[γ,⟨op T⟩].map ((sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d))).hom =
          (m₁.familyMap (fib[a₁,⟨op T⟩].map ((sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d))).hom ≫
            ((H.glue (CoGrothendieck.mk T d)).left.left).hom
        rw [← fam_total_ι m γ, ← fam_total_ι m₁ a₁]
        exact H.left_comm ((CoGrothendieck.ι D.toSchPseudofunctor T).map
          ((sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d))
      calc m.point γ T (fib[l,⟨op T⟩].obj (fib[σ,⟨op T⟩].obj d)) ≫
            m.familyMap (fib[γ,⟨op T⟩].map ((overL.inv.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d) ≫
              (sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d))
          = (m.point γ T (fib[l,⟨op T⟩].obj (fib[σ,⟨op T⟩].obj d)) ≫
              m.familyMap (fib[γ,⟨op T⟩].map ((overL.inv.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d)))) ≫
              m.familyMap (fib[γ,⟨op T⟩].map ((sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d)) := by
            rw [CategoryTheory.Functor.map_comp, fam_comp, Category.assoc]
        _ = (m₁.point a₁ T (fib[σ,⟨op T⟩].obj d) ≫
              (H.glue (CoGrothendieck.mk T (fib[π(a₁,q₁),⟨op T⟩].obj (fib[σ,⟨op T⟩].obj d)))).left.left) ≫
              m.familyMap (fib[γ,⟨op T⟩].map ((sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d)) := by
            exact congrArg (· ≫ _) (left_point T (fib[σ,⟨op T⟩].obj d))
        _ = (m₁.point a₁ T (fib[σ,⟨op T⟩].obj d) ≫
              m₁.familyMap (fib[a₁,⟨op T⟩].map ((sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d))) ≫
              (H.glue (CoGrothendieck.mk T d)).left.left := by
            rw [Category.assoc, h2, ← Category.assoc]
        _ = (m₁.family (fib[a₁,⟨op T⟩].obj d)).marking i₁ ≫
              (H.glue (CoGrothendieck.mk T d)).left.left := by
            rw [left_mark]
    have eR : m.point γ T (fib[r,⟨op T⟩].obj (fib[t,⟨op T⟩].obj d)) ≫
        m.familyMap (fib[γ,⟨op T⟩].map ((overR.inv.as.app ⟨op T⟩).toNatTrans.app (fib[t,⟨op T⟩].obj d) ≫
          (sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d)) =
        (m₂.family (fib[a₂,⟨op T⟩].obj d)).marking i₂ ≫
          (H.glue (CoGrothendieck.mk T d)).right.left := by
      have h2 : (H.glue (CoGrothendieck.mk T (fib[π(a₂,q₂),⟨op T⟩].obj (fib[t,⟨op T⟩].obj d)))).right.left ≫
          m.familyMap (fib[γ,⟨op T⟩].map ((sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d)) =
          m₂.familyMap (fib[a₂,⟨op T⟩].map ((sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d)) ≫
            (H.glue (CoGrothendieck.mk T d)).right.left := by
        apply InducedCategory.hom_ext
        show ((H.glue (CoGrothendieck.mk T (fib[π(a₂,q₂),⟨op T⟩].obj (fib[t,⟨op T⟩].obj d)))).right.left).hom ≫
            (m.familyMap (fib[γ,⟨op T⟩].map ((sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d))).hom =
          (m₂.familyMap (fib[a₂,⟨op T⟩].map ((sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d))).hom ≫
            ((H.glue (CoGrothendieck.mk T d)).right.left).hom
        rw [← fam_total_ι m γ, ← fam_total_ι m₂ a₂]
        exact H.right_comm ((CoGrothendieck.ι D.toSchPseudofunctor T).map
          ((sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d))
      calc m.point γ T (fib[r,⟨op T⟩].obj (fib[t,⟨op T⟩].obj d)) ≫
            m.familyMap (fib[γ,⟨op T⟩].map ((overR.inv.as.app ⟨op T⟩).toNatTrans.app (fib[t,⟨op T⟩].obj d) ≫
              (sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d))
          = (m.point γ T (fib[r,⟨op T⟩].obj (fib[t,⟨op T⟩].obj d)) ≫
              m.familyMap (fib[γ,⟨op T⟩].map ((overR.inv.as.app ⟨op T⟩).toNatTrans.app (fib[t,⟨op T⟩].obj d)))) ≫
              m.familyMap (fib[γ,⟨op T⟩].map ((sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d)) := by
            rw [CategoryTheory.Functor.map_comp, fam_comp, Category.assoc]
        _ = (m₂.point a₂ T (fib[t,⟨op T⟩].obj d) ≫
              (H.glue (CoGrothendieck.mk T (fib[π(a₂,q₂),⟨op T⟩].obj (fib[t,⟨op T⟩].obj d)))).right.left) ≫
              m.familyMap (fib[γ,⟨op T⟩].map ((sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d)) := by
            exact congrArg (· ≫ _) (right_point T (fib[t,⟨op T⟩].obj d))
        _ = (m₂.point a₂ T (fib[t,⟨op T⟩].obj d) ≫
              m₂.familyMap (fib[a₂,⟨op T⟩].map ((sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d))) ≫
              (H.glue (CoGrothendieck.mk T d)).right.left := by
            rw [Category.assoc, h2, ← Category.assoc]
        _ = (m₂.family (fib[a₂,⟨op T⟩].obj d)).marking i₂ ≫
              (H.glue (CoGrothendieck.mk T d)).right.left := by
            rw [right_mark]
    have hαL : ((overL.inv.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d) ≫
          (sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d) ≫
        ((sectionL.hom.as.app ⟨op T⟩).toNatTrans.app d ≫
          (overL.hom.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d)) = 𝟙 _ := by
      rw [Category.assoc, ← Category.assoc ((sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d),
        comp_inv_hom sectionL T d, Category.id_comp, comp_inv_hom overL T]
    have hfamL : m.familyMap (fib[γ,⟨op T⟩].map ((overL.inv.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d) ≫
          (sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d)) ≫
        m.familyMap (fib[γ,⟨op T⟩].map ((sectionL.hom.as.app ⟨op T⟩).toNatTrans.app d ≫
          (overL.hom.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d))) = 𝟙 _ := by
      rw [← fam_comp, ← CategoryTheory.Functor.map_comp, hαL,
        CategoryTheory.Functor.map_id, fam_id]
    calc m.point γ T (fib[r,⟨op T⟩].obj (fib[t,⟨op T⟩].obj d)) ≫
          m.familyMap (fib[γ,⟨op T⟩].map ((e1.hom.as.app ⟨op T⟩).toNatTrans.app d))
        = (m.point γ T (fib[r,⟨op T⟩].obj (fib[t,⟨op T⟩].obj d)) ≫
            m.familyMap (fib[γ,⟨op T⟩].map ((overR.inv.as.app ⟨op T⟩).toNatTrans.app (fib[t,⟨op T⟩].obj d) ≫
              (sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d))) ≫
            m.familyMap (fib[γ,⟨op T⟩].map ((sectionL.hom.as.app ⟨op T⟩).toNatTrans.app d ≫
              (overL.hom.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d))) := by
          rw [e1comp T d, CategoryTheory.Functor.map_comp, fam_comp, Category.assoc]
      _ = ((m₁.family (fib[a₁,⟨op T⟩].obj d)).marking i₁ ≫
            (H.glue (CoGrothendieck.mk T d)).left.left) ≫
            m.familyMap (fib[γ,⟨op T⟩].map ((sectionL.hom.as.app ⟨op T⟩).toNatTrans.app d ≫
              (overL.hom.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d))) := by
          have hglue := glue_mark (CoGrothendieck.mk T d)
          rw [eR]
          apply congrArg (· ≫ _)
          apply InducedCategory.hom_ext
          show (((m₂.family (fib[a₂,⟨op T⟩].obj d)).marking i₂ ≫
              (H.glue (CoGrothendieck.mk T d)).right.left)).hom =
            (((m₁.family (fib[a₁,⟨op T⟩].obj d)).marking i₁ ≫
              (H.glue (CoGrothendieck.mk T d)).left.left)).hom
          exact hglue.symm
      _ = (m.point γ T (fib[l,⟨op T⟩].obj (fib[σ,⟨op T⟩].obj d)) ≫
            m.familyMap (fib[γ,⟨op T⟩].map ((overL.inv.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d) ≫
              (sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d))) ≫
            m.familyMap (fib[γ,⟨op T⟩].map ((sectionL.hom.as.app ⟨op T⟩).toNatTrans.app d ≫
              (overL.hom.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d))) := by
          exact congrArg (· ≫ _) eL.symm
      _ = m.point γ T (fib[l,⟨op T⟩].obj (fib[σ,⟨op T⟩].obj d)) ≫ 𝟙 _ :=
          congrArg (m.point γ T (fib[l,⟨op T⟩].obj (fib[σ,⟨op T⟩].obj d)) ≫ ·) hfamL
      _ = m.point γ T (fib[l,⟨op T⟩].obj (fib[σ,⟨op T⟩].obj d)) :=
          Category.comp_id _
  -- A point of a pulled-back curve is a section of its family.
  have point_section : ∀ (T : Scheme.{0}) (w : pull(γ,q).toSchPseudofunctor.obj ⟨op T⟩),
      (m.point γ T w).hom ≫
          (m.family (fib[γ,⟨op T⟩].obj (fib[π(γ,q),⟨op T⟩].obj w))).space.hom.hom = 𝟙 _ := by
    intro T w
    exact congrArg InducedCategory.Hom.hom ((nodeFamilyPoint m γ).1 T w)
  -- A point of a pulled-back curve is natural in total arrows of the pulled curves.
  have point_natural : ∀ {z w : CoGrothendieck pull(γ,q).toSchPseudofunctor} (θ : z ⟶ w),
      (m.point γ z.base z.fiber).hom ≫
          HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (γ.vcomp m.b)).map
            ((CoGrothendieck.map π(γ,q)).map θ)) =
        yoneda.map θ.base ≫ (m.point γ w.base w.fiber).hom := by
    intro z w θ
    exact (nodeFamilyPoint m γ).2 θ
  -- An arrow of the pulled curves over one base arrow is determined by its projection to `D`.
  have total_unique : ∀ {X Y : CoGrothendieck D.toSchPseudofunctor}
      {θ₁ θ₂ : (CoGrothendieck.map (t.vcomp r)).obj X ⟶ (CoGrothendieck.map (σ.vcomp l)).obj Y},
      (CoGrothendieck.map π(γ,q)).map θ₁ = (CoGrothendieck.map π(γ,q)).map θ₂ → θ₁ = θ₂ := by
    intro X Y θ₁ θ₂ hπ
    obtain ⟨T, d⟩ := X
    obtain ⟨T', d'⟩ := Y
    obtain ⟨u₁, f₁⟩ := θ₁
    obtain ⟨u₂, f₂⟩ := θ₂
    have hbase : u₁ = u₂ := congrArg CoGrothendieck.Hom.base hπ
    subst hbase
    refine CoGrothendieck.Hom.ext _ _ rfl ?_
    simp only [eqToHom_refl, Category.comp_id]
    have hπfib := ((CoGrothendieck.Hom.ext_iff _ _).mp hπ).2
    simp only [CoGrothendieck.map_map_fiber, eqToHom_refl, Category.comp_id] at hπfib
    have hπT : fib[π(γ,q),⟨op T⟩].map f₁ = fib[π(γ,q),⟨op T⟩].map f₂ :=
      (cancel_mono _).mp hπfib
    have nodePointVertical : ∀ {S : Scheme.{0}} {x y : pull(γ,q).toSchPseudofunctor.obj ⟨op S⟩}
        (l : x ⟶ y),
        m.point γ S x ≫ m.familyMap (fib[γ,⟨op S⟩].map (fib[π(γ,q),⟨op S⟩].map l)) =
          m.point γ S y := by
      intro S x y l
      have hnat := (nodeFamilyPoint m γ).2 ((CoGrothendieck.ι _ S).map l)
      rw [coGrothendieck_map_ι_map, coGrothendieck_map_ι_map, HodgeAtoms.markedCurveTotalMap_ι,
        CoGrothendieck.ι_map_base] at hnat
      apply InducedCategory.hom_ext
      exact hnat.trans ((congrArg (· ≫ (m.point γ S y).hom) (yoneda.map_id S)).trans
        (Category.id_comp _))
    exact (nodePointLift m γ T _ _ _ (nodePointVertical f₁)).unique rfl hπT.symm
  have lift_exists : ∀ (T : Scheme.{0}) (d : D.toSchPseudofunctor.obj ⟨op T⟩),
      ∃! f : fib[r,⟨op T⟩].obj (fib[t,⟨op T⟩].obj d) ⟶ fib[l,⟨op T⟩].obj (fib[σ,⟨op T⟩].obj d),
        fib[π(γ,q),⟨op T⟩].map f = (e1.hom.as.app ⟨op T⟩).toNatTrans.app d :=
    fun T d => nodePointLift m γ T _ _ _ (hstar T d)
  have f_exists : ∀ (T : Scheme.{0}) (d : D.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ f : fib[r,⟨op T⟩].obj (fib[t,⟨op T⟩].obj d) ⟶ fib[l,⟨op T⟩].obj (fib[σ,⟨op T⟩].obj d),
        fib[π(γ,q),⟨op T⟩].map f = (e1.hom.as.app ⟨op T⟩).toNatTrans.app d :=
    fun T d => (lift_exists T d).exists
  choose f hf using f_exists
  -- The isomorphism of total functors induced by the lifts.
  let η : CoGrothendieck.map (t.vcomp r) ≅ CoGrothendieck.map (σ.vcomp l) :=
    NatIso.ofComponents (fun ⟨T, d⟩ =>
      (CoGrothendieck.ι pull(γ,q).toSchPseudofunctor T).mapIso (asIso (f T d))) (by
      intro X Y θ
      obtain ⟨T, d⟩ := X
      obtain ⟨T', d'⟩ := Y
      apply total_unique
      have hnat := (coGrothendieckMapIso e1).hom.naturality θ
      rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app] at hnat
      simp only [NatIso.ofComponents_hom_app, Functor.mapIso_hom, asIso_hom]
      rw [Functor.map_comp, Functor.map_comp, coGrothendieck_map_ι_map, coGrothendieck_map_ι_map,
        hf T' d', hf T d, ← coGrothendieck_map_comp_map, ← coGrothendieck_map_comp_map]
      exact hnat)
  obtain ⟨node, hnode⟩ := exists_strongTransIso_of_total (t.vcomp r) (σ.vcomp l) η (by
    intro X
    obtain ⟨T, d⟩ := X
    simp only [NatIso.ofComponents_hom_app, Functor.mapIso_hom, asIso_hom]
    rfl)
  refine ⟨node, ?_⟩
  have hnodecomp : ∀ (T : Scheme.{0}) (d : D.toSchPseudofunctor.obj ⟨op T⟩),
      cellAt node.hom ⟨op T⟩ d = f T d := by
    intro T d
    have hfiber := ((CoGrothendieck.Hom.ext_iff _ _).mp (hnode T d)).2
    simp only [NatIso.ofComponents_hom_app, Functor.mapIso_hom, asIso_hom,
      CoGrothendieck.ι_map_fiber, eqToHom_refl, Category.comp_id] at hfiber
    exact (cancel_mono _).mp hfiber
  apply HodgeAtoms.DmSquare.iso_eq_of_cellAt_eq
  intro V d
  obtain ⟨⟨T⟩⟩ := V
  simp only [Iso.symm_hom, HodgeAtoms.DmSquare.cellAt_trans_hom,
    HodgeAtoms.DmSquare.cellAt_whiskerLeftIso_hom,
    HodgeAtoms.DmSquare.cellAt_whiskerRightIso_hom, HodgeAtoms.DmSquare.cellAt_associator_hom,
    HodgeAtoms.DmSquare.cellAt_associator_inv, Category.id_comp, Category.comp_id]
  rw [hnodecomp T d, hf T d, e1comp T d]
  show (sectionR.hom.as.app ⟨op T⟩).toNatTrans.app d ≫
      (overR.hom.as.app ⟨op T⟩).toNatTrans.app (fib[t,⟨op T⟩].obj d) ≫ 𝟙 _ ≫
      (((overR.inv.as.app ⟨op T⟩).toNatTrans.app (fib[t,⟨op T⟩].obj d) ≫
        (sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d) ≫
        ((sectionL.hom.as.app ⟨op T⟩).toNatTrans.app d ≫
          (overL.hom.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d))) =
    (sectionL.hom.as.app ⟨op T⟩).toNatTrans.app d ≫
      (overL.hom.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id,
    Category.assoc ((overR.inv.as.app ⟨op T⟩).toNatTrans.app (fib[t,⟨op T⟩].obj d))
      ((sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d)
      ((sectionL.hom.as.app ⟨op T⟩).toNatTrans.app d ≫
        (overL.hom.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d)),
    ← Category.assoc ((overR.hom.as.app ⟨op T⟩).toNatTrans.app (fib[t,⟨op T⟩].obj d))
      ((overR.inv.as.app ⟨op T⟩).toNatTrans.app (fib[t,⟨op T⟩].obj d))
      ((sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d ≫
        ((sectionL.hom.as.app ⟨op T⟩).toNatTrans.app d ≫
          (overL.hom.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d))),
    ← Category.assoc ((sectionR.hom.as.app ⟨op T⟩).toNatTrans.app d)
      (((overR.hom.as.app ⟨op T⟩).toNatTrans.app (fib[t,⟨op T⟩].obj d)) ≫
        ((overR.inv.as.app ⟨op T⟩).toNatTrans.app (fib[t,⟨op T⟩].obj d)))
      ((sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d ≫
        ((sectionL.hom.as.app ⟨op T⟩).toNatTrans.app d ≫
          (overL.hom.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d))),
    comp_hom_inv overR T _,
    show ((sectionR.hom.as.app ⟨op T⟩).toNatTrans.app d ≫
        𝟙 ((π(a₂,q₂).app ⟨op T⟩).toFunctor.obj (fib[t,⟨op T⟩].obj d))) =
      (sectionR.hom.as.app ⟨op T⟩).toNatTrans.app d from Category.comp_id _,
    ← Category.assoc ((sectionR.hom.as.app ⟨op T⟩).toNatTrans.app d)
      ((sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d)
      ((sectionL.hom.as.app ⟨op T⟩).toNatTrans.app d ≫
        (overL.hom.as.app ⟨op T⟩).toNatTrans.app (fib[σ,⟨op T⟩].obj d)),
    comp_hom_inv sectionR T d, Category.id_comp]

end HodgeAtoms.Stack
