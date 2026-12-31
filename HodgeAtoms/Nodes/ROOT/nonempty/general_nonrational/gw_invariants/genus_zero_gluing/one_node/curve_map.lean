module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- A family of objects over the objects of `F` with compatible arrows, in a stack in groupoids, is
isomorphic to the family of a map of stacks. -/
theorem exists_strongTrans_of_arrows {F M : SchPseudofunctor.{u}}
    (hM : ∀ U : Scheme.{u}ᵒᵖ, IsGroupoid (M.obj ⟨U⟩))
    (X : ∀ z : CoGrothendieck F, M.obj ⟨op z.base⟩)
    (φ : ∀ {z w : CoGrothendieck F}, (z ⟶ w) →
      ((CoGrothendieck.mk z.base (X z) : CoGrothendieck M) ⟶ CoGrothendieck.mk w.base (X w)))
    (hb : ∀ {z w : CoGrothendieck F} (f : z ⟶ w), (φ f).base = f.base)
    (h1 : ∀ z, φ (𝟙 z) = 𝟙 _)
    (h2 : ∀ {z w t : CoGrothendieck F} (f : z ⟶ w) (f' : w ⟶ t), φ (f ≫ f') = φ f ≫ φ f') :
    ∃ (α : F ⟶ M) (ψ : ∀ z : CoGrothendieck F, (CoGrothendieck.mk z.base (X z) : CoGrothendieck M) ⟶
        CoGrothendieck.mk z.base ((CoGrothendieck.map α).obj z).fiber),
      (∀ z, (ψ z).base = 𝟙 _) ∧ ∀ {z w : CoGrothendieck F} (f : z ⟶ w),
        ψ z ≫ (CoGrothendieck.map α).map f = φ f ≫ ψ w := by
  let H : CoGrothendieck F ⥤ CoGrothendieck M :=
    { obj := fun z => ⟨z.base, X z⟩
      map := φ
      map_id := h1
      map_comp := h2 }
  have hH : H ⋙ CoGrothendieck.forget _ = CoGrothendieck.forget _ :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun z w f =>
      (hb f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
  obtain ⟨α, ε, hε⟩ := exists_strongTrans_of_model hM (CoGrothendieck.forget _)
    (𝟭 (CoGrothendieck M)) rfl H hH
  refine ⟨α, fun z => ε.inv.app z, fun z => ?_, fun f => (ε.inv.naturality f).symm⟩
  obtain ⟨q, hq⟩ := hε z
  have hq' : (ε.hom.app z).base = 𝟙 z.base := hq
  have m : (ε.inv.app z).base ≫ (ε.hom.app z).base = 𝟙 z.base :=
    congrArg (fun t => t.base) (ε.inv_hom_id_app z)
  rw [hq'] at m
  exact (Category.comp_id _).symm.trans m

/-- Two families of genus-zero marked prestable curves over the same objects are glued at one mark
of each to a third one, naturally in the objects. -/
theorem oneNode_curveMap {n₁ n₂ k : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂)
    (e : OneNodeMarks i₁ i₂ ≃ Fin k) {F : SchPseudofunctor.{u}} (x : F ⟶ markedCurveStack.{u} n₁)
    (y : F ⟶ markedCurveStack.{u} n₂) :
    ∃ g : F ⟶ markedCurveStack.{u} k, Nonempty (OneNodeCurveCutGluing i₁ i₂ e x y g) := by
  classical
  choose X hX using fun z : CoGrothendieck F => oneNodeCurveGlued_exists i₁ i₂ e
    ((CoGrothendieck.map x).obj z).fiber ((CoGrothendieck.map y).obj z).fiber
  have g (z) := Classical.choice (hX z)
  obtain ⟨φ, hb, h1, h2, hl, hr⟩ := exists_glued_curve_arrows (CoGrothendieck.forget F)
    (fun z => ((CoGrothendieck.map x).obj z).fiber) (fun z => ((CoGrothendieck.map y).obj z).fiber) X g
    (fun f => (CoGrothendieck.map x).map f) (fun f => (CoGrothendieck.map y).map f)
    (fun _ => rfl) (fun _ => rfl) (fun z => (CoGrothendieck.map x).map_id z)
    (fun z => (CoGrothendieck.map y).map_id z) (fun f f' => (CoGrothendieck.map x).map_comp f f')
    (fun f f' => (CoGrothendieck.map y).map_comp f f')
  obtain ⟨α, ψ, hψ, nat⟩ := exists_strongTrans_of_arrows
    (fun U => markedCurveStack_isGroupoid k U) X φ hb h1 h2
  choose r rl rr using fun z => (g z).exists_transport (ψ z) (hψ z)
  have n {z w : CoGrothendieck F} (f : z ⟶ w) :
      markedCurveTotalMap (ψ z) ≫ markedCurveTotalMap ((CoGrothendieck.map α).map f) =
        markedCurveTotalMap (φ f) ≫ markedCurveTotalMap (ψ w) :=
    (markedCurveTotalMap_comp _ _).symm.trans
      ((congrArg markedCurveTotalMap (nat f)).trans (markedCurveTotalMap_comp _ _))
  refine ⟨α, ⟨⟨r, fun {z w} f => ?_, fun {z w} f => ?_⟩⟩⟩
  · rw [rl z, rl w, Category.assoc]
    exact (congrArg ((g z).left.left.hom ≫ ·) (n f)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ markedCurveTotalMap (ψ w)) (hl f)).trans (Category.assoc _ _ _)))
  · rw [rr z, rr w, Category.assoc]
    exact (congrArg ((g z).right.left.hom ≫ ·) (n f)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ markedCurveTotalMap (ψ w)) (hr f)).trans (Category.assoc _ _ _)))

/-- Two gluings of the same curves at the same marks are isomorphic, compatibly with the pieces. -/
theorem OneNodeCurveCutGluing.unique {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {F : SchPseudofunctor.{u}} {x : F ⟶ markedCurveStack.{u} n₁}
    {y : F ⟶ markedCurveStack.{u} n₂} {g g' : F ⟶ markedCurveStack.{u} k}
    (G : OneNodeCurveCutGluing i₁ i₂ e x y g) (G' : OneNodeCurveCutGluing i₁ i₂ e x y g') :
    ∃ ε : @Iso (F ⟶ markedCurveStack.{u} k)
        (Pseudofunctor.StrongTrans.homCategory (F := F) (G := markedCurveStack.{u} k)) g g', ∀ z : Pseudofunctor.CoGrothendieck F,
      (G.glue z).left ≫ familyHom ((ε.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber) =
          (G'.glue z).left ∧
        (G.glue z).right ≫ familyHom ((ε.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber) =
          (G'.glue z).right := by
  classical
  have arr (z : CoGrothendieck F) := (G.glue z).arrow (G'.glue z) (𝟙 _) (𝟙 _) (𝟙 z.base) rfl rfl
  have arr' (z : CoGrothendieck F) := (G'.glue z).arrow (G.glue z) (𝟙 _) (𝟙 _) (𝟙 z.base) rfl rfl
  choose a ha _ using arr
  choose b hb _ using arr'
  have one {n : ℕ} {T : Scheme.{u}} (X : Family n T) :
      markedCurveTotalMap (𝟙 (CoGrothendieck.mk T X : CoGrothendieck (markedCurveStack.{u} n))) =
        𝟙 _ := markedCurveTotalMap_id _
  simp only [one, Category.id_comp] at ha hb
  have ab (z) : a z ≫ b z = 𝟙 _ := by
    refine ((G.glue z).arrow (G.glue z) (𝟙 _) (𝟙 _) (𝟙 z.base) rfl rfl).unique
      ⟨?_, ?_, ?_⟩ ⟨rfl, ?_, ?_⟩
    · exact (congrArg₂ (· ≫ ·) (ha z).1 (hb z).1).trans (Category.comp_id _)
    · rw [markedCurveTotalMap_comp, ← Category.assoc, (ha z).2.1, (hb z).2.1, one]
      exact (Category.id_comp _).symm
    · rw [markedCurveTotalMap_comp, ← Category.assoc, (ha z).2.2, (hb z).2.2, one]
      exact (Category.id_comp _).symm
    · rw [one, one]; exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [one, one]; exact (Category.comp_id _).trans (Category.id_comp _).symm
  have ba (z) : b z ≫ a z = 𝟙 _ := by
    refine ((G'.glue z).arrow (G'.glue z) (𝟙 _) (𝟙 _) (𝟙 z.base) rfl rfl).unique
      ⟨?_, ?_, ?_⟩ ⟨rfl, ?_, ?_⟩
    · exact (congrArg₂ (· ≫ ·) (hb z).1 (ha z).1).trans (Category.comp_id _)
    · rw [markedCurveTotalMap_comp, ← Category.assoc, (hb z).2.1, (ha z).2.1, one]
      exact (Category.id_comp _).symm
    · rw [markedCurveTotalMap_comp, ← Category.assoc, (hb z).2.2, (ha z).2.2, one]
      exact (Category.id_comp _).symm
    · rw [one, one]; exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [one, one]; exact (Category.comp_id _).trans (Category.id_comp _).symm
  let η : CoGrothendieck.map g ≅ CoGrothendieck.map g' :=
    NatIso.ofComponents (fun z => ⟨a z, b z, ab z, ba z⟩) (fun {z w} f => by
      refine ((G.glue z).arrow (G'.glue w) ((CoGrothendieck.map x).map f)
        ((CoGrothendieck.map y).map f) f.base rfl rfl).unique ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
      · exact (congrArg (f.base ≫ ·) (ha w).1).trans (Category.comp_id _)
      · exact (congrArg ((G.glue z).left.left.hom ≫ ·) (markedCurveTotalMap_comp _ _)).trans
          (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ markedCurveTotalMap (a w))
            (G.left_comm f))).trans ((Category.assoc _ _ _).trans
              (congrArg (markedCurveTotalMap ((CoGrothendieck.map x).map f) ≫ ·) (ha w).2.1)))
      · exact (congrArg ((G.glue z).right.left.hom ≫ ·) (markedCurveTotalMap_comp _ _)).trans
          (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ markedCurveTotalMap (a w))
            (G.right_comm f))).trans ((Category.assoc _ _ _).trans
              (congrArg (markedCurveTotalMap ((CoGrothendieck.map y).map f) ≫ ·) (ha w).2.2)))
      · exact (congrArg (· ≫ f.base) (ha z).1).trans (Category.id_comp _)
      · exact (congrArg ((G.glue z).left.left.hom ≫ ·) (markedCurveTotalMap_comp _ _)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ markedCurveTotalMap
            ((CoGrothendieck.map g').map f)) (ha z).2.1).trans (G'.left_comm f)))
      · exact (congrArg ((G.glue z).right.left.hom ≫ ·) (markedCurveTotalMap_comp _ _)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ markedCurveTotalMap
            ((CoGrothendieck.map g').map f)) (ha z).2.2).trans (G'.right_comm f))))
  obtain ⟨i, hi⟩ := exists_strongTransIso_of_total g g' η (fun z => (ha z).1)
  have key (z : CoGrothendieck F) :
      (familyHom ((i.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber)).left.hom =
        markedCurveTotalMap (a z) :=
    (markedCurveTotalMap_ι _).symm.trans (congrArg markedCurveTotalMap (hi z.base z.fiber))
  refine ⟨i, fun z => ⟨?_, ?_⟩⟩
  · apply Over.OverMorphism.ext
    apply InducedCategory.Hom.ext
    exact (congrArg ((G.glue z).left.left.hom ≫ ·) (key z)).trans (ha z).2.1
  · apply Over.OverMorphism.ext
    apply InducedCategory.Hom.ext
    exact (congrArg ((G.glue z).right.left.hom ≫ ·) (key z)).trans (ha z).2.2

end HodgeAtoms
