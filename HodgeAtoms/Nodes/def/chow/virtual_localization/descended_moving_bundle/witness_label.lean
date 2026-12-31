module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.restrict_label
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift

/-!
# The label of the cell of a quotient atlas, for an isomorphic group
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Drop(" G ")" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor

/-- Composition with a transport of the source does not change a transformation. -/
private theorem eqToHom_comp_heq {B : Type*} [Bicategory B] {P P' Q : B ⥤ᵖ Cat.{u, u + 1}}
    (h : P = P') (θ : P' ⟶ Q) : HEq (eqToHom h ≫ θ) θ := by
  subst h
  rw [eqToHom_refl]
  refine strongTrans_heq_of_components rfl rfl (fun _ => HEq.rfl) (fun u => heq_of_eq ?_)
  apply Iso.ext
  apply Cat.Hom₂.ext
  ext z
  simp
  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)

/-- The restriction of an equivariant map from a stack with trivial action is the restriction of
equivariant maps, up to the equality of the trivial actions. -/
theorem restrictTrivialEquivariant_heq {S : Scheme.{u}} {G T : Grp (Over S)} (ρ : G ⟶ T)
    (F X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (α : (Triv[T, F]).action ⟶ A.action) :
    HEq (restrictTrivialEquivariant ρ F X A α)
      (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) α) :=
  eqToHom_comp_heq _ _

/-- An inverse automorphism followed by a natural arrow, at equal points. -/
private theorem inv_comp_heq {E : Cat.{u, u + 1}} {c : E ⟶ E} (n : 𝟙 E ⟶ c) {y y' : E} (hy : y = y')
    {l : y ≅ y} {l' : y' ≅ y'} (hl : HEq l l') :
    HEq (l.inv ≫ n.toNatTrans.app y) (l'.inv ≫ n.toNatTrans.app y') := by
  subst hy
  obtain rfl := eq_of_heq hl
  rfl

/-- The middle arrow of a composite may be replaced by an equal one when its fibre is compared. -/
private theorem conj_fiber_heq {B : Type*} [Category* B] {Z : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {X Y Y' W : Z.CoGrothendieck} (a : X ⟶ Y) (b : Y' ⟶ W) {k k' : Y ⟶ Y'} (hk : k = k') {δ : Type u}
    {d : δ} (h : HEq (a ≫ k ≫ b).fiber d) : HEq (a ≫ k' ≫ b).fiber d := by
  subst hk
  exact h

/-- The component of the cell of a labelled cell witness, conjugated by the comparison of the quotient
map, is the inverse of the automorphism given by the label of the restricted quotient transformation. -/
theorem StackActionQuotientLabelledCellWitness.labelled_restrict {S : Scheme.{u}}
    {G : Grp (Over S)} [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : FppfSliceStack S} {T : Grp (Over S)} {ε : T ≅ G}
    (h : groupSchemeActionProjectionPseudofunctor T.X (OnBase F) = (trivialDmStackGroupAction T F).smul)
    (w : StackActionQuotientLabelledCellWitness G F T ε
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)) rfl h)
    {r : (Triv[T, F]).action ⟶
      Drop(T).comp (stackActionQuotientSlicePresentation G F Triv[G, F]).1}
    (hr : HEq r (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ε.hom)
      (A' := trivialCoherentAction (yonedaGrp.obj G)
        (stackActionQuotientSlicePresentation G F Triv[G, F]).1) w.quotient))
    (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩) :
    let Z := (stackActionQuotientSlicePresentation G F Triv[G, F]).1
    let t : StackInGroupoids.Hom (OnBase F).X (stackActionQuotient G F Triv[G, F]).X :=
      (stackActionQuotientAtlasMap G F Triv[G, F]).left
    HEq (w.comparison.inv.app ⟨V, z.snd⟩ ≫
        (show (sliceExtensionTotalComparison Z).obj ⟨V, (t.app ⟨op V⟩).toFunctor.obj z.snd⟩ ⟶
            (sliceExtensionTotalComparison Z).obj ⟨V, (t.app ⟨op V⟩).toFunctor.obj z.snd⟩ from
          ((w.cell.hom.as.app ⟨op V⟩).toNatTrans.app z).1) ≫ w.comparison.hom.app ⟨V, z.snd⟩).fiber
      ((trivialActionLabelIso (yonedaGrp.obj T) F.val Z r z.snd.1.base
          (sliceExtensionActionGroupPoint F.property.1 F.property.2 V z) z.snd.1.fiber).inv ≫
        (Z.mapId ⟨op z.snd.1.base⟩).inv.toNatTrans.app _) := by
  intro Z t
  have cast : ∀ {a' : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X (OnBase F).X}
      (h : groupSchemeActionProjectionPseudofunctor T.X (OnBase F) = a')
      (cell : (groupSchemeActionProjectionPseudofunctor T.X (OnBase F) ≫ t :
        (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor ⟶
          (stackActionQuotient G F Triv[G, F]).X.toSchPseudofunctor) ≅
        groupSchemeActionProjectionPseudofunctor T.X (OnBase F) ≫ t),
      HEq (show (groupSchemeActionProjectionPseudofunctor T.X (OnBase F) ≫ t :
        (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor ⟶
          (stackActionQuotient G F Triv[G, F]).X.toSchPseudofunctor) ≅ a' ≫ t from h ▸ cell) cell := by
    intro a' h cell
    subst h
    rfl
  have key : ∀ {a' : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X (OnBase F).X}
      (_ : groupSchemeActionProjectionPseudofunctor T.X (OnBase F) = a')
      (c : (groupSchemeActionProjectionPseudofunctor T.X (OnBase F) ≫ t :
        (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor ⟶
          (stackActionQuotient G F Triv[G, F]).X.toSchPseudofunctor) ≅ a' ≫ t)
      (cell : (groupSchemeActionProjectionPseudofunctor T.X (OnBase F) ≫ t :
        (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor ⟶
          (stackActionQuotient G F Triv[G, F]).X.toSchPseudofunctor) ≅
        groupSchemeActionProjectionPseudofunctor T.X (OnBase F) ≫ t), HEq c cell →
      HEq ((Pseudofunctor.StrongTrans.isoApp c ⟨op V⟩).hom.toNatTrans.app z).val
        ((cell.hom.as.app ⟨op V⟩).toNatTrans.app z).val := by
    intro a' h c cell hc
    subst h
    obtain rfl := eq_of_heq hc
    rw [Pseudofunctor.StrongTrans.isoApp_hom]
  have h₁ := w.labelled V z
  refine (conj_fiber_heq _ _ (eq_of_heq (key h _ w.cell (cast h w.cell))) h₁).trans ?_
  have hF := (trivialCoherentAction_restrictGroup (yonedaGrp.map ε.hom) F.val).symm
  have h₃ := eq_of_heq (restrictGroup_app_heq (yonedaGrp.map ε.hom) hF w.quotient hr (op z.snd.1.base))
  exact (inv_comp_heq (E := Z.obj ⟨op z.snd.1.base⟩) (Z.mapId ⟨op z.snd.1.base⟩).inv
    (congrArg (fun k => (Cat.Hom.toFunctor k).obj z.snd.1.fiber) h₃)
    (trivialActionLabelIso_restrictGroup_heq (yonedaGrp.map ε.hom) w.quotient hr z.snd.1.base _ _)).symm

end HodgeAtoms
