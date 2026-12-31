module

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_inverse

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.restricted_label
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_laws
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_mul
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_support

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe r z v w u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
/-- The projection of the product of the group with the stack. -/
local notation "pr[" T ", " F "]" =>
  groupSchemeActionProjectionPseudofunctor (Grp.X T) (OnBase F)
/-- The atlas of the quotient by the trivial action. -/
local notation "atlas[" G ", " F "]" => CommaMorphism.left
  (stackActionQuotientAtlasMap G F (trivialCoherentAction (yonedaGrp.obj G) (F).val))

/-- The component of a two-cell at a point only depends on the two-cell. -/
theorem cellAt_heq_of_heq {P F Q : StackInGroupoids.{u}} {t : StackInGroupoids.Hom F Q}
    {p a a' : StackInGroupoids.Hom P F} (ha : a = a')
    (c : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a ≫ t)
    (c' : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a' ≫ t) (h : HEq c c')
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P.toSchPseudofunctor.obj V) :
    HEq (cellAt c.hom V x) (cellAt c'.hom V x) := by
  subst ha
  cases h
  rfl

/-- A comparison over the identity intertwines two vertical loops if it does so on fibres. -/
theorem vertical_conjugation_of_fiber_heq_eqToIso {C : Type*} [Category* C]
    {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v,w}} {Y L L' : Z.CoGrothendieck}
    (m : Y ⟶ Y) (l : L ⟶ L) (c : Y ≅ L') (e : L' = L)
    (_hc : ∃ h, c.hom.base = eqToHom h) (hm : m.base = 𝟙 _) (hl : l.base = 𝟙 _)
    (hf : HEq (c.inv ≫ m ≫ c.hom).fiber l.fiber) :
    m ≫ (c ≪≫ eqToIso e).hom = (c ≪≫ eqToIso e).hom ≫ l := by
  subst e
  have h : c.inv.base ≫ c.hom.base = 𝟙 L'.base :=
    congrArg Pseudofunctor.CoGrothendieck.Hom.base c.inv_hom_id
  have hb : (c.inv ≫ m ≫ c.hom).base = l.base := by
    change c.inv.base ≫ m.base ≫ c.hom.base = l.base
    rw [hm, Category.id_comp, h, hl]
  have he : c.inv ≫ m ≫ c.hom = l := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hb ?_
    apply eq_of_heq
    exact (heq_comp_eqToHom_iff _ _ _).mpr hf
  rw [← he, eqToIso_refl, Iso.trans_refl, Iso.hom_inv_id_assoc]

/-- The automorphisms of the value of a cocone of a trivial action given by the labels form a
multiplicative family. -/
theorem exists_labelLoops {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ GrpCat.{r})
    (F Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (q : (trivialCoherentAction P F).action ⟶
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z)
    (U : C) (x : F.obj ⟨op U⟩) :
    let a := P.singleObjSection.toFunctor.obj (op U)
    let y : Z.obj ⟨op U⟩ := (q.app ⟨a⟩).toFunctor.obj x
    ∃ l : P.obj (op U) → ((⟨U, y⟩ : Z.CoGrothendieck) ⟶ ⟨U, y⟩),
      l 1 = 𝟙 _ ∧ (∀ a b, l (a * b) = l a ≫ l b) ∧
      ∀ g, (l g).base = 𝟙 U ∧
        HEq (l g).fiber ((trivialActionLabelIso P F Z q U g x).hom ≫
          (Z.mapId ⟨op U⟩).inv.toNatTrans.app y) := by
  intro a y
  let I := Pseudofunctor.CoGrothendieck.ι Z U
  let l₀ (g : P.obj (op U)) : y ⟶ y := (trivialActionLabelIso P F Z q U g x).hom
  refine ⟨fun g => I.map (l₀ g), ?_, fun g h => ?_, fun g => ⟨rfl, HEq.rfl⟩⟩
  · exact (congrArg I.map (trivialActionLabelIso_one P F Z q U x)).trans (I.map_id y)
  · exact (congrArg I.map (trivialActionLabelIso_mul P F Z q U g h x)).trans (I.map_comp _ _)

/-- The labelled cell of the quotient by a trivial action is conjugate, at each test of the
stack, to one antimultiplicative family of endomorphisms indexed by the points of the group. -/
theorem exists_labelledCell_conjugation {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom]
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] (F : FppfSliceStack S)
    (T : Grp (Over S)) (e : T ≅ G)
    (w : StackActionQuotientLabelledCellWitness G F T e pr[T, F]
      (trivialDmStackGroupAction T F).smul rfl rfl)
    (cell : (pr[T, F] ≫ atlas[G, F] :
      (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor ⟶
        (stackActionQuotient G F (trivialCoherentAction (yonedaGrp.obj G)
          F.val)).X.toSchPseudofunctor) ≅ pr[T, F] ≫ atlas[G, F])
    (hcell : HEq cell w.cell) (V : Scheme.{u})
    (s : ((OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩)) :
    ∃ (L : (stackActionQuotientSlicePresentation G F
          (trivialCoherentAction (yonedaGrp.obj G) F.val)).1.CoGrothendieck)
      (c : (((atlas[G, F]).app ⟨op V⟩).toFunctor.obj s).val ≅ L)
      (l : (yonedaGrp.obj T).obj (op s.1.base) → (L ⟶ L)),
      l 1 = 𝟙 L ∧ (∀ a b, l (a * b) = l b ≫ l a) ∧
      ∀ (g) (i : ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor.obj g ≅
          ((OnBase F).toBase.app ⟨op V⟩).toFunctor.obj s),
        (show ((((atlas[G, F]).app ⟨op V⟩).toFunctor.obj s).val ⟶
            (((atlas[G, F]).app ⟨op V⟩).toFunctor.obj s).val) from
          (cellAt cell.hom ⟨op V⟩ ⟨g, s, i⟩).val) ≫ c.hom =
        c.hom ≫ l (sliceExtensionActionGroupPoint F.property.1 F.property.2 V ⟨g, s, i⟩) := by
  let A := trivialCoherentAction (yonedaGrp.obj G) F.val
  let Z := (stackActionQuotientSlicePresentation G F A).1
  let q := w.quotient
  let U := s.1.base
  let z : Pseudofunctor.CoGrothendieck (OnBase F).X.toSchPseudofunctor := ⟨V, s⟩
  let c := w.comparison.app z
  let f : (yonedaGrp.obj T).obj (op U) →* (yonedaGrp.obj G).obj (op U) :=
    ((yonedaGrp.map e.hom).app (op U)).hom
  obtain ⟨l, h1, hmul, hl⟩ := exists_labelLoops (yonedaGrp.obj G) F.val Z q U s.1.fiber
  have hc : ∃ r, c.hom.base = eqToHom r := by
    let p := Pseudofunctor.CoGrothendieck.forget Z
    have : p.IsHomLift (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) c.hom :=
      w.comparison_lifts z
    have h₁ := IsHomLift.domain_eq p
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) c.hom
    have h₂ : c.hom.base = eqToHom h₁ ≫ 𝟙 _ ≫ eqToHom rfl :=
      IsHomLift.fac' p (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) c.hom
    rw [eqToHom_refl, Category.id_comp, Category.comp_id] at h₂
    exact ⟨_, h₂⟩
  have eL := congrArg (fun a => (⟨U, a⟩ : Z.CoGrothendieck))
    (restrictedLabel_obj G F Z q U s.1.fiber)
  refine ⟨_, c ≪≫ eqToIso eL, fun a => l (f a)⁻¹, ?_, fun a b => ?_, fun g i => ?_⟩
  · simp only [map_one, inv_one]
    exact h1
  · simp only [map_mul, mul_inv_rev, hmul]
  let x : CategoricalPullback ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor
    ((OnBase F).toBase.app ⟨op V⟩).toFunctor := ⟨g, s, i⟩
  let O := ((atlas[G, F]).app ⟨op V⟩).toFunctor.obj s
  let m : O ⟶ O := (Pseudofunctor.StrongTrans.isoApp w.cell ⟨op V⟩).hom.toNatTrans.app x
  let m' : O ⟶ O := cellAt cell.hom ⟨op V⟩ x
  have hm₀ : (show O ⟶ O from cellAt w.cell.hom ⟨op V⟩ x) = m := congrArg
    (fun k => k.toNatTrans.app x)
    (Pseudofunctor.StrongTrans.isoApp_hom w.cell ⟨op V⟩).symm
  have he : m' = m := (eq_of_heq
    (cellAt_heq_of_heq (trivialDmStackGroupAction_smul_eq_proj T F).symm cell w.cell hcell
      ⟨op V⟩ x)).trans hm₀
  let a := sliceExtensionActionGroupPoint F.property.1 F.property.2 V x
  have hw := w.labelled V x
  dsimp only at hw
  rw [HodgeAtoms.Stack.trivialActionLabelIso_inv] at hw
  have hf : HEq (c.inv ≫ m.val ≫ c.hom).fiber (l (f a)⁻¹).fiber :=
    HEq.trans hw (hl (f a)⁻¹).2.symm
  have hm := vertical_conjugation_of_fiber_heq_eqToIso m.val (l (f a)⁻¹) c eL hc
    (fiber_hom_base_eq_id m) (hl (f a)⁻¹).1 hf
  change m'.val ≫ (c ≪≫ eqToIso eL).hom = (c ≪≫ eqToIso eL).hom ≫ l (f a)⁻¹
  rw [he]
  exact hm

end HodgeAtoms
