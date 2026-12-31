module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.section_evaluation_bijective
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open scoped MonObj

namespace HodgeAtoms.Stack

universe u
variable {S : Scheme.{u}} {G P : Over S} [GrpObj G] [ModObj G P]
open QuotientStack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Evaluation on a section determines a total arrow even when its base varies. -/
theorem quotientSlice_existsUnique_arrow_of_section
    (x y : (quotientSlice G P).CoGrothendieck)
    (s : x.base ⟶ x.fiber.E) (hs : s ≫ x.fiber.π = 𝟙 _)
    (b : x.base ⟶ y.base) (t : x.base ⟶ y.fiber.E) (ht : t ≫ y.fiber.π = b)
    (he : t ≫ y.fiber.eps = s ≫ x.fiber.eps) :
    ∃! m : x ⟶ y, m.base = b ∧ s ≫ m.fiber.u ≫ pullback.fst y.fiber.π m.base = t := by
  let X : QuotientStackObj G P x.base := x.fiber
  let Y : QuotientStackObj G P y.base := y.fiber
  let a : x.base ⟶ (pullbackObj b Y).E := pullback.lift t (𝟙 _) (ht.trans (Category.id_comp b).symm)
  have ha : a ≫ (pullbackObj b Y).π = 𝟙 _ := pullback.lift_snd _ _ _
  have ha' : a ≫ pullback.fst Y.π b = t := pullback.lift_fst _ _ _
  have hae : a ≫ (pullbackObj b Y).eps = s ≫ X.eps :=
    (Category.assoc a (pullback.fst Y.π b) Y.eps).symm.trans
      ((congrArg (· ≫ Y.eps) ha').trans he)
  have bij := quotientStackHom_sectionEvaluation_bijective (x := X) (y := pullbackObj b Y) s hs
  obtain ⟨m, hm⟩ := bij.surjective ⟨a, ha, hae⟩
  have hm' : s ≫ m.u = a := congrArg Subtype.val hm
  refine ⟨⟨b, m⟩, ⟨rfl, (Category.assoc s m.u (pullback.fst Y.π b)).symm.trans
    ((congrArg (· ≫ pullback.fst Y.π b) hm').trans ha')⟩, ?_⟩
  rintro ⟨c, l⟩ ⟨hc, hl⟩
  change c = b at hc
  subst c
  let k : X ⟶ pullbackObj b Y := l
  have eq : s ≫ k.u = a := by
    apply (IsPullback.of_hasPullback Y.π b).hom_ext
    · exact (Category.assoc _ _ _).trans (hl.trans ha'.symm)
    · exact (Category.assoc s k.u (pullbackObj b Y).π).trans
        ((congrArg (s ≫ ·) k.overT).trans (hs.trans ha.symm))
  have hk : k = m := bij.injective (Subtype.ext (eq.trans hm'.symm))
  change (⟨b, k⟩ : x ⟶ y) = ⟨b, m⟩
  rw [hk]

/-- The two projections from a framed object to the underlying object and
to the atlas commute with changes of the object in the quotient. -/
theorem quotientSlice_frame_spans (G P : Over S) [GrpObj G] [ModObj G P] [Smooth G.hom] :
    let C := (quotientSlice G P).CoGrothendieck
    let A : C := ⟨P, trivialQuotientStackObjAt G P P (𝟙 P)⟩
    let D : C → C := fun x =>
      ⟨x.fiber.E, trivialQuotientStackObjAt G P x.fiber.E x.fiber.eps⟩
    ∃ (p : ∀ x : C, D x ⟶ x) (r : ∀ x : C, D x ⟶ A),
      (∀ x, (p x).base = x.fiber.π) ∧ (∀ x, (r x).base = x.fiber.eps) ∧
      ∀ {x y : C} (f : x ⟶ y), ∃ m : D x ⟶ D y, m ≫ p y = p x ≫ f ∧ m ≫ r y = r x := by
  intro C A D
  let obj (x : C) : QuotientStackObj G P x.base := x.fiber
  let tot {x y : C} (f : x ⟶ y) : (obj x).E ⟶ (obj y).E :=
    f.fiber.u ≫ pullback.fst (obj y).π f.base
  have comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) : tot (f ≫ g) = tot f ≫ tot g := by
    let a : obj x ⟶ pullbackObj f.base (obj y) := f.fiber
    let b : obj y ⟶ pullbackObj g.base (obj z) := g.fiber
    change (a.u ≫ (pullbackHom f.base b).u ≫
      (pullbackLeftPullbackSndIso (obj z).π g.base f.base).hom) ≫
        pullback.fst (obj z).π (f.base ≫ g.base) =
      (a.u ≫ pullback.fst (obj y).π f.base) ≫ b.u ≫ pullback.fst (obj z).π g.base
    have h : (pullbackHom f.base b).u ≫ pullback.fst (pullbackObj g.base (obj z)).π f.base =
        pullback.fst (obj y).π f.base ≫ b.u := pullback.lift_fst _ _ _
    erw [Category.assoc, Category.assoc, pullbackLeftPullbackSndIso_hom_fst,
      reassoc_of% h, Category.assoc]
  let s (x : C) : (D x).base ⟶ (obj (D x)).E := TauCeti.freeModι G (obj x).E
  let t : P ⟶ (obj A).E := TauCeti.freeModι G P
  have hs (x : C) : s x ≫ (obj (D x)).π = 𝟙 _ ∧ s x ≫ (obj (D x)).eps = (obj x).eps :=
    freeModι_trivialQuotientStackObjAt G P _ (obj x).eps
  have ht : t ≫ (obj A).π = 𝟙 _ ∧ t ≫ (obj A).eps = 𝟙 P :=
    freeModι_trivialQuotientStackObjAt G P P (𝟙 P)
  have hp (x : C) : ∃! f : D x ⟶ x, f.base = (obj x).π ∧ s x ≫ tot f = 𝟙 (obj x).E :=
    quotientSlice_existsUnique_arrow_of_section (D x) x (s x) (hs x).1 _ _
      (Category.id_comp _) ((Category.id_comp _).trans (hs x).2.symm)
  have hr (x : C) : ∃! f : D x ⟶ A,
      f.base = (obj x).eps ∧ s x ≫ tot f = (obj x).eps ≫ t := by
    apply quotientSlice_existsUnique_arrow_of_section (D x) A (s x) (hs x).1
    · exact (Category.assoc _ _ _).trans ((congrArg ((obj x).eps ≫ ·) ht.1).trans
        (Category.comp_id _))
    · exact (Category.assoc _ _ _).trans ((congrArg ((obj x).eps ≫ ·) ht.2).trans
        ((Category.comp_id _).trans (hs x).2.symm))
  choose p pp using fun x => (hp x).exists
  choose r rr using fun x => (hr x).exists
  refine ⟨p, r, fun x => (pp x).1, fun x => (rr x).1, ?_⟩
  intro x y f
  have hπ : tot f ≫ (obj y).π = (obj x).π ≫ f.base := by
    let a : obj x ⟶ pullbackObj f.base (obj y) := f.fiber
    change (a.u ≫ pullback.fst (obj y).π f.base) ≫ (obj y).π = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ f.base) a.overT
  have hε : tot f ≫ (obj y).eps = (obj x).eps :=
    (Category.assoc _ _ _).trans f.fiber.commutes
  have hm : ∃! m : D x ⟶ D y, m.base = tot f ∧ s x ≫ tot m = tot f ≫ s y := by
    apply quotientSlice_existsUnique_arrow_of_section (D x) (D y) (s x) (hs x).1
    · exact (Category.assoc _ _ _).trans ((congrArg (tot f ≫ ·) (hs y).1).trans
        (Category.comp_id _))
    · exact (Category.assoc _ _ _).trans ((congrArg (tot f ≫ ·) (hs y).2).trans
        (hε.trans (hs x).2.symm))
  obtain ⟨m, hmb, hms⟩ := hm.exists
  refine ⟨m, ?_, (hr x).unique ?_ (rr x)⟩
  · have uniq : ∃! k : D x ⟶ y,
        k.base = (obj x).π ≫ f.base ∧ s x ≫ tot k = tot f :=
      quotientSlice_existsUnique_arrow_of_section (D x) y (s x) (hs x).1 _ _
        hπ (hε.trans (hs x).2.symm)
    apply uniq.unique
    · constructor
      · change m.base ≫ (p y).base = _
        rw [hmb, (pp y).1, hπ]
      · rw [comp, ← Category.assoc, hms, Category.assoc, (pp y).2, Category.comp_id]
    · constructor
      · change (p x).base ≫ f.base = _
        rw [(pp x).1]
      · rw [comp, ← Category.assoc, (pp x).2, Category.id_comp]
  · constructor
    · change m.base ≫ (r y).base = _
      rw [hmb, (rr y).1, hε]
    · rw [comp, ← Category.assoc, hms, Category.assoc, (rr y).2, ← Category.assoc, hε]

end HodgeAtoms.Stack
