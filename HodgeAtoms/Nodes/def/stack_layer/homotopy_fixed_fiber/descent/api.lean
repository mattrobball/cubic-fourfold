module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_evaluation_faithful
public import HodgeAtoms.Nodes.«def».stack_layer.point_evaluation_descent
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import HodgeAtoms.Nodes.«def».stack_layer.delooped_section_factorization
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp.api
import TauCeti.CategoryTheory.EqToHom
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical_fill

public section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory

universe u v w z r w'

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
  (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))

/-- A vertical arrow of a Grothendieck construction with groupoid fibres is an isomorphism. -/
private theorem grothIsIsoOfVerticalAux {B : Type*} [Category B]
    {P : LocallyDiscrete B ⥤ᵖ Cat.{w, z}} [∀ b, IsGroupoid (P.obj b)]
    {a b : Pseudofunctor.Grothendieck P} (f : a ⟶ b)
    (h : a.base = b.base) (hf : f.base = eqToHom h) : IsIso f := by
  obtain ⟨v, ⟨hv, hfv⟩, -⟩ := Stack.groth_existsUnique_vertical f (𝟙 a) h.symm
    (by rw [hf]; exact eqToHom_trans _ _)
  refine ⟨v, hfv, groth_cancel f _ _ ?_ ?_⟩
  · exact (congrArg₂ (· ≫ ·) hv hf).trans (eqToHom_trans _ _)
  · rw [← Category.assoc, hfv, Category.id_comp, Category.comp_id]

/-- The category of coherent fixed objects over `U` is a groupoid when the underlying
pseudofunctor has groupoid fibres: a vertical transformation has invertible components. -/
@[blueprint "HodgeAtoms.isGroupoid_homotopyFixedFiber"]
theorem isGroupoid_homotopyFixedFiber
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) (U : C) :
    IsGroupoid (HomotopyFixedFiber ρ A U) := by
  haveI : ∀ b, IsGroupoid (A.action.obj b) :=
    fun ⟨b⟩ => action_fiber_isGroupoid A hF b
  refine ⟨fun {x y} α => ?_⟩
  let p := (Functor.whiskeringRight (FixedLabels H U) _ _).obj
    (Pseudofunctor.Grothendieck.forget A.action)
  haveI : p.IsHomLift (𝟙 (fixedLabelsToAction ρ U)) α.1 := α.2
  have happ : ∀ X : FixedLabels H U, IsIso (α.1.app X) := by
    intro X
    have hdom : (x.val.obj X).base = (fixedLabelsToAction ρ U).obj X :=
      congrArg (fun t => t.obj X) (IsHomLift.domain_eq p (𝟙 (fixedLabelsToAction ρ U)) α.1)
    have hcod : (y.val.obj X).base = (fixedLabelsToAction ρ U).obj X :=
      congrArg (fun t => t.obj X) (IsHomLift.codomain_eq p (𝟙 (fixedLabelsToAction ρ U)) α.1)
    have hfac : (α.1.app X).base = eqToHom hdom ≫ eqToHom hcod.symm := by
      have h := congrArg (fun t => NatTrans.app t X)
        (IsHomLift.fac' p (𝟙 (fixedLabelsToAction ρ U)) α.1)
      simp only [CategoryTheory.NatTrans.comp_app, CategoryTheory.NatTrans.id_app,
        Category.comp_id, Category.id_comp, eqToHom_app] at h
      exact h
    have hbase : (α.1.app X).base = eqToHom (hdom.trans hcod.symm) :=
      hfac.trans (eqToHom_trans hdom hcod.symm)
    exact grothIsIsoOfVerticalAux (α.1.app X) _ hbase
  haveI : ∀ X : FixedLabels H U, IsIso (α.1.app X) := happ
  haveI : IsIso α.1 := ⟨⟨(NatIso.ofComponents (fun X => asIso (α.1.app X))
    (fun {X Y} f => by rw [asIso_hom, asIso_hom]; exact α.1.naturality f)).inv, by
      apply NatTrans.ext
      funext X
      simp only [NatTrans.comp_app, NatTrans.id_app, NatIso.ofComponents_inv_app, asIso_inv]
      exact IsIso.hom_inv_id _, by
      apply NatTrans.ext
      funext X
      simp only [NatTrans.comp_app, NatTrans.id_app, NatIso.ofComponents_inv_app, asIso_inv]
      exact IsIso.inv_hom_id _⟩⟩
  refine ⟨⟨⟨inv α.1, ?_⟩, ?_, ?_⟩⟩
  · refine IsHomLift.of_fac' p (𝟙 (fixedLabelsToAction ρ U)) (inv α.1)
      (IsHomLift.codomain_eq p (𝟙 (fixedLabelsToAction ρ U)) α.1)
      (IsHomLift.domain_eq p (𝟙 (fixedLabelsToAction ρ U)) α.1) ?_
    rw [Functor.map_inv]
    apply IsIso.inv_eq_of_hom_inv_id
    rw [IsHomLift.fac' p (𝟙 (fixedLabelsToAction ρ U)) α.1]
    simp only [Category.assoc, eqToHom_trans, Category.comp_id, Category.id_comp]
    rfl
  · apply Functor.Fiber.hom_ext
    show α.1 ≫ inv α.1 = 𝟙 _
    exact IsIso.hom_inv_id _
  · apply Functor.Fiber.hom_ext
    show inv α.1 ≫ α.1 = 𝟙 _
    exact IsIso.inv_hom_id _

/-- Restriction of coherent fixed objects is a strict diagram of categories. -/
noncomputable def fixedStrictFunctor (ρ : H ⟶ G) (A : CoherentGroupPresheafAction G F) :
    Cᵒᵖ ⥤ Cat where
  obj U := HomotopyFixedFiber ρ A U.unop
  map φ := (HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp _) A φ.unop).toCatHom
  map_id U := congrArg Functor.toCatHom (HomotopyFixedFiber.restrict_id ρ A U.unop)
  map_comp φ ψ :=
    congrArg Functor.toCatHom
      (HomotopyFixedFiber.restrict_comp ρ (𝟙 H) ρ (Category.id_comp _) (𝟙 H) ρ
        (Category.id_comp _) A φ.unop ψ.unop).symm

/-- The strict pseudofunctor of coherent fixed categories for `ρ`. -/
noncomputable def fixedPseudofunctor (ρ : H ⟶ G) (A : CoherentGroupPresheafAction G F) :
    LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat :=
  Stack.strictPseudofunctor (fixedStrictFunctor ρ A)

/-- The objects of the strict fixed diagram are the coherent fixed categories. -/
theorem fixedStrictFunctor_obj (U : C) :
    (fixedStrictFunctor ρ A).obj (op U) = HomotopyFixedFiber ρ A U := by
  rfl

/-- The objects of the strict fixed pseudofunctor are the coherent fixed categories. -/
theorem fixedPseudofunctor_obj (U : C) :
    (fixedPseudofunctor ρ A).obj ⟨op U⟩ = HomotopyFixedFiber ρ A U := by
  rfl

/-- The arrows of the strict fixed diagram are restriction of coherent fixed objects. -/
theorem fixedStrictFunctor_map_heq {V U : C} (φ : op U ⟶ op V) :
    HEq ((fixedStrictFunctor ρ A).map φ).toFunctor
      (HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp _) A φ.unop) := by
  exact HEq.rfl

/-- The strict fixed pseudofunctor is the strictification of the strict fixed diagram. -/
theorem fixedPseudofunctor_eq :
    fixedPseudofunctor ρ A = Stack.strictPseudofunctor (fixedStrictFunctor ρ A) := by
  rfl

/-- Each coherent fixed category is locally small when the total action category is. -/
theorem locallySmall_fixedPseudofunctor_obj [LocallySmall.{w'} A.action.Grothendieck]
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) (U : C) :
    LocallySmall.{w'} ↑((fixedPseudofunctor ρ A).obj ⟨op U⟩) := by
  rw [fixedPseudofunctor_obj]
  exact @locallySmall_of_faithful _ _ _ _ (HomotopyFixedFiber.evaluate ρ A U)
    (homotopyFixedFiber_evaluate_faithful ρ A hF U) _

/-- The fibres of the strict fixed pseudofunctor are groupoids. -/
theorem isGroupoid_fixedPseudofunctor_obj
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) (U : C) :
    IsGroupoid ↑((fixedPseudofunctor ρ A).obj ⟨op U⟩) := by
  rw [fixedPseudofunctor_obj]
  exact isGroupoid_homotopyFixedFiber ρ A hF U

/-- The points of a test object over the labelled site of `H`: an object over `U` is an
arrow from its underlying test object to `U`, restricted along label arrows. -/
noncomputable abbrev fixedLabelPoints (U : C) :
    Grothendieck (deloopedPresheaf H) ⥤ Type v where
  obj c := c.base.unop ⟶ U
  map := fun {c c'} β => ↾fun (f : c.base.unop ⟶ U) => β.base.unop ≫ f
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro f
    show Quiver.Hom.unop (Grothendieck.Hom.base (𝟙 c)) ≫ f = f
    simp only [Grothendieck.id_base, unop_id, Category.id_comp]
  map_comp β β' := by
    apply ConcreteCategory.hom_ext
    intro f
    show Quiver.Hom.unop (Grothendieck.Hom.base (β ≫ β')) ≫ f = β'.base.unop ≫ (β.base.unop ≫ f)
    simp only [Grothendieck.comp_base, unop_comp, Category.assoc]

/-- The label category of a test object, seen through its underlying `H`-label. -/
noncomputable abbrev fixedLabelsPre (U : C) :
    FixedLabels H U ⥤ Grothendieck (deloopedPresheaf H) :=
  Grothendieck.pre (deloopedPresheaf H) (Over.forget U).op

/-- The map on labelled sites induced by a homomorphism of group presheaves. -/
noncomputable abbrev fixedActionMap :
    Grothendieck (deloopedPresheaf H) ⥤ Grothendieck (deloopedPresheaf G) :=
  Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))

/-- The coherent action precomposed with the map on labelled sites induced by `ρ`. -/
noncomputable def fixedActionPseudofunctor :
    LocallyDiscrete (Grothendieck (deloopedPresheaf H)) ⥤ᵖ Cat :=
  (fixedActionMap ρ).toPseudofunctor.comp A.action

/-- Labelled points over `U` are the fixed labels over `U`. -/
noncomputable def fixedLabelsIso (U : C) :
    Stack.PointLabels (fixedLabelPoints (H := H) U) ⥤ FixedLabels H U where
  obj p := ⟨op (Over.mk p.fiber.down.as), p.base.fiber⟩
  map {p p'} θ := ⟨(Over.homMk θ.base.base.unop
      (by exact Stack.PointLabels.map_eq θ)).op, θ.base.fiber⟩
  map_id p := by
    refine Grothendieck.ext _ _ ?_ ?_
    · simp only [Grothendieck.id_base]
      congr 1
    · simp
  map_comp {p p' p''} θ θ' := by
    refine Grothendieck.ext _ _ ?_ ?_
    · simp only [Grothendieck.comp_base, op_comp]
      congr 1
    · simp [Grothendieck.comp_fiber, Functor.op_map, Over.forget_map, Over.homMk_left]

noncomputable def fixedLabelsIsoInv (U : C) :
    FixedLabels H U ⥤ Stack.PointLabels (fixedLabelPoints (H := H) U) where
  obj ℓ := Stack.PointLabels.mk ⟨op ℓ.base.unop.left, ℓ.fiber⟩ ℓ.base.unop.hom
  map {ℓ ℓ'} θ := ⟨⟨op θ.base.unop.left, θ.fiber⟩, Discrete.eqToHom θ.base.unop.w⟩
  map_id ℓ := by
    apply Stack.PointLabels.hom_ext
    refine Grothendieck.ext _ _ ?_ ?_
    · simp only [Grothendieck.id_base, unop_id, Over.id_left]
      rfl
    · simp only [Grothendieck.id_fiber, Grothendieck.id_base, Functor.comp_map,
        Functor.op_map, Over.forget_map, unop_id, Over.id_left, Category.comp_id, eqToHom_trans]
  map_comp {ℓ ℓ' ℓ''} θ θ' := by
    apply Stack.PointLabels.hom_ext
    refine Grothendieck.ext _ _ ?_ ?_
    · simp only [Grothendieck.comp_base, unop_comp, Over.comp_left, op_comp]
      rfl
    · simp only [Grothendieck.comp_fiber, Functor.comp_map, Functor.op_map,
        Over.forget_map, eqToHom_trans, eqToHom_trans_assoc, Category.assoc]
      rfl

/-- The inverse identification followed by the identification is the identity on fixed labels. -/
theorem fixedLabelsIsoInv_comp_iso (U : C) :
    fixedLabelsIsoInv U ⋙ fixedLabelsIso U = 𝟭 (FixedLabels H U) := by
  refine CategoryTheory.Functor.hext (fun ℓ => rfl) ?_
  intro ℓ ℓ' θ
  refine heq_of_eq ?_
  simp only [Functor.comp_map, Functor.id_map]
  refine Grothendieck.ext _ _ ?_ ?_
  · simp only [fixedLabelsIsoInv, fixedLabelsIso, Stack.PointLabels.homMk_base,
      Quiver.Hom.op_unop, Over.homMk_left]
    congr 1
  · simp only [fixedLabelsIsoInv, fixedLabelsIso, Stack.PointLabels.homMk_base]
    exact Category.id_comp θ.fiber

/-- The identification followed by its inverse is the identity on labelled points. -/
theorem fixedLabelsIso_comp_isoInv (U : C) :
    fixedLabelsIso U ⋙ fixedLabelsIsoInv U = 𝟭 (Stack.PointLabels (fixedLabelPoints (H := H) U)) := by
  refine CategoryTheory.Functor.hext (fun p => rfl) ?_
  intro p p' θ
  refine heq_of_eq ?_
  simp only [Functor.comp_map, Functor.id_map]
  refine Stack.PointLabels.hom_ext _ _ ?_
  simp only [fixedLabelsIso, fixedLabelsIsoInv, Stack.PointLabels.homMk_base, Over.homMk_left,
    Quiver.Hom.op_unop]
  rfl

/-- The functorial family of points of test objects over the labelled site of `H`. -/
noncomputable abbrev fixedLabelPointsFunctor :
    C ⥤ Grothendieck (deloopedPresheaf H) ⥤ Type v where
  obj U := fixedLabelPoints (H := H) U
  map := fun {X Y : C} (m : X ⟶ Y) =>
    { app := fun {c} => ↾fun (f : c.base.unop ⟶ X) => f ≫ m
      naturality := by
        intro c c' β
        apply ConcreteCategory.hom_ext
        intro f
        show (β.base.unop ≫ f) ≫ m = β.base.unop ≫ (f ≫ m)
        rw [Category.assoc] }
  map_id U := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro f
    show f ≫ 𝟙 U = f
    rw [Category.comp_id]
  map_comp m n := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro f
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    show f ≫ (m ≫ n) = (f ≫ m) ≫ n
    rw [Category.assoc]

/-- Two points of test objects with one image come from a common point, which separates arrows. -/
theorem jointPoints_fixedLabelPoints :
    Stack.JointPoints (fixedLabelPointsFunctor (H := H)) := by
  rw [Stack.jointPoints_iff]
  intro Y Y' Z a a' c x x' h
  refine ⟨c.base.unop, x, x', 𝟙 _, ?_, ?_, ?_, ?_⟩
  · exact h
  · exact Category.id_comp x
  · exact Category.id_comp x'
  · intro W W' g k k' hg hk
    simpa using hk

/-- The point sieve of a covering family over a test object is covering. -/
theorem pointSieve_mem_fixed {J : GrothendieckTopology C} {U : C} {I : Type*} {y : I → C}
    (f : ∀ i, y i ⟶ U) (hf : Sieve.ofArrows _ f ∈ J U) (V : C)
    (q : ((fixedLabelPointsFunctor (H := H)).obj U).obj
      ((H.singleObjSection.toFunctor).obj (op V))) :
    Stack.pointSieve (fixedLabelPointsFunctor (H := H)) f H.singleObjSection.toFunctor q ∈ J V := by
  refine J.superset_covering ?_ (J.pullback_stable (show V ⟶ U from q) hf)
  intro Z z hz
  obtain ⟨W, b, _, ⟨i⟩, e⟩ := hz
  refine (Stack.pointSieve_apply _ _ _ _).2 ⟨i, b, ?_⟩
  exact e



/-- An arrow in the total category of a precomposed pseudofunctor is determined by its base
arrow and its image under the precomposition functor. -/
private theorem existsUnique_grothHom_precomp {D Cc : Type*} [Category D] [Category Cc]
    {K : D ⥤ Cc} {P : LocallyDiscrete Cc ⥤ᵖ Cat.{w, z}}
    {x y : (K.toPseudofunctor.comp P).Grothendieck} {a b : P.Grothendieck}
    (ha : (Stack.grothendieckPrecomp K P).obj x = a)
    (hb : (Stack.grothendieckPrecomp K P).obj y = b) (f : a ⟶ b) (β : x.base ⟶ y.base)
    (hβ : f.base = eqToHom (congrArg (fun z : P.Grothendieck => z.base) ha).symm ≫ K.map β ≫
      eqToHom (congrArg (fun z : P.Grothendieck => z.base) hb)) :
    ∃! g : x ⟶ y, g.base = β ∧
      (Stack.grothendieckPrecomp K P).map g = eqToHom ha ≫ f ≫ eqToHom hb.symm := by
  cases ha
  cases hb
  rcases x with ⟨xb, xf⟩
  rcases y with ⟨yb, yf⟩
  rcases f with ⟨fb, ff⟩
  simp at hβ
  subst hβ
  refine ⟨⟨β, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · show (P.map (K.map β).toLoc).toFunctor.obj xf ⟶ yf
    exact ff
  · simp only [Stack.grothendieckPrecomp_map, eqToHom_refl, Category.id_comp, Category.comp_id] <;> rfl
  · rintro g ⟨hgbase, hgmap⟩
    apply Pseudofunctor.Grothendieck.Hom.ext _ _ hgbase
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hgmap
    have hf := Pseudofunctor.Grothendieck.Hom.congr hgmap
    simp only [Stack.grothendieckPrecomp_map] at hf
    show eqToHom (hgbase ▸ rfl) ≫ g.fiber = ff
    rw [hf]
    show (eqToHom (hgbase ▸ rfl) :
        (P.map (K.map β).toLoc).toFunctor.obj xf ⟶
          (P.map (K.map g.base).toLoc).toFunctor.obj xf) ≫
      (eqToHom (congrArg (fun t => (P.map t.base.toLoc).toFunctor.obj xf) hgmap) :
        (P.map (K.map g.base).toLoc).toFunctor.obj xf ⟶
          (P.map (K.map β).toLoc).toFunctor.obj xf) ≫ ff = ff
    rw [← Category.assoc]
    exact (congrArg (· ≫ ff) (eqToHom_trans _ _)).trans (TauCeti.eqToHom_self_comp _ ff)

/-- The point of the precomposed action attached to a coherent fixed object and a labelled
point: the fibre is transported along the fixed-object property. -/
private noncomputable def fixedEvalObj (U : C) (x : HomotopyFixedFiber ρ A U)
    (p : Stack.PointLabels (fixedLabelPoints (H := H) U)) :
    (fixedActionPseudofunctor ρ A).Grothendieck :=
  ⟨(fixedLabelsPre U).obj ((fixedLabelsIso U).obj p),
    cast (congrArg (fun Z : Cat.{w, z} => (Z : Type _))
      ((congrArg (fun b : Grothendieck (deloopedPresheaf G) => A.action.obj ⟨b⟩)
        (congrArg (fun t => t.obj ((fixedLabelsIso U).obj p)) x.property)).trans
        (by rfl : A.action.obj ⟨(fixedLabelsToAction ρ U).obj ((fixedLabelsIso U).obj p)⟩ =
          (fixedActionPseudofunctor ρ A).obj
            ⟨(fixedLabelsPre U).obj ((fixedLabelsIso U).obj p)⟩)))
      ((x.val.obj ((fixedLabelsIso U).obj p)).fiber)⟩

/-- Precomposition sends the point of a coherent fixed object to its value in the action
category. -/
private theorem fixedEvalObj_precomp (U : C) (x : HomotopyFixedFiber ρ A U)
    (p : Stack.PointLabels (fixedLabelPoints (H := H) U)) :
    (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).obj (fixedEvalObj ρ A U x p) =
      x.val.obj ((fixedLabelsIso U).obj p) := by
  refine Pseudofunctor.Grothendieck.ext ?_ ?_
  · exact (Functor.congr_obj x.property ((fixedLabelsIso U).obj p)).symm
  · exact cast_heq _ _

/-- The base of the point attached to a labelled point is the base of the labelled point. -/
private theorem fixedLabelsPre_obj_iso_obj (U : C)
    (p : Stack.PointLabels (fixedLabelPoints (H := H) U)) :
    (fixedLabelsPre U).obj ((fixedLabelsIso U).obj p) = p.base :=
  rfl

/-- Restricting the map on fixed labels along the forgetful functor recovers the arrow of
labelled points. -/
private theorem fixedLabelsPre_map_iso_map (U : C)
    {p p' : Stack.PointLabels (fixedLabelPoints (H := H) U)} (θ : p ⟶ p') :
    (fixedLabelsPre U).map ((fixedLabelsIso U).map θ) = θ.base :=
  rfl


/-- The base of the value of a coherent fixed object at a labelled point arrow, transported
along the fixed-object property, is the precomposed label map. -/
private theorem fixedEvalMap_hβ (U : C) (x : HomotopyFixedFiber ρ A U)
    {p p' : Stack.PointLabels (fixedLabelPoints (H := H) U)} (θ : p ⟶ p') :
    (x.val.map ((fixedLabelsIso U).map θ)).base =
      eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x p)).symm ≫
        (fixedActionMap ρ).map ((fixedLabelsPre U).map ((fixedLabelsIso U).map θ)) ≫
        eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x p')) := by
  have h1 := Functor.congr_hom x.property ((fixedLabelsIso U).map θ)
  have h2 : (fixedLabelsToAction ρ U).map ((fixedLabelsIso U).map θ) =
      (fixedActionMap ρ).map ((fixedLabelsPre U).map ((fixedLabelsIso U).map θ)) := rfl
  refine h1.trans ?_
  rw [h2]
  rfl

/-- An arrow between points attached to coherent fixed objects is determined by its base
arrow and its image in the action category. -/
private theorem fixedEvalHom_exists (U : C)
    {p p' : Stack.PointLabels (fixedLabelPoints (H := H) U)}
    (x x' : HomotopyFixedFiber ρ A U)
    (f : x.val.obj ((fixedLabelsIso U).obj p) ⟶ x'.val.obj ((fixedLabelsIso U).obj p'))
    (β : (fixedEvalObj ρ A U x p).base ⟶ (fixedEvalObj ρ A U x' p').base)
    (hβ : f.base =
      eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x p)).symm ≫
        (fixedActionMap ρ).map β ≫
        eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x' p'))) :
    ∃! g : fixedEvalObj ρ A U x p ⟶ fixedEvalObj ρ A U x' p', g.base = β ∧
      (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map g =
        eqToHom (fixedEvalObj_precomp ρ A U x p) ≫ f ≫
          eqToHom (fixedEvalObj_precomp ρ A U x' p').symm :=
  existsUnique_grothHom_precomp (fixedEvalObj_precomp ρ A U x p)
    (fixedEvalObj_precomp ρ A U x' p') f β hβ

/-- The arrow between points attached to one coherent fixed object: existence and uniqueness. -/
private theorem fixedEvalMap_exists (U : C) (x : HomotopyFixedFiber ρ A U)
    {p p' : Stack.PointLabels (fixedLabelPoints (H := H) U)} (θ : p ⟶ p') :
    ∃! g : fixedEvalObj ρ A U x p ⟶ fixedEvalObj ρ A U x p',
      g.base = (fixedLabelsPre U).map ((fixedLabelsIso U).map θ) ∧
      (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map g =
        eqToHom (fixedEvalObj_precomp ρ A U x p) ≫ x.val.map ((fixedLabelsIso U).map θ) ≫
          eqToHom (fixedEvalObj_precomp ρ A U x p').symm :=
  fixedEvalHom_exists ρ A U x x _ _ (fixedEvalMap_hβ ρ A U x θ)

/-- The arrow between points attached to one coherent fixed object. -/
private noncomputable def fixedEvalMap (U : C) (x : HomotopyFixedFiber ρ A U)
    {p p' : Stack.PointLabels (fixedLabelPoints (H := H) U)} (θ : p ⟶ p') :
    fixedEvalObj ρ A U x p ⟶ fixedEvalObj ρ A U x p' :=
  Classical.choose (fixedEvalMap_exists ρ A U x θ)

/-- The base of the arrow between points attached to one coherent fixed object is
(fixedLabelsPre U).map ((fixedLabelsIso U).map θ). -/
private theorem fixedEvalMap_base (U : C) (x : HomotopyFixedFiber ρ A U)
    {p p' : Stack.PointLabels (fixedLabelPoints (H := H) U)} (θ : p ⟶ p') :
    (fixedEvalMap ρ A U x θ).base =
      (fixedLabelsPre U).map ((fixedLabelsIso U).map θ) :=
  (Classical.choose_spec (fixedEvalMap_exists ρ A U x θ)).1.1

/-- The image of the arrow between points attached to one coherent fixed object in the action
category is eqToHom (fixedEvalObj_precomp ρ A U x p) ≫
x.val.map ((fixedLabelsIso U).map θ) ≫ eqToHom (fixedEvalObj_precomp ρ A U x p').symm. -/
private theorem fixedEvalMap_precomp (U : C) (x : HomotopyFixedFiber ρ A U)
    {p p' : Stack.PointLabels (fixedLabelPoints (H := H) U)} (θ : p ⟶ p') :
    (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map (fixedEvalMap ρ A U x θ) =
      eqToHom (fixedEvalObj_precomp ρ A U x p) ≫ x.val.map ((fixedLabelsIso U).map θ) ≫
        eqToHom (fixedEvalObj_precomp ρ A U x p').symm :=
  (Classical.choose_spec (fixedEvalMap_exists ρ A U x θ)).1.2

/-- The base of the component of a morphism of coherent fixed objects at a labelled point,
transported along the fixed-object properties, is the identity. -/
private theorem fixedEvalAppMap_hβ (U : C) {x x' : HomotopyFixedFiber ρ A U}
    (φ : x ⟶ x') (p : Stack.PointLabels (fixedLabelPoints (H := H) U)) :
    (φ.1.app ((fixedLabelsIso U).obj p)).base =
      eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x p)).symm ≫
        (fixedActionMap ρ).map (𝟙 (fixedEvalObj ρ A U x p).base) ≫
        eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x' p)) := by
  let pf := (Functor.whiskeringRight (FixedLabels H U) _ _).obj
    (Pseudofunctor.Grothendieck.forget A.action)
  haveI : pf.IsHomLift (𝟙 (fixedLabelsToAction ρ U)) φ.1 := φ.2
  have h := congrArg (fun t => NatTrans.app t ((fixedLabelsIso U).obj p))
    (IsHomLift.fac' pf (𝟙 (fixedLabelsToAction ρ U)) φ.1)
  simp only [NatTrans.comp_app, NatTrans.id_app, Category.comp_id, Category.id_comp,
    eqToHom_app] at h
  refine h.trans ?_
  simp only [CategoryTheory.Functor.map_id, eqToHom_trans]
  exact (eqToHom_trans _ _).symm.trans
    ((congrArg (· ≫ eqToHom _) (Category.comp_id _).symm).trans (Category.assoc _ _ _))

/-- The component of a morphism of coherent fixed objects at a labelled point: existence and
uniqueness. -/
private theorem fixedEvalAppMap_exists (U : C) {x x' : HomotopyFixedFiber ρ A U}
    (φ : x ⟶ x') (p : Stack.PointLabels (fixedLabelPoints (H := H) U)) :
    ∃! g : fixedEvalObj ρ A U x p ⟶ fixedEvalObj ρ A U x' p,
      g.base = 𝟙 (fixedEvalObj ρ A U x p).base ∧
      (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map g =
        eqToHom (fixedEvalObj_precomp ρ A U x p) ≫ φ.1.app ((fixedLabelsIso U).obj p) ≫
          eqToHom (fixedEvalObj_precomp ρ A U x' p).symm :=
  fixedEvalHom_exists ρ A U x x' _ _ (fixedEvalAppMap_hβ ρ A U φ p)

/-- The component of a morphism of coherent fixed objects at a labelled point. -/
private noncomputable def fixedEvalAppMap (U : C) {x x' : HomotopyFixedFiber ρ A U}
    (φ : x ⟶ x') (p : Stack.PointLabels (fixedLabelPoints (H := H) U)) :
    fixedEvalObj ρ A U x p ⟶ fixedEvalObj ρ A U x' p :=
  Classical.choose (fixedEvalAppMap_exists ρ A U φ p)

/-- The base of the component of a morphism of coherent fixed objects at a labelled point
is the identity of the base of the point at the label, 𝟙 (fixedEvalObj ρ A U x p).base. -/
private theorem fixedEvalAppMap_base (U : C) {x x' : HomotopyFixedFiber ρ A U}
    (φ : x ⟶ x') (p : Stack.PointLabels (fixedLabelPoints (H := H) U)) :
    (fixedEvalAppMap ρ A U φ p).base = 𝟙 (fixedEvalObj ρ A U x p).base :=
  (Classical.choose_spec (fixedEvalAppMap_exists ρ A U φ p)).1.1

/-- The image of the component of a morphism of coherent fixed objects at a labelled point in
the action category is eqToHom (fixedEvalObj_precomp ρ A U x p) ≫
φ.1.app ((fixedLabelsIso U).obj p) ≫ eqToHom (fixedEvalObj_precomp ρ A U x' p).symm. -/
private theorem fixedEvalAppMap_precomp (U : C) {x x' : HomotopyFixedFiber ρ A U}
    (φ : x ⟶ x') (p : Stack.PointLabels (fixedLabelPoints (H := H) U)) :
    (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map (fixedEvalAppMap ρ A U φ p) =
      eqToHom (fixedEvalObj_precomp ρ A U x p) ≫ φ.1.app ((fixedLabelsIso U).obj p) ≫
        eqToHom (fixedEvalObj_precomp ρ A U x' p).symm :=
  (Classical.choose_spec (fixedEvalAppMap_exists ρ A U φ p)).1.2

/-- A coherent fixed object as a functor on its labelled points, with values in the
`ρ`-precomposed action. The fibre component is transported along the fixed-object property. -/
noncomputable def fixedEvalFunctor (U : C) :
    HomotopyFixedFiber ρ A U ⥤
      (Stack.PointLabels (fixedLabelPoints (H := H) U) ⥤
        (fixedActionPseudofunctor ρ A).Grothendieck) where
  obj x :=
    { obj := fun p => fixedEvalObj ρ A U x p
      map := fun {p p'} θ => fixedEvalMap ρ A U x θ
      map_id := by
        intro p
        refine (fixedEvalMap_exists ρ A U x (𝟙 p)).unique
          (Classical.choose_spec (fixedEvalMap_exists ρ A U x (𝟙 p))).1 ?_
        constructor
        · simp [fixedEvalObj]
        · exact (CategoryTheory.Functor.map_id _ _).trans (by
            simp only [CategoryTheory.Functor.map_id]
            exact (eqToHom_refl _ ((fixedEvalObj_precomp ρ A U x p).trans
                (fixedEvalObj_precomp ρ A U x p).symm)).symm.trans
              (by rw [Category.id_comp, eqToHom_trans]))
      map_comp := by
        intro p p' p'' θ θ'
        refine (fixedEvalMap_exists ρ A U x (θ ≫ θ')).unique
          (Classical.choose_spec (fixedEvalMap_exists ρ A U x (θ ≫ θ'))).1 ?_
        constructor
        · simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_base, fixedEvalMap_base]
          exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
            (congrArg (fixedLabelsPre U).map (CategoryTheory.Functor.map_comp _ _ _).symm)
        · calc (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                (fixedEvalMap ρ A U x θ ≫ fixedEvalMap ρ A U x θ')
              = (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                  (fixedEvalMap ρ A U x θ) ≫
                (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                  (fixedEvalMap ρ A U x θ') :=
                CategoryTheory.Functor.map_comp _ _ _
            _ = (eqToHom (fixedEvalObj_precomp ρ A U x p) ≫
                  x.val.map ((fixedLabelsIso U).map θ) ≫
                  eqToHom (fixedEvalObj_precomp ρ A U x p').symm) ≫
                (eqToHom (fixedEvalObj_precomp ρ A U x p') ≫
                  x.val.map ((fixedLabelsIso U).map θ') ≫
                  eqToHom (fixedEvalObj_precomp ρ A U x p'').symm) :=
                congrArg₂ (· ≫ ·) (fixedEvalMap_precomp ρ A U x θ)
                  (fixedEvalMap_precomp ρ A U x θ')
            _ = eqToHom (fixedEvalObj_precomp ρ A U x p) ≫
                  x.val.map ((fixedLabelsIso U).map (θ ≫ θ')) ≫
                  eqToHom (fixedEvalObj_precomp ρ A U x p'').symm := by
                simp [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
                  CategoryTheory.Functor.map_comp] }
  map := fun {x x'} φ =>
    { app := fun p => fixedEvalAppMap ρ A U φ p
      naturality := by
        intro p p' θ
        have hβ : (x.val.map ((fixedLabelsIso U).map θ) ≫
              φ.1.app ((fixedLabelsIso U).obj p')).base =
            eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x p)).symm ≫
              (fixedActionMap ρ).map ((fixedLabelsPre U).map ((fixedLabelsIso U).map θ)) ≫
              eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x' p')) := by
          rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base, fixedEvalMap_hβ,
            fixedEvalAppMap_hβ]
          show (eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x p)).symm ≫
                (fixedActionMap ρ).map ((fixedLabelsPre U).map ((fixedLabelsIso U).map θ)) ≫
                eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x p'))) ≫
              (eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x p')).symm ≫
                (fixedActionMap ρ).map (𝟙 (fixedEvalObj ρ A U x' p').base) ≫
                eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x' p'))) =
            eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x p)).symm ≫
              (fixedActionMap ρ).map ((fixedLabelsPre U).map ((fixedLabelsIso U).map θ)) ≫
              eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x' p'))
          simp only [fixedEvalObj, CategoryTheory.Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id]
          exact congrArg (fun t => eqToHom _ ≫
            (fixedActionMap ρ).map ((fixedLabelsPre U).map ((fixedLabelsIso U).map θ)) ≫ t)
            ((eqToHom_trans_assoc _ _ _).trans (by
              rw [eqToHom_refl, Category.id_comp]))
        refine (fixedEvalHom_exists ρ A U x x' _
          ((fixedLabelsPre U).map ((fixedLabelsIso U).map θ)) hβ).unique ?_ ?_
        · constructor
          · exact (Pseudofunctor.Grothendieck.categoryStruct_comp_base _ _).trans
              ((congrArg₂ (· ≫ ·) (fixedEvalMap_base ρ A U x θ)
                (fixedEvalAppMap_base ρ A U φ p')).trans (Category.comp_id _))
          · calc (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                  (fixedEvalMap ρ A U x θ ≫ fixedEvalAppMap ρ A U φ p')
                = (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                    (fixedEvalMap ρ A U x θ) ≫
                  (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                    (fixedEvalAppMap ρ A U φ p') :=
                  CategoryTheory.Functor.map_comp _ _ _
              _ = (eqToHom (fixedEvalObj_precomp ρ A U x p) ≫
                    x.val.map ((fixedLabelsIso U).map θ) ≫
                    eqToHom (fixedEvalObj_precomp ρ A U x p').symm) ≫
                  (eqToHom (fixedEvalObj_precomp ρ A U x p') ≫
                    φ.1.app ((fixedLabelsIso U).obj p') ≫
                    eqToHom (fixedEvalObj_precomp ρ A U x' p').symm) :=
                  congrArg₂ (· ≫ ·) (fixedEvalMap_precomp ρ A U x θ)
                    (fixedEvalAppMap_precomp ρ A U φ p')
              _ = eqToHom (fixedEvalObj_precomp ρ A U x p) ≫
                    (x.val.map ((fixedLabelsIso U).map θ) ≫
                      φ.1.app ((fixedLabelsIso U).obj p')) ≫
                    eqToHom (fixedEvalObj_precomp ρ A U x' p').symm := by
                  simp [Category.assoc, eqToHom_trans_assoc, eqToHom_refl]
        · constructor
          · exact (Pseudofunctor.Grothendieck.categoryStruct_comp_base _ _).trans
              ((congrArg₂ (· ≫ ·) (fixedEvalAppMap_base ρ A U φ p)
                (fixedEvalMap_base ρ A U x' θ)).trans (Category.id_comp _))
          · calc (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                  (fixedEvalAppMap ρ A U φ p ≫ fixedEvalMap ρ A U x' θ)
                = (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                    (fixedEvalAppMap ρ A U φ p) ≫
                  (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                    (fixedEvalMap ρ A U x' θ) :=
                  CategoryTheory.Functor.map_comp _ _ _
              _ = (eqToHom (fixedEvalObj_precomp ρ A U x p) ≫
                    φ.1.app ((fixedLabelsIso U).obj p) ≫
                    eqToHom (fixedEvalObj_precomp ρ A U x' p).symm) ≫
                  (eqToHom (fixedEvalObj_precomp ρ A U x' p) ≫
                    x'.val.map ((fixedLabelsIso U).map θ) ≫
                    eqToHom (fixedEvalObj_precomp ρ A U x' p').symm) :=
                  congrArg₂ (· ≫ ·) (fixedEvalAppMap_precomp ρ A U φ p)
                    (fixedEvalMap_precomp ρ A U x' θ)
              _ = eqToHom (fixedEvalObj_precomp ρ A U x p) ≫
                    (φ.1.app ((fixedLabelsIso U).obj p) ≫
                      x'.val.map ((fixedLabelsIso U).map θ)) ≫
                    eqToHom (fixedEvalObj_precomp ρ A U x' p').symm := by
                  simp [Category.assoc, eqToHom_trans_assoc, eqToHom_refl]
              _ = eqToHom (fixedEvalObj_precomp ρ A U x p) ≫
                    (x.val.map ((fixedLabelsIso U).map θ) ≫
                      φ.1.app ((fixedLabelsIso U).obj p')) ≫
                    eqToHom (fixedEvalObj_precomp ρ A U x' p').symm :=
                  congrArg (fun t => eqToHom (fixedEvalObj_precomp ρ A U x p) ≫ t ≫
                    eqToHom (fixedEvalObj_precomp ρ A U x' p').symm)
                    (φ.1.naturality ((fixedLabelsIso U).map θ)).symm }
  map_id := by
    intro x
    apply CategoryTheory.NatTrans.ext
    funext p
    show fixedEvalAppMap ρ A U (𝟙 x) p = 𝟙 (fixedEvalObj ρ A U x p)
    have hβ := fixedEvalAppMap_hβ ρ A U (𝟙 x) p
    refine (fixedEvalHom_exists ρ A U x x _ (𝟙 (fixedEvalObj ρ A U x p).base) hβ).unique ?_ ?_
    · exact (Classical.choose_spec (fixedEvalAppMap_exists ρ A U (𝟙 x) p)).1
    · constructor
      · simp
      · exact (CategoryTheory.Functor.map_id _ _).trans (by
          show 𝟙 ((Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).obj
              (fixedEvalObj ρ A U x p)) =
            eqToHom (fixedEvalObj_precomp ρ A U x p) ≫
              𝟙 (x.val.obj ((fixedLabelsIso U).obj p)) ≫
              eqToHom (fixedEvalObj_precomp ρ A U x p).symm
          exact (eqToHom_refl _ ((fixedEvalObj_precomp ρ A U x p).trans
              (fixedEvalObj_precomp ρ A U x p).symm)).symm.trans
            (by rw [Category.id_comp, eqToHom_trans]))
  map_comp := by
    intro x x' x'' φ ψ
    apply CategoryTheory.NatTrans.ext
    funext p
    show fixedEvalAppMap ρ A U (φ ≫ ψ) p =
      fixedEvalAppMap ρ A U φ p ≫ fixedEvalAppMap ρ A U ψ p
    have hβ : (φ.1.app ((fixedLabelsIso U).obj p) ≫
          ψ.1.app ((fixedLabelsIso U).obj p)).base =
        eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x p)).symm ≫
          (fixedActionMap ρ).map (𝟙 (fixedEvalObj ρ A U x p).base) ≫
          eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x'' p)) := by
      rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base, fixedEvalAppMap_hβ,
        fixedEvalAppMap_hβ]
      show (eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x p)).symm ≫
            (fixedActionMap ρ).map (𝟙 (fixedEvalObj ρ A U x p).base) ≫
            eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x' p))) ≫
          (eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x' p)).symm ≫
            (fixedActionMap ρ).map (𝟙 (fixedEvalObj ρ A U x' p).base) ≫
            eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x'' p))) =
        eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x p)).symm ≫
          (fixedActionMap ρ).map (𝟙 (fixedEvalObj ρ A U x p).base) ≫
          eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A U x'' p))
      simp only [fixedEvalObj, CategoryTheory.Category.assoc, CategoryTheory.Functor.map_id,
        Category.comp_id, Category.id_comp]
      exact congrArg (fun t => eqToHom _ ≫ t)
        ((eqToHom_trans_assoc _ _ _).trans (by
          rw [eqToHom_refl, Category.id_comp]))
    have hcomp : (φ ≫ ψ).1.app ((fixedLabelsIso U).obj p) =
        φ.1.app ((fixedLabelsIso U).obj p) ≫ ψ.1.app ((fixedLabelsIso U).obj p) := rfl
    refine (fixedEvalHom_exists ρ A U x x'' _ (𝟙 (fixedEvalObj ρ A U x p).base) hβ).unique ?_ ?_
    · exact ⟨(Classical.choose_spec (fixedEvalAppMap_exists ρ A U (φ ≫ ψ) p)).1.1,
        (fixedEvalAppMap_precomp ρ A U (φ ≫ ψ) p).trans
          (congrArg (fun t => eqToHom (fixedEvalObj_precomp ρ A U x p) ≫ t ≫
            eqToHom (fixedEvalObj_precomp ρ A U x'' p).symm) hcomp)⟩
    · constructor
      · exact (Pseudofunctor.Grothendieck.categoryStruct_comp_base _ _).trans
          ((congrArg₂ (· ≫ ·) (fixedEvalAppMap_base ρ A U φ p)
            (fixedEvalAppMap_base ρ A U ψ p)).trans (Category.comp_id _))
      · calc (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
              (fixedEvalAppMap ρ A U φ p ≫ fixedEvalAppMap ρ A U ψ p)
            = (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                (fixedEvalAppMap ρ A U φ p) ≫
              (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                (fixedEvalAppMap ρ A U ψ p) :=
              CategoryTheory.Functor.map_comp _ _ _
          _ = (eqToHom (fixedEvalObj_precomp ρ A U x p) ≫
                φ.1.app ((fixedLabelsIso U).obj p) ≫
                eqToHom (fixedEvalObj_precomp ρ A U x' p).symm) ≫
              (eqToHom (fixedEvalObj_precomp ρ A U x' p) ≫
                ψ.1.app ((fixedLabelsIso U).obj p) ≫
                eqToHom (fixedEvalObj_precomp ρ A U x'' p).symm) :=
              congrArg₂ (· ≫ ·) (fixedEvalAppMap_precomp ρ A U φ p)
                (fixedEvalAppMap_precomp ρ A U ψ p)
          _ = eqToHom (fixedEvalObj_precomp ρ A U x p) ≫
                (φ.1.app ((fixedLabelsIso U).obj p) ≫
                  ψ.1.app ((fixedLabelsIso U).obj p)) ≫
                eqToHom (fixedEvalObj_precomp ρ A U x'' p).symm := by
              simp [Category.assoc, eqToHom_trans_assoc, eqToHom_refl]


/-- The base of an identity transport in a Grothendieck construction is the identity
transport of the base equality. -/
private lemma groth_eqToHom_base {B : Type*} [Category B] {P : LocallyDiscrete B ⥤ᵖ Cat.{w, z}}
    {a b : P.Grothendieck} (h : a = b) :
    (eqToHom h).base = eqToHom (congrArg (fun z => z.base) h) := by
  subst h
  simp [eqToHom_refl]

/-- An arrow lying over an identity has base the composite identity transport. -/
private lemma base_eq_of_lies_id {B : Type*} [Category B] {P : LocallyDiscrete B ⥤ᵖ Cat.{w, z}}
    {x y : P.Grothendieck} {c : B} (hx : x.base = c) (hy : y.base = c) (f : x ⟶ y)
    (h : Stack.SieveDescent.Lies f hx hy (𝟙 c)) :
    f.base = eqToHom hx ≫ eqToHom hy.symm := by
  have h' : f.base ≫ eqToHom hy = eqToHom hx ≫ 𝟙 c := Stack.SieveDescent.lies_iff.mp h
  calc f.base = f.base ≫ eqToHom hy ≫ eqToHom hy.symm := by
        rw [eqToHom_trans, eqToHom_refl, Category.comp_id]
    _ = eqToHom hx ≫ eqToHom hy.symm := by
        rw [← Category.assoc, h', Category.comp_id]

/-- Equal objects of a Grothendieck construction have heterogeneously equal fibres. -/
private lemma groth_fiber_heq_of_eq {B : Type*} [Category B] {P : LocallyDiscrete B ⥤ᵖ Cat.{w, z}}
    {a b : P.Grothendieck} (h : a = b) : HEq a.fiber b.fiber := by
  subst h
  exact HEq.rfl

/-- Change of labels sends the label of a point to the label of its restriction. -/
private theorem changeFixedLabels_obj_iso_mk {Y' Y : C} (m : Y' ⟶ Y)
    {c : Grothendieck (deloopedPresheaf H)} {q : c.base.unop ⟶ Y'} {q' : c.base.unop ⟶ Y}
    (h : q ≫ m = q') :
    (changeFixedLabels (𝟙 H) m).obj ((fixedLabelsIso Y').obj (Stack.PointLabels.mk c q)) =
      (fixedLabelsIso Y).obj (Stack.PointLabels.mk c q') := by
  show (⟨op ((Over.map m).obj (Over.mk q)), c.fiber⟩ : FixedLabels H Y) =
    ⟨op (Over.mk q'), c.fiber⟩
  congr 1
  exact congrArg Opposite.op (congrArg Over.mk h)

/-- An arrow of a plain Grothendieck construction is heterogeneously determined by its base
and fibre components over equal end objects. -/
private lemma groth_hom_heq {Cc : Type*} [Category Cc] {Ff : Cc ⥤ Cat.{w, z}}
    {X Y X' Y' : Grothendieck Ff} (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : HEq f.base g.base) (hg : HEq f.fiber g.fiber) :
    HEq f g := by
  subst hX
  subst hY
  rcases f with ⟨fb, ff⟩
  rcases g with ⟨gb, gf⟩
  subst hf
  have hg' := eq_of_heq hg
  subst hg'
  exact HEq.rfl

/-- A functor preserves heterogeneous equality of arrows over equal end objects. -/
private lemma heq_map_of_heq {Cc Dd : Type*} [Category Cc] [Category Dd] {Ff : Cc ⥤ Dd}
    {a b a' b' : Cc} (ha : a = a') (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'}
    (h : HEq f g) : HEq (Ff.map f) (Ff.map g) := by
  subst ha
  subst hb
  exact heq_of_eq (congrArg Ff.map (eq_of_heq h))

/-- Change of labels sends the arrow of labelled points along a point arrow to the restricted
arrow, heterogeneously. -/
private theorem changeFixedLabels_map_iso_map_homMk_heq {Y' Y : C} (m : Y' ⟶ Y)
    {c c' : Grothendieck (deloopedPresheaf H)} (β : c ⟶ c')
    {q : c.base.unop ⟶ Y'} {r : c'.base.unop ⟶ Y'} {q' : c.base.unop ⟶ Y}
    {r' : c'.base.unop ⟶ Y}
    (h : β.base.unop ≫ q = r) (h' : β.base.unop ≫ q' = r') (hq : q ≫ m = q')
    (hr : r ≫ m = r') :
    HEq ((changeFixedLabels (𝟙 H) m).map ((fixedLabelsIso Y').map (Stack.PointLabels.homMk β h)))
      ((fixedLabelsIso Y).map (Stack.PointLabels.homMk β h')) := by
  subst hq
  subst hr
  refine groth_hom_heq (changeFixedLabels_obj_iso_mk m rfl)
    (changeFixedLabels_obj_iso_mk m rfl) ?_ ?_
  · have hb : ((changeFixedLabels (𝟙 H) m).map
          ((fixedLabelsIso Y').map (Stack.PointLabels.homMk β h))).base =
        ((fixedLabelsIso Y).map (Stack.PointLabels.homMk β h')).base := by
      simp only [changeFixedLabels, CategoryTheory.Functor.comp_map, Grothendieck.pre_map_base,
        Grothendieck.map_map_base, CategoryTheory.Functor.op_map, fixedLabelsIso,
        Stack.PointLabels.homMk_base]
      congr 1
    exact heq_of_eq hb
  · have e1 : ((changeFixedLabels (𝟙 H) m).map
        ((fixedLabelsIso Y').map (Stack.PointLabels.homMk β h))).fiber =
        β.fiber := by
      simp [changeFixedLabels, fixedLabelsIso]
      show (Stack.PointLabels.homMk (F := fixedLabelPoints Y') β h).base.fiber = β.fiber
      congr 1
      exact Stack.PointLabels.homMk_base β h
    have e2 : ((fixedLabelsIso Y).map (Stack.PointLabels.homMk β h')).fiber =
        β.fiber := by
      simp only [fixedLabelsIso]
      congr 1
      exact Stack.PointLabels.homMk_base β h'
    rw [e1, e2]
    exact HEq.rfl

/-- The value of a restricted coherent fixed object is the value at the changed label. -/
private theorem restrict_val_obj {Y' Y : C} (m : Y' ⟶ Y) (x : HomotopyFixedFiber ρ A Y)
    (ℓ : FixedLabels H Y') :
    ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp _) A m).obj x).val.obj ℓ =
      x.val.obj ((changeFixedLabels (𝟙 H) m).obj ℓ) := rfl

/-- The component of a restricted morphism at a label is the component at the changed label. -/
private theorem restrict_map_val_app {Y' Y : C} (m : Y' ⟶ Y) {x x' : HomotopyFixedFiber ρ A Y}
    (φ : x ⟶ x') (ℓ : FixedLabels H Y') :
    ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp _) A m).map φ).1.app ℓ =
      φ.1.app ((changeFixedLabels (𝟙 H) m).obj ℓ) := rfl

/-- Conjugating an arrow by identity transports is independent of the chosen intermediate
equalities. -/
private theorem eqToHom_conj_conj {E : Type*} [Category E] {a b a1 b1 a2 b2 : E}
    (m : a ⟶ b) (h1 : a1 = a) (h2 : b = b1) (k1 : a1 = a2) (k2 : a2 = a)
    (k3 : b = b2) (k4 : b2 = b1) :
    eqToHom h1 ≫ m ≫ eqToHom h2 =
      eqToHom k1 ≫ (eqToHom k2 ≫ m ≫ eqToHom k3) ≫ eqToHom k4 := by
  cases k2; cases k3; cases k1; cases k4; cases h1; cases h2; simp

/-- Coherent fixed objects are the functors on their labelled points. -/
noncomputable def fixedEvaluation :
    Stack.PointEvaluation (fixedStrictFunctor ρ A) (fixedLabelPointsFunctor (H := H))
      (fixedActionPseudofunctor ρ A) where
  ev := fun U => fixedEvalFunctor ρ A U
  over := by
    intro Y x
    refine CategoryTheory.Functor.ext (fun p => ?_) (fun {p p'} θ => ?_)
    · rfl
    · show (fixedEvalMap ρ A Y x θ).base = eqToHom _ ≫ θ.base ≫ eqToHom _
      rw [show (fixedEvalMap ρ A Y x θ).base = θ.base from
        (fixedEvalMap_base ρ A Y x θ).trans (fixedLabelsPre_map_iso_map Y θ)]
      refine ((TauCeti.eqToHom_self_comp _ _).trans ?_).symm
      exact (congrArg (θ.base ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)
  lies := by
    intro Y x x' φ p
    refine Stack.SieveDescent.lies_iff.mpr ?_
    show (fixedEvalAppMap ρ A Y φ p).base ≫ eqToHom _ = eqToHom _ ≫ 𝟙 p.base
    exact (congrArg (· ≫ eqToHom _) (fixedEvalAppMap_base ρ A Y φ p)).trans (by
      simp only [fixedEvalObj, Category.id_comp, Category.comp_id] <;> rfl)
  faithful := by
    intro Y
    refine ⟨fun {x x'} {φ ψ} h => ?_⟩
    apply Functor.Fiber.hom_ext
    show φ.1 = ψ.1
    refine CategoryTheory.NatTrans.ext (funext fun ℓ' => ?_)
    have hpre : eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj ℓ')) ≫
          φ.1.app ((fixedLabelsIso Y).obj ((fixedLabelsIsoInv Y).obj ℓ')) ≫
          eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj ℓ')).symm =
        eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj ℓ')) ≫
          ψ.1.app ((fixedLabelsIso Y).obj ((fixedLabelsIsoInv Y).obj ℓ')) ≫
          eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj ℓ')).symm :=
      (fixedEvalAppMap_precomp ρ A Y φ _).symm.trans
        ((congrArg (fun α => (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
            (α.app ((fixedLabelsIsoInv Y).obj ℓ'))) h).trans
          (fixedEvalAppMap_precomp ρ A Y ψ _))
    have hpre' : (eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj ℓ')) ≫
          φ.1.app ((fixedLabelsIso Y).obj ((fixedLabelsIsoInv Y).obj ℓ'))) ≫
          eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj ℓ')).symm =
        (eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj ℓ')) ≫
          ψ.1.app ((fixedLabelsIso Y).obj ((fixedLabelsIsoInv Y).obj ℓ'))) ≫
          eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj ℓ')).symm := by
      rw [Category.assoc, Category.assoc]
      exact hpre
    have happ := (cancel_epi (eqToHom _)).mp ((cancel_mono (eqToHom _)).mp hpre')
    rwa [show (fixedLabelsIso Y).obj ((fixedLabelsIsoInv Y).obj ℓ') = ℓ' from
      Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) ℓ'] at happ
  full := by
    intro Y x x' α hα
    let pf := (Functor.whiskeringRight (FixedLabels H Y) _ _).obj
      (Pseudofunctor.Grothendieck.forget A.action)
    let Φ : x.val ⟶ x'.val :=
      { app := fun ℓ' => eqToHom (congrArg x.val.obj
            (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) ℓ')).symm ≫
          eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj ℓ')).symm ≫
          (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
            (α.app ((fixedLabelsIsoInv Y).obj ℓ')) ≫
          eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj ℓ')) ≫
          eqToHom (congrArg x'.val.obj (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) ℓ'))
        naturality := by
          intro p p' θ
          have hι : (fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ) =
              eqToHom (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p) ≫ θ ≫
                eqToHom (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p').symm :=
            Functor.congr_hom (fixedLabelsIsoInv_comp_iso Y) θ
          have keyGen : ∀ F0 : FixedLabels H Y ⥤ A.action.Grothendieck,
              F0.map θ ≫ eqToHom (congrArg F0.obj
                  (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p')).symm =
                eqToHom (congrArg F0.obj
                  (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)).symm ≫
                  F0.map ((fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ)) := by
            intro F0
            have h2 := congrArg F0.map hι
            simp only [CategoryTheory.Functor.map_comp, eqToHom_map] at h2
            calc F0.map θ ≫ eqToHom (congrArg F0.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p')).symm
                = eqToHom (congrArg F0.obj
                      (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)).symm ≫
                    eqToHom (congrArg F0.obj
                      (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)) ≫ F0.map θ ≫
                    eqToHom (congrArg F0.obj
                      (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p')).symm := by
                  rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
              _ = eqToHom (congrArg F0.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)).symm ≫
                    F0.map ((fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ)) := by
                  rw [h2]
          have key' : eqToHom (congrArg x'.val.obj
                (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)) ≫ x'.val.map θ =
              x'.val.map ((fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ)) ≫
                eqToHom (congrArg x'.val.obj
                  (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p')) := by
            have h := keyGen x'.val
            calc eqToHom (congrArg x'.val.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)) ≫ x'.val.map θ
                = eqToHom (congrArg x'.val.obj
                      (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)) ≫
                    (x'.val.map θ ≫ eqToHom (congrArg x'.val.obj
                        (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p')).symm ≫
                      eqToHom (congrArg x'.val.obj
                        (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p'))) := by
                  rw [eqToHom_trans, eqToHom_refl, Category.comp_id]
              _ = eqToHom (congrArg x'.val.obj
                      (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)) ≫
                    ((eqToHom (congrArg x'.val.obj
                        (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)).symm ≫
                      x'.val.map ((fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ))) ≫
                      eqToHom (congrArg x'.val.obj
                        (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p'))) := by
                  rw [← Category.assoc (x'.val.map θ)
                    (eqToHom (congrArg x'.val.obj
                      (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p')).symm)
                    (eqToHom (congrArg x'.val.obj
                      (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p'))), h]
              _ = x'.val.map ((fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ)) ≫
                    eqToHom (congrArg x'.val.obj
                      (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p')) := by
                  rw [← Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          have hαpre : eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p)) ≫
                x.val.map ((fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ)) ≫
                eqToHom (fixedEvalObj_precomp ρ A Y
                  x ((fixedLabelsIsoInv Y).obj p')).symm ≫
              (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                (α.app ((fixedLabelsIsoInv Y).obj p')) =
            (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                (α.app ((fixedLabelsIsoInv Y).obj p)) ≫
              eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj p)) ≫
                x'.val.map ((fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ)) ≫
                eqToHom (fixedEvalObj_precomp ρ A Y
                  x' ((fixedLabelsIsoInv Y).obj p')).symm := by
            rw [← Category.assoc, ← Category.assoc,
              Category.assoc (eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p)))
                (x.val.map ((fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ)))
                (eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p')).symm)]
            have h1 : (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                  (fixedEvalMap ρ A Y x ((fixedLabelsIsoInv Y).map θ)) ≫
                (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                  (α.app ((fixedLabelsIsoInv Y).obj p')) =
              (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                  (α.app ((fixedLabelsIsoInv Y).obj p)) ≫
                (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                  (fixedEvalMap ρ A Y x' ((fixedLabelsIsoInv Y).map θ)) :=
              ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
                (congrArg _ (α.naturality ((fixedLabelsIsoInv Y).map θ)))).trans
                (CategoryTheory.Functor.map_comp _ _ _)
            exact (congrArg (· ≫ _) (fixedEvalMap_precomp ρ A Y x
              ((fixedLabelsIsoInv Y).map θ))).symm.trans
              (h1.trans (congrArg (_ ≫ ·) (fixedEvalMap_precomp ρ A Y x'
                ((fixedLabelsIsoInv Y).map θ))))
          have hpair : x.val.map ((fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ)) =
              eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p)).symm ≫
                eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p)) ≫
                x.val.map ((fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ)) := by
            rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          show x.val.map θ ≫ (eqToHom (congrArg x.val.obj
                (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p')).symm ≫
              eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p')).symm ≫
              (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                (α.app ((fixedLabelsIsoInv Y).obj p')) ≫
              eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj p')) ≫
              eqToHom (congrArg x'.val.obj
                (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p'))) =
            (eqToHom (congrArg x.val.obj
                (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)).symm ≫
              eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p)).symm ≫
              (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                (α.app ((fixedLabelsIsoInv Y).obj p)) ≫
              eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj p)) ≫
              eqToHom (congrArg x'.val.obj
                (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p))) ≫ x'.val.map θ
          calc x.val.map θ ≫ (eqToHom (congrArg x.val.obj
                  (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p')).symm ≫
                eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p')).symm ≫
                (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                  (α.app ((fixedLabelsIsoInv Y).obj p')) ≫
                eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj p')) ≫
                eqToHom (congrArg x'.val.obj
                  (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p')))
              = eqToHom (congrArg x.val.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)).symm ≫
                  x.val.map ((fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ)) ≫
                  eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p')).symm ≫
                  (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                    (α.app ((fixedLabelsIsoInv Y).obj p')) ≫
                  eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj p')) ≫
                  eqToHom (congrArg x'.val.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p')) :=
                ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (keyGen x.val))).trans
                  (Category.assoc _ _ _)
            _ = eqToHom (congrArg x.val.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)).symm ≫
                  ((eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p)).symm ≫
                    eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p)) ≫
                    x.val.map ((fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ))) ≫
                  eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p')).symm ≫
                  (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                    (α.app ((fixedLabelsIsoInv Y).obj p')) ≫
                  eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj p')) ≫
                  eqToHom (congrArg x'.val.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p'))) :=
                congrArg (fun t => eqToHom (congrArg x.val.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)).symm ≫ t ≫
                  eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p')).symm ≫
                  (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                    (α.app ((fixedLabelsIsoInv Y).obj p')) ≫
                  eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj p')) ≫
                  eqToHom (congrArg x'.val.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p'))) hpair
            _ = eqToHom (congrArg x.val.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)).symm ≫
                  eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p)).symm ≫
                  (eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p)) ≫
                    x.val.map ((fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ)) ≫
                    eqToHom (fixedEvalObj_precomp ρ A Y
                      x ((fixedLabelsIsoInv Y).obj p')).symm ≫
                    (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                      (α.app ((fixedLabelsIsoInv Y).obj p'))) ≫
                  eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj p')) ≫
                  eqToHom (congrArg x'.val.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p')) := by
                simp only [Category.assoc]
            _ = eqToHom (congrArg x.val.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)).symm ≫
                  eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p)).symm ≫
                  ((Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                      (α.app ((fixedLabelsIsoInv Y).obj p)) ≫
                    (eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj p)) ≫
                      x'.val.map ((fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ)) ≫
                      eqToHom (fixedEvalObj_precomp ρ A Y
                        x' ((fixedLabelsIsoInv Y).obj p')).symm)) ≫
                  eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj p')) ≫
                  eqToHom (congrArg x'.val.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p')) :=
                congrArg (fun t => eqToHom (congrArg x.val.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)).symm ≫
                  eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p)).symm ≫
                  t ≫
                  eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj p')) ≫
                  eqToHom (congrArg x'.val.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p'))) hαpre
            _ = (eqToHom (congrArg x.val.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p)).symm ≫
                  eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj p)).symm ≫
                  (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
                    (α.app ((fixedLabelsIsoInv Y).obj p)) ≫
                  eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj p)) ≫
                  eqToHom (congrArg x'.val.obj
                    (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) p))) ≫ x'.val.map θ := by
                simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
                rw [← key'] }
    have hlift : pf.IsHomLift (𝟙 (fixedLabelsToAction ρ Y)) Φ := by
      refine IsHomLift.of_fac' pf (𝟙 (fixedLabelsToAction ρ Y)) Φ x.property x'.property ?_
      apply CategoryTheory.NatTrans.ext
      funext ℓ'
      simp only [NatTrans.comp_app, NatTrans.id_app, Category.comp_id, eqToHom_app]
      show (eqToHom (congrArg x.val.obj
              (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) ℓ')).symm ≫
            eqToHom (fixedEvalObj_precomp ρ A Y x ((fixedLabelsIsoInv Y).obj ℓ')).symm ≫
            (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
              (α.app ((fixedLabelsIsoInv Y).obj ℓ')) ≫
            eqToHom (fixedEvalObj_precomp ρ A Y x' ((fixedLabelsIsoInv Y).obj ℓ')) ≫
            eqToHom (congrArg x'.val.obj
              (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) ℓ'))).base =
        eqToHom (Functor.congr_obj x.property ℓ') ≫
          𝟙 ((fixedLabelsToAction ρ Y).obj ℓ') ≫
          eqToHom (Functor.congr_obj x'.property ℓ').symm
      simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_base,
        Stack.grothendieckPrecomp_map,
        base_eq_of_lies_id _ _ _ (hα ((fixedLabelsIsoInv Y).obj ℓ'))]
      exact (congrArg₂ (· ≫ ·) (groth_eqToHom_base _)
        (congrArg₂ (· ≫ ·) (groth_eqToHom_base _)
          (congrArg₂ (· ≫ ·)
            ((CategoryTheory.Functor.map_comp _ _ _).trans
              (congrArg₂ (· ≫ ·) (eqToHom_map _ _) (eqToHom_map _ _)))
            (congrArg₂ (· ≫ ·) (groth_eqToHom_base _) (groth_eqToHom_base _))))).trans (by
        simp only [Category.id_comp, Category.comp_id, eqToHom_trans] <;> rfl)
    haveI : pf.IsHomLift (𝟙 (fixedLabelsToAction ρ Y)) Φ := hlift
    refine ⟨⟨Φ, hlift⟩, ?_⟩
    apply CategoryTheory.NatTrans.ext
    funext p
    show fixedEvalAppMap ρ A Y ⟨Φ, hlift⟩ p = α.app p
    have hfac := congrArg (fun t => NatTrans.app t ((fixedLabelsIso Y).obj p))
      (IsHomLift.fac' pf (𝟙 (fixedLabelsToAction ρ Y)) Φ)
    simp only [NatTrans.comp_app, NatTrans.id_app, Category.comp_id, Category.id_comp,
      eqToHom_app] at hfac
    have hβ : (Φ.app ((fixedLabelsIso Y).obj p)).base =
        eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A Y x p)).symm ≫
          (fixedActionMap ρ).map (𝟙 (fixedEvalObj ρ A Y x p).base) ≫
          eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A Y x' p)) := by
      refine hfac.trans ?_
      simp only [CategoryTheory.Functor.map_id, eqToHom_trans]
      exact ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans
        (eqToHom_trans _ _)).symm
    have hαnat : eqToHom (congrArg
          (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).obj
          (congrArg (fixedEvalObj ρ A Y x)
            (Functor.congr_obj (fixedLabelsIso_comp_isoInv Y) p))) ≫
        (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map (α.app p) =
      (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
          (α.app ((fixedLabelsIsoInv Y).obj ((fixedLabelsIso Y).obj p))) ≫
        eqToHom (congrArg (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).obj
          (congrArg (fixedEvalObj ρ A Y x')
            (Functor.congr_obj (fixedLabelsIso_comp_isoInv Y) p))) :=
      ((congrArg (· ≫ _) ((congrArg _ (eqToHom_map _ _)).trans
          (eqToHom_map _ _))).symm.trans
        (((CategoryTheory.Functor.map_comp _ _ _).symm.trans
          (congrArg _ (α.naturality
            (eqToHom (Functor.congr_obj (fixedLabelsIso_comp_isoInv Y) p))))).trans
          ((CategoryTheory.Functor.map_comp _ _ _).trans
            (congrArg (_ ≫ ·) ((congrArg _ (eqToHom_map _ _)).trans
              (eqToHom_map _ _))))))
    refine (fixedEvalHom_exists ρ A Y x x' _ (𝟙 (fixedEvalObj ρ A Y x p).base) hβ).unique
      (Classical.choose_spec (fixedEvalAppMap_exists ρ A Y ⟨Φ, hlift⟩ p)).1 ?_
    constructor
    · exact (base_eq_of_lies_id _ _ _ (hα p)).trans
        ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
    · exact ((cancel_epi (eqToHom (congrArg
          (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).obj
          (congrArg (fixedEvalObj ρ A Y x)
            (Functor.congr_obj (fixedLabelsIso_comp_isoInv Y) p))))).mp
        (hαnat.trans (((Category.id_comp _).symm.trans
          (congrArg (· ≫ _) ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm)).trans
          (Category.assoc _ _ _)))).trans (by
        show eqToHom (congrArg
            (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).obj
            (congrArg (fixedEvalObj ρ A Y x)
              (Functor.congr_obj (fixedLabelsIso_comp_isoInv Y) p))).symm ≫
          (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
            (α.app ((fixedLabelsIsoInv Y).obj ((fixedLabelsIso Y).obj p))) ≫
          eqToHom (congrArg
            (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).obj
            (congrArg (fixedEvalObj ρ A Y x')
              (Functor.congr_obj (fixedLabelsIso_comp_isoInv Y) p))) =
        eqToHom (fixedEvalObj_precomp ρ A Y x p) ≫
          (eqToHom (congrArg x.val.obj
              (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y)
                ((fixedLabelsIso Y).obj p))).symm ≫
            eqToHom (fixedEvalObj_precomp ρ A Y x
              ((fixedLabelsIsoInv Y).obj ((fixedLabelsIso Y).obj p))).symm ≫
            (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
              (α.app ((fixedLabelsIsoInv Y).obj ((fixedLabelsIso Y).obj p))) ≫
            eqToHom (fixedEvalObj_precomp ρ A Y x'
              ((fixedLabelsIsoInv Y).obj ((fixedLabelsIso Y).obj p))) ≫
            eqToHom (congrArg x'.val.obj
              (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y)
                ((fixedLabelsIso Y).obj p)))) ≫
          eqToHom (fixedEvalObj_precomp ρ A Y x' p).symm
        simp only [CategoryTheory.Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        first | exact congrArg₂ (· ≫ ·) rfl (congrArg (_ ≫ ·) (eqToHom_trans _ _).symm) | rfl)
  ess := by
    intro Y N hN
    have hprecomp_forget : (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action) ⋙
        Pseudofunctor.Grothendieck.forget A.action =
      Pseudofunctor.Grothendieck.forget (fixedActionPseudofunctor ρ A) ⋙ (fixedActionMap ρ) := by
      refine CategoryTheory.Functor.ext (fun X => ?_) (fun X X' f => ?_)
      · rfl
      · show ((Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map f).base =
          eqToHom _ ≫ (fixedActionMap ρ).map f.base ≫ eqToHom _
        simp only [Stack.grothendieckPrecomp_map]
        refine ((TauCeti.eqToHom_self_comp _ _).trans ?_).symm
        exact (congrArg ((fixedActionMap ρ).map f.base ≫ ·) (eqToHom_refl _ _)).trans
          (Category.comp_id _)
    have hisoInv : (fixedLabelsIsoInv Y) ⋙
        Grothendieck.forget (fixedLabelPoints (H := H) Y ⋙ Stack.discreteCat) =
        fixedLabelsPre Y := by
      refine CategoryTheory.Functor.ext (fun ℓ' => rfl) (fun {ℓ' ℓ''} θ' => ?_)
      have hθ : (fixedLabelsIso Y).map ((fixedLabelsIsoInv Y).map θ') =
          eqToHom (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) ℓ') ≫ θ' ≫
            eqToHom (Functor.congr_obj (fixedLabelsIsoInv_comp_iso Y) ℓ'').symm :=
        Functor.congr_hom (fixedLabelsIsoInv_comp_iso Y) θ'
      have h2 := fixedLabelsPre_map_iso_map Y ((fixedLabelsIsoInv Y).map θ')
      rw [hθ] at h2
      simp only [CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map] at h2
      exact h2.symm
    have hL : ((fixedLabelsIsoInv Y) ⋙ N ⋙
        Stack.grothendieckPrecomp (fixedActionMap ρ) A.action) ⋙
        Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction ρ Y := by
      calc ((fixedLabelsIsoInv Y) ⋙ N ⋙
            Stack.grothendieckPrecomp (fixedActionMap ρ) A.action) ⋙
          Pseudofunctor.Grothendieck.forget A.action
          = (fixedLabelsIsoInv Y) ⋙ ((N ⋙
              Stack.grothendieckPrecomp (fixedActionMap ρ) A.action) ⋙
              Pseudofunctor.Grothendieck.forget A.action) :=
            CategoryTheory.Functor.assoc _ _ _
        _ = (fixedLabelsIsoInv Y) ⋙ (N ⋙
              (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action ⋙
                Pseudofunctor.Grothendieck.forget A.action)) :=
            congrArg ((fixedLabelsIsoInv Y) ⋙ ·) (CategoryTheory.Functor.assoc _ _ _)
        _ = (fixedLabelsIsoInv Y) ⋙ N ⋙
              (Pseudofunctor.Grothendieck.forget (fixedActionPseudofunctor ρ A) ⋙
                (fixedActionMap ρ)) :=
            congrArg ((fixedLabelsIsoInv Y) ⋙ N ⋙ ·) hprecomp_forget
        _ = (fixedLabelsIsoInv Y) ⋙ ((N ⋙
              Pseudofunctor.Grothendieck.forget (fixedActionPseudofunctor ρ A)) ⋙
              (fixedActionMap ρ)) := (CategoryTheory.Functor.assoc _ _ _).symm
        _ = (fixedLabelsIsoInv Y) ⋙
              (Grothendieck.forget (fixedLabelPoints (H := H) Y ⋙ Stack.discreteCat) ⋙
                (fixedActionMap ρ)) :=
            congrArg (fun F => (fixedLabelsIsoInv Y) ⋙ (F ⋙ (fixedActionMap ρ))) hN
        _ = ((fixedLabelsIsoInv Y) ⋙
              Grothendieck.forget (fixedLabelPoints (H := H) Y ⋙ Stack.discreteCat)) ⋙
              (fixedActionMap ρ) := (CategoryTheory.Functor.assoc _ _ _).symm
        _ = fixedLabelsPre Y ⋙ (fixedActionMap ρ) := congrArg (· ⋙ (fixedActionMap ρ)) hisoInv
        _ = fixedLabelsToAction ρ Y := rfl
    refine ⟨HomotopyFixedFiber.mk ρ A Y
      ((fixedLabelsIsoInv Y) ⋙ N ⋙ Stack.grothendieckPrecomp (fixedActionMap ρ) A.action) hL, ?_⟩
    have hobj : ∀ p, fixedEvalObj ρ A Y (HomotopyFixedFiber.mk ρ A Y
        ((fixedLabelsIsoInv Y) ⋙ N ⋙ Stack.grothendieckPrecomp (fixedActionMap ρ) A.action) hL) p =
        N.obj p := by
      intro p
      refine Pseudofunctor.Grothendieck.ext ?_ ?_
      · exact (fixedLabelsPre_obj_iso_obj Y p).trans (Functor.congr_obj hN p).symm
      · exact (cast_heq _ _).trans (groth_fiber_heq_of_eq
          (congrArg N.obj (Functor.congr_obj (fixedLabelsIso_comp_isoInv Y) p)))
    refine CategoryTheory.Functor.ext hobj (fun {p p'} θ => ?_)
    show fixedEvalMap ρ A Y (HomotopyFixedFiber.mk ρ A Y
        ((fixedLabelsIsoInv Y) ⋙ N ⋙ Stack.grothendieckPrecomp (fixedActionMap ρ) A.action) hL) θ =
      eqToHom (hobj p) ≫ N.map θ ≫ eqToHom (hobj p').symm
    have hbaseN : (N.map θ).base =
        eqToHom (Functor.congr_obj hN p) ≫ θ.base ≫ eqToHom (Functor.congr_obj hN p').symm :=
      Functor.congr_hom hN θ
    have hβ' : eqToHom (congrArg (fun z => z.base) (hobj p)) ≫
          (eqToHom (Functor.congr_obj hN p) ≫ θ.base ≫
            eqToHom (Functor.congr_obj hN p').symm) ≫
          eqToHom (congrArg (fun z => z.base) (hobj p')).symm = θ.base :=
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ eqToHom _) (Category.assoc _ _ _).symm).trans
            ((Category.assoc _ _ _).trans
              ((congrArg₂ (· ≫ ·) (eqToHom_trans _ _) (Category.assoc _ _ _)).trans
                ((congrArg₂ (· ≫ ·) (eqToHom_refl _ _)
                  (congrArg (θ.base ≫ ·) (show eqToHom (Functor.congr_obj hN p').symm ≫
                      eqToHom (congrArg (fun z => z.base) (hobj p')).symm =
                    eqToHom ((Functor.congr_obj hN p').symm.trans
                      (congrArg (fun z => z.base) (hobj p')).symm) from eqToHom_trans _ _))).trans
                  ((Category.id_comp _).trans
                    ((congrArg (θ.base ≫ ·) (eqToHom_refl _ _)).trans
                      (Category.comp_id _))))))))
    have hβ : (((HomotopyFixedFiber.mk ρ A Y
          ((fixedLabelsIsoInv Y) ⋙ N ⋙
            Stack.grothendieckPrecomp (fixedActionMap ρ) A.action) hL).val).map
        ((fixedLabelsIso Y).map θ)).base =
        eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A Y
          (HomotopyFixedFiber.mk ρ A Y
            ((fixedLabelsIsoInv Y) ⋙ N ⋙
              Stack.grothendieckPrecomp (fixedActionMap ρ) A.action) hL) p)).symm ≫
          (fixedActionMap ρ).map
            (eqToHom (congrArg (fun z => z.base) (hobj p)) ≫ (N.map θ).base ≫
              eqToHom (congrArg (fun z => z.base) (hobj p')).symm) ≫
          eqToHom (congrArg (fun z => z.base) (fixedEvalObj_precomp ρ A Y
            (HomotopyFixedFiber.mk ρ A Y
              ((fixedLabelsIsoInv Y) ⋙ N ⋙
                Stack.grothendieckPrecomp (fixedActionMap ρ) A.action) hL) p')) := by
      refine (fixedEvalMap_hβ ρ A Y (HomotopyFixedFiber.mk ρ A Y
        ((fixedLabelsIsoInv Y) ⋙ N ⋙ Stack.grothendieckPrecomp (fixedActionMap ρ) A.action) hL) θ).trans ?_
      rw [fixedLabelsPre_map_iso_map, hbaseN]
      exact congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) (congrArg (fixedActionMap ρ).map hβ'.symm) rfl)
    refine (fixedEvalHom_exists ρ A Y _ _
      ((HomotopyFixedFiber.mk ρ A Y
        ((fixedLabelsIsoInv Y) ⋙ N ⋙
          Stack.grothendieckPrecomp (fixedActionMap ρ) A.action) hL).val.map
        ((fixedLabelsIso Y).map θ))
      (eqToHom (congrArg (fun z => z.base) (hobj p)) ≫ (N.map θ).base ≫
        eqToHom (congrArg (fun z => z.base) (hobj p')).symm) hβ).unique
      ⟨(Classical.choose_spec (fixedEvalMap_exists ρ A Y _ θ)).1.1.trans
          ((fixedLabelsPre_map_iso_map Y θ).trans (by
            rw [hbaseN]
            exact hβ'.symm)),
        (Classical.choose_spec (fixedEvalMap_exists ρ A Y _ θ)).1.2⟩ ?_
    constructor
    · calc (eqToHom (hobj p) ≫ N.map θ ≫ eqToHom (hobj p').symm).base
          = eqToHom (congrArg (fun z => z.base) (hobj p)) ≫ (N.map θ).base ≫
              eqToHom (congrArg (fun z => z.base) (hobj p')).symm := by
            simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_base, groth_eqToHom_base]
        _ = eqToHom (congrArg (fun z => z.base) (hobj p)) ≫ (N.map θ).base ≫
              eqToHom (congrArg (fun z => z.base) (hobj p')).symm := rfl
    · calc (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
            (eqToHom (hobj p) ≫ N.map θ ≫ eqToHom (hobj p').symm)
          = eqToHom (congrArg (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).obj
              (hobj p)) ≫
            (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map (N.map θ) ≫
            eqToHom (congrArg (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).obj
              (hobj p')).symm := by
            exact ((CategoryTheory.Functor.map_comp _ _ _).trans
              (congrArg₂ (· ≫ ·) (eqToHom_map _ _)
                ((CategoryTheory.Functor.map_comp _ _ _).trans
                  (congrArg₂ (· ≫ ·) rfl (eqToHom_map _ _)))))
        _ = eqToHom (fixedEvalObj_precomp ρ A Y (HomotopyFixedFiber.mk ρ A Y
              ((fixedLabelsIsoInv Y) ⋙ N ⋙
                Stack.grothendieckPrecomp (fixedActionMap ρ) A.action) hL) p) ≫
            ((HomotopyFixedFiber.mk ρ A Y
              ((fixedLabelsIsoInv Y) ⋙ N ⋙
                Stack.grothendieckPrecomp (fixedActionMap ρ) A.action) hL).val).map
              ((fixedLabelsIso Y).map θ) ≫
            eqToHom (fixedEvalObj_precomp ρ A Y (HomotopyFixedFiber.mk ρ A Y
              ((fixedLabelsIsoInv Y) ⋙ N ⋙
                Stack.grothendieckPrecomp (fixedActionMap ρ) A.action) hL) p').symm := by
            have h3 := Functor.congr_hom
              (congrArg (· ⋙ (N ⋙ Stack.grothendieckPrecomp (fixedActionMap ρ) A.action))
                (fixedLabelsIso_comp_isoInv Y)) θ
            exact (eqToHom_conj_conj
              ((N ⋙ Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map θ) _ _ _ _ _ _).trans
              (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) h3.symm)
  pull_obj := by
    intro Y Y' m x c q q' hq
    refine Pseudofunctor.Grothendieck.ext ?_ ?_
    · exact (fixedLabelsPre_obj_iso_obj Y' (Stack.PointLabels.mk c q)).trans
          (fixedLabelsPre_obj_iso_obj Y (Stack.PointLabels.mk c q')).symm
    · exact (cast_heq _ _).trans
        ((groth_fiber_heq_of_eq ((restrict_val_obj ρ A m x _).trans
          (congrArg x.val.obj (changeFixedLabels_obj_iso_mk m hq)))).trans
          (cast_heq _ _).symm)
  pull_arrow := by
    intro Y Y' m x c c' β q r h q' r' h' hq hr
    show fixedEvalMap ρ A Y' ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp _)
        A m).obj x) (Stack.PointLabels.homMk β h) =
      eqToHom _ ≫ fixedEvalMap ρ A Y x (Stack.PointLabels.homMk β h') ≫ eqToHom _
    have hconjmap : ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp _) A m).obj x).val.map
          ((fixedLabelsIso Y').map (Stack.PointLabels.homMk β h)) =
        eqToHom _ ≫ x.val.map ((fixedLabelsIso Y).map (Stack.PointLabels.homMk β h')) ≫
          eqToHom _ :=
      (conj_eqToHom_iff_heq _ _
        ((restrict_val_obj ρ A m x _).trans
          (congrArg x.val.obj (changeFixedLabels_obj_iso_mk m hq)))
        ((restrict_val_obj ρ A m x _).trans
          (congrArg x.val.obj (changeFixedLabels_obj_iso_mk m hr)))).mpr
        (heq_map_of_heq (changeFixedLabels_obj_iso_mk m hq) (changeFixedLabels_obj_iso_mk m hr)
          (changeFixedLabels_map_iso_map_homMk_heq m β h h' hq hr))
    refine (fixedEvalMap_exists ρ A Y' _ (Stack.PointLabels.homMk β h)).unique
      (Classical.choose_spec (fixedEvalMap_exists ρ A Y' _ (Stack.PointLabels.homMk β h))).1 ?_
    constructor
    · rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base,
        Pseudofunctor.Grothendieck.categoryStruct_comp_base]
      erw [groth_eqToHom_base, groth_eqToHom_base, fixedEvalMap_base,
        fixedLabelsPre_map_iso_map, Stack.PointLabels.homMk_base,
        fixedLabelsPre_map_iso_map, Stack.PointLabels.homMk_base, eqToHom_refl, eqToHom_refl]
      exact (Category.id_comp _).trans (Category.comp_id _)
    · calc (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
            (eqToHom _ ≫ fixedEvalMap ρ A Y x (Stack.PointLabels.homMk β h') ≫ eqToHom _)
          = eqToHom _ ≫ (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
              (fixedEvalMap ρ A Y x (Stack.PointLabels.homMk β h')) ≫ eqToHom _ := by
            exact (CategoryTheory.Functor.map_comp _ _ _).trans
              (congrArg₂ (· ≫ ·) (eqToHom_map _ _)
                ((CategoryTheory.Functor.map_comp _ _ _).trans
                  (congrArg₂ (· ≫ ·) rfl (eqToHom_map _ _))))
        _ = eqToHom _ ≫ (eqToHom _ ≫ x.val.map ((fixedLabelsIso Y).map
              (Stack.PointLabels.homMk β h')) ≫ eqToHom _) ≫ eqToHom _ :=
            congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _)
              (fixedEvalMap_precomp ρ A Y x (Stack.PointLabels.homMk β h'))
        _ = eqToHom _ ≫ ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp _)
              A m).obj x).val.map ((fixedLabelsIso Y').map (Stack.PointLabels.homMk β h)) ≫
            eqToHom _ := by
            rw [hconjmap]
            exact (eqToHom_conj_conj _ ((fixedEvalObj_precomp ρ A Y' _ _).trans ((restrict_val_obj ρ A m x _).trans (congrArg x.val.obj (changeFixedLabels_obj_iso_mk m hq)))) ((congrArg x.val.obj (changeFixedLabels_obj_iso_mk m hr)).symm.trans ((restrict_val_obj ρ A m x _).symm.trans (fixedEvalObj_precomp ρ A Y' _ _).symm)) _ _ _ _).symm.trans (eqToHom_conj_conj _ ((fixedEvalObj_precomp ρ A Y' _ _).trans ((restrict_val_obj ρ A m x _).trans (congrArg x.val.obj (changeFixedLabels_obj_iso_mk m hq)))) ((congrArg x.val.obj (changeFixedLabels_obj_iso_mk m hr)).symm.trans ((restrict_val_obj ρ A m x _).symm.trans (fixedEvalObj_precomp ρ A Y' _ _).symm)) _ _ _ _)
  pull_map := by
    intro Y Y' m x x' φ c q q' hq
    show fixedEvalAppMap ρ A Y' ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp _)
        A m).map φ) (Stack.PointLabels.mk c q) =
      eqToHom _ ≫ fixedEvalAppMap ρ A Y φ (Stack.PointLabels.mk c q') ≫ eqToHom _
    have h2 : HEq (φ.1.app ((changeFixedLabels (𝟙 H) m).obj
          ((fixedLabelsIso Y').obj (Stack.PointLabels.mk c q))))
        (φ.1.app ((fixedLabelsIso Y).obj (Stack.PointLabels.mk c q'))) :=
      changeFixedLabels_obj_iso_mk m hq ▸ HEq.rfl
    have hconjapp : ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp _) A m).map φ).1.app
          ((fixedLabelsIso Y').obj (Stack.PointLabels.mk c q)) =
        eqToHom _ ≫ φ.1.app ((fixedLabelsIso Y).obj (Stack.PointLabels.mk c q')) ≫ eqToHom _ :=
      (conj_eqToHom_iff_heq _ _
        ((restrict_val_obj ρ A m x _).trans
          (congrArg x.val.obj (changeFixedLabels_obj_iso_mk m hq)))
        ((restrict_val_obj ρ A m x' _).trans
          (congrArg x'.val.obj (changeFixedLabels_obj_iso_mk m hq)))).mpr
        ((heq_of_eq (restrict_map_val_app ρ A m φ _)).trans h2)
    refine (fixedEvalAppMap_exists ρ A Y' _ (Stack.PointLabels.mk c q)).unique
      (Classical.choose_spec (fixedEvalAppMap_exists ρ A Y' _ (Stack.PointLabels.mk c q))).1 ?_
    constructor
    · rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base,
        Pseudofunctor.Grothendieck.categoryStruct_comp_base]
      erw [groth_eqToHom_base, groth_eqToHom_base, fixedEvalAppMap_base, eqToHom_refl]
      exact (Category.id_comp _).trans (Category.comp_id _)
    · calc (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
            (eqToHom _ ≫ fixedEvalAppMap ρ A Y φ (Stack.PointLabels.mk c q') ≫ eqToHom _)
          = eqToHom _ ≫ (Stack.grothendieckPrecomp (fixedActionMap ρ) A.action).map
              (fixedEvalAppMap ρ A Y φ (Stack.PointLabels.mk c q')) ≫ eqToHom _ := by
            exact (CategoryTheory.Functor.map_comp _ _ _).trans
              (congrArg₂ (· ≫ ·) (eqToHom_map _ _)
                ((CategoryTheory.Functor.map_comp _ _ _).trans
                  (congrArg₂ (· ≫ ·) rfl (eqToHom_map _ _))))
        _ = eqToHom _ ≫ (eqToHom _ ≫ φ.1.app ((fixedLabelsIso Y).obj
              (Stack.PointLabels.mk c q')) ≫ eqToHom _) ≫ eqToHom _ :=
            congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _)
              (fixedEvalAppMap_precomp ρ A Y φ (Stack.PointLabels.mk c q'))
        _ = eqToHom _ ≫ ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp _)
              A m).map φ).1.app ((fixedLabelsIso Y').obj (Stack.PointLabels.mk c q)) ≫
            eqToHom _ := by
            rw [hconjapp]
            exact (eqToHom_conj_conj _ ((fixedEvalObj_precomp ρ A Y' _ _).trans ((restrict_val_obj ρ A m x _).trans (congrArg x.val.obj (changeFixedLabels_obj_iso_mk m hq)))) ((congrArg x'.val.obj (changeFixedLabels_obj_iso_mk m hq)).symm.trans ((restrict_val_obj ρ A m x' _).symm.trans (fixedEvalObj_precomp ρ A Y' _ _).symm)) _ _ _ _).symm.trans (eqToHom_conj_conj _ ((fixedEvalObj_precomp ρ A Y' _ _).trans ((restrict_val_obj ρ A m x _).trans (congrArg x.val.obj (changeFixedLabels_obj_iso_mk m hq)))) ((congrArg x'.val.obj (changeFixedLabels_obj_iso_mk m hq)).symm.trans ((restrict_val_obj ρ A m x' _).symm.trans (fixedEvalObj_precomp ρ A Y' _ _).symm)) _ _ _ _)

/-- The strict pseudofunctor of coherent fixed objects is a stack when the underlying
pseudofunctor is. -/
theorem isStack_fixedPseudofunctor (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {J : GrothendieckTopology C} [F.IsStack J] :
    (fixedPseudofunctor ρ A).IsStack J := by
  refine Pseudofunctor.IsStack.of_isStackFor fun S R hR => ?_
  rw [Pseudofunctor.isStackFor_iff, fixedPseudofunctor_eq]
  have hcomp : (H.singleObjSection.toFunctor).toPseudofunctor.comp
      (fixedActionPseudofunctor ρ A) = F := by
    have hmid : H.singleObjSection.toFunctor ⋙ fixedActionMap ρ =
        G.singleObjSection.toFunctor := by
      refine CategoryTheory.Functor.hext (fun V => rfl) (fun {V W} φ => ?_)
      refine heq_of_eq ?_
      refine Grothendieck.ext _ _ ?_ ?_
      · rfl
      · simp [fixedActionMap, MonCat.toCat, SingleObj.mapHom_apply_map]
        exact Category.id_comp _
    have hext (P Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
        (h : P.toPrelaxFunctor = Q.toPrelaxFunctor) (hi : HEq P.mapId Q.mapId)
        (hc : HEq (@Pseudofunctor.mapComp _ _ _ _ P) (@Pseudofunctor.mapComp _ _ _ _ Q)) :
        P = Q := by
      cases P
      cases Q
      rw [@Pseudofunctor.mk.injEq]
      exact ⟨h, hi, hc⟩
    have prelaxExt (P Q : PrelaxFunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, z})
        (h : P.toPrelaxFunctorStruct.toPrefunctor =
          Q.toPrelaxFunctorStruct.toPrefunctor) :
        P = Q := by
      cases P with
      | mk ps pi pc =>
        cases Q with
        | mk qs qi qc =>
          cases ps
          cases qs
          rw [@PrelaxFunctor.mk.injEq, @PrelaxFunctorStruct.mk.injEq]
          obtain rfl := h
          refine ⟨rfl, heq_of_eq ?_⟩
          funext a b x y w
          obtain rfl := LocallyDiscrete.eq_of_hom w
          rw [Subsingleton.elim w (CategoryStruct.id x)]
          exact (pi x).trans (qi x).symm
    have hassoc : (H.singleObjSection.toFunctor).toPseudofunctor.comp
        ((fixedActionMap ρ).toPseudofunctor.comp A.action) =
      ((H.singleObjSection.toFunctor ⋙ fixedActionMap ρ).toPseudofunctor).comp
        A.action := by
      apply hext
      · exact prelaxExt _ _ rfl
      · apply heq_of_eq
        funext a
        exact (CategoryTheory.Pseudofunctor.toPseudofunctor_comp_comp_mapId
          H.singleObjSection.toFunctor (fixedActionMap ρ) A.action a).symm
      · apply heq_of_eq
        funext a b c x y
        exact (CategoryTheory.Pseudofunctor.toPseudofunctor_comp_comp_mapComp
          H.singleObjSection.toFunctor (fixedActionMap ρ) A.action x y).symm
    show (H.singleObjSection.toFunctor).toPseudofunctor.comp
        ((fixedActionMap ρ).toPseudofunctor.comp A.action) = F
    rw [hassoc, hmid]
    exact A.restrict
  have hd : ∀ (V : C) (q : ((fixedLabelPointsFunctor (H := H)).obj S).obj
      ((H.singleObjSection.toFunctor).obj (op V))),
      (((H.singleObjSection.toFunctor).toPseudofunctor.comp
        (fixedActionPseudofunctor ρ A)).toDescentData
        (fun i : (Stack.pointSieve (fixedLabelPointsFunctor (H := H))
          (fun i : R.arrows.category => i.obj.hom) H.singleObjSection.toFunctor q).arrows.category =>
          i.obj.hom)).IsEquivalence := by
    intro V q
    rw [hcomp]
    refine Pseudofunctor.isEquivalence_toDescentData _ _ (J := J) ?_
    rw [Sieve.ofArrows_category]
    exact pointSieve_mem_fixed _ (by rw [Sieve.ofArrows_category]; exact hR) V q
  haveI : ∀ b : LocallyDiscrete (Grothendieck (deloopedPresheaf H)),
      IsGroupoid ((fixedActionPseudofunctor ρ A).obj b) :=
    fun b => action_fiber_isGroupoid A hF ((fixedActionMap ρ).obj b.as)
  haveI hfull := (fixedEvaluation ρ A).full_toDescentData
    jointPoints_fixedLabelPoints (Stack.sectionFactorization_singleObjSection _)
    (fun c => ⟨c.base.unop, rfl⟩) hd
  haveI hess := (fixedEvaluation ρ A).essSurj_toDescentData
    (fun Y => isGroupoid_homotopyFixedFiber ρ A hF Y)
    jointPoints_fixedLabelPoints (Stack.sectionFactorization_singleObjSection _)
    (fun c => ⟨c.base.unop, rfl⟩) hd
  haveI hfaith : ((Stack.strictPseudofunctor (fixedStrictFunctor ρ A)).toDescentData
      (fun i : R.arrows.category => i.obj.hom)).Faithful := by
    obtain ⟨ES, hES⟩ := HomotopyFixedFiber.evaluate_lift ρ A S
    have hEVexists : ∀ i : R.arrows.category, ∃ EY : HomotopyFixedFiber ρ A i.obj.left ⥤
        F.obj ⟨op i.obj.left⟩, EY ⋙ actionFiberInclusion A i.obj.left =
          HomotopyFixedFiber.evaluate ρ A i.obj.left :=
      fun i => HomotopyFixedFiber.evaluate_lift ρ A i.obj.left
    choose EV hEV using hEVexists
    choose N hN using fun i => HomotopyFixedFiber.pullback_natTrans ρ A i.obj.hom ES hES
      (EV i) (hEV i)
    have hFeq := Pseudofunctor.isEquivalence_toDescentData F
      (fun i : R.arrows.category => i.obj.hom) (J := J) (by
        rw [Sieve.ofArrows_category]; exact hR)
    refine ⟨fun {x y} {φ ψ} h => ?_⟩
    have hi : ∀ i : R.arrows.category,
        ((fixedStrictFunctor ρ A).map i.obj.hom.op).toFunctor.map φ =
          ((fixedStrictFunctor ρ A).map i.obj.hom.op).toFunctor.map ψ :=
      fun i => congrArg (fun z => z.hom i) h
    have hres : ∀ i : R.arrows.category,
        (F.map i.obj.hom.op.toLoc).toFunctor.map (ES.map φ) =
          (F.map i.obj.hom.op.toLoc).toFunctor.map (ES.map ψ) := by
      intro i
      haveI : IsGroupoid (F.obj ⟨op i.obj.left⟩) := hF _
      haveI : IsIso ((N i).app y) := IsGroupoid.all_isIso _
      have hnatφ : (F.map i.obj.hom.op.toLoc).toFunctor.map (ES.map φ) ≫ (N i).app y =
          (N i).app x ≫ (EV i).map ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ
            (Category.id_comp ρ) A i.obj.hom).map φ) :=
        (N i).naturality φ
      have hnatψ : (F.map i.obj.hom.op.toLoc).toFunctor.map (ES.map ψ) ≫ (N i).app y =
          (N i).app x ≫ (EV i).map ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ
            (Category.id_comp ρ) A i.obj.hom).map ψ) :=
        (N i).naturality ψ
      exact (cancel_mono ((N i).app y)).mp
        (hnatφ.trans ((congrArg ((N i).app x ≫ ·) (congrArg (EV i).map (hi i))).trans
          hnatψ.symm))
    have hESφψ : ES.map φ = ES.map ψ :=
      hFeq.faithful.map_injective (Pseudofunctor.DescentData.hom_ext fun i => hres i)
    have heval : (HomotopyFixedFiber.evaluate ρ A S).map φ =
        (HomotopyFixedFiber.evaluate ρ A S).map ψ := by
      have h1 := Functor.congr_hom hES φ
      have h2 := Functor.congr_hom hES ψ
      exact (cancel_mono (eqToHom _)).mp ((cancel_epi (eqToHom _)).mp
        (h1.symm.trans ((congrArg (actionFiberInclusion A S).map hESφψ).trans h2)))
    exact (homotopyFixedFiber_evaluate_faithful ρ A hF S).map_injective heval
  exact ⟨hfaith, hfull, hess⟩



end HodgeAtoms
