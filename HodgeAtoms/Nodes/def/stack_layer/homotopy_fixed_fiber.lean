module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory

universe u

namespace HodgeAtoms

universe v w z r

variable {C : Type u} [Category.{v} C]

/-- The one-object groupoid of each value of a group presheaf. -/
abbrev deloopedPresheaf (H : Cᵒᵖ ⥤ GrpCat.{r}) : Cᵒᵖ ⥤ Cat.{r, 0} :=
  H ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat

/-- The category of arrows to a test object, with group sections labelling arrows. -/
abbrev FixedLabels (H : Cᵒᵖ ⥤ GrpCat.{r}) (U : C) :=
  Grothendieck ((Over.forget U).op ⋙ deloopedPresheaf H)

/-- The forgetful functor from local labels to those on the whole site, followed by
the map on labels of a homomorphism of group presheaves. -/
@[no_expose] def fixedLabelsToAction {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) (U : C) :
    FixedLabels H U ⥤ Grothendieck (deloopedPresheaf G) :=
  Grothendieck.pre (deloopedPresheaf H) (Over.forget U).op ⋙
    Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))

/-- Change test object and group labels by postcomposition with a morphism and a homomorphism of presheaves. -/
@[no_expose] def changeFixedLabels {H K : Cᵒᵖ ⥤ GrpCat.{r}} (σ : K ⟶ H)
    {V U : C} (f : V ⟶ U) : FixedLabels K V ⥤ FixedLabels H U :=
  Grothendieck.map (Functor.whiskerLeft (Over.forget V).op
      (Functor.whiskerRight σ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) ⋙
    Grothendieck.pre ((Over.forget U).op ⋙ deloopedPresheaf H) (Over.map f).op

/-- The object of the label category corresponding to the identity of the test object. -/
@[no_expose] def fixedLabelIdentity (H : Cᵒᵖ ⥤ GrpCat.{r}) (U : C) : FixedLabels H U :=
  ⟨op (Over.mk (𝟙 U)), SingleObj.star (H.obj (op U))⟩

/-- A category-valued analogue of homotopy fixed points: functorial lifts of the
local H-label functor to the Grothendieck category of the coherent G-action, with
natural transformations lying over the identity of that label functor. -/
@[no_expose, blueprint "homotopy_fixed_fiber"]
def HomotopyFixedFiber {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    (U : C) : Cat :=
  let p := (Functor.whiskeringRight (FixedLabels H U) _ _).obj
    (Pseudofunctor.Grothendieck.forget A.action)
  let b := fixedLabelsToAction ρ U
  @Cat.of (p.Fiber b) (Functor.Fiber.fiberCategory (p := p) (S := b))

theorem changeFixedLabels_comp_toAction {G H K : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) (σ : K ⟶ H) {V U : C} (f : V ⟶ U) :
    changeFixedLabels σ f ⋙ fixedLabelsToAction ρ U = fixedLabelsToAction (σ ≫ ρ) V := by
  let L := forget₂ GrpCat MonCat ⋙ MonCat.toCat
  change Grothendieck.map (Functor.whiskerLeft (Over.forget V).op (Functor.whiskerRight σ L)) ⋙
      (Grothendieck.pre (deloopedPresheaf H) (Over.forget V).op ⋙
        Grothendieck.map (Functor.whiskerRight ρ L)) =
    Grothendieck.pre (deloopedPresheaf K) (Over.forget V).op ⋙
      Grothendieck.map (Functor.whiskerRight (σ ≫ ρ) L)
  let α := Functor.whiskerLeft (Over.forget V).op (Functor.whiskerRight σ L)
  let β := Functor.whiskerLeft (Over.forget V).op (Functor.whiskerRight ρ L)
  let q := Grothendieck.pre (deloopedPresheaf G) (Over.forget V).op
  calc
    _ = Grothendieck.map α ⋙ (Grothendieck.map β ⋙ q) :=
      congrArg (Grothendieck.map α ⋙ ·)
        (Grothendieck.pre_comp_map (Over.forget V).op (Functor.whiskerRight ρ L))
    _ = Grothendieck.map (α ≫ β) ⋙ q :=
      (Functor.assoc _ _ _).symm.trans
        (congrArg (· ⋙ q) (Grothendieck.map_comp_eq α β).symm)
    _ = _ := (Grothendieck.pre_comp_map (Over.forget V).op
      (Functor.whiskerRight (σ ≫ ρ) L)).symm

/-- Pullback of coherent fixed objects along a test arrow and a change of groups. -/
@[no_expose]
def HomotopyFixedFiber.restrict {G H K : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) (σ : K ⟶ H) (τ : K ⟶ G) (h : σ ≫ ρ = τ)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    {V U : C} (f : V ⟶ U) : HomotopyFixedFiber ρ A U ⥤ HomotopyFixedFiber τ A V := by
  unfold HomotopyFixedFiber
  let P := Pseudofunctor.Grothendieck.forget A.action
  let L := changeFixedLabels σ f
  let restrictLift := (Functor.whiskeringLeft (FixedLabels K V) (FixedLabels H U)
    A.action.Grothendieck).obj L
  let restrictBase := (Functor.whiskeringLeft (FixedLabels K V) (FixedLabels H U)
    (Grothendieck (deloopedPresheaf G))).obj L
  let forgetU := (Functor.whiskeringRight (FixedLabels H U) _ _).obj P
  let forgetV := (Functor.whiskeringRight (FixedLabels K V) _ _).obj P
  let incl := Functor.Fiber.fiberInclusion (p := forgetU) (S := fixedLabelsToAction ρ U)
  refine Functor.Fiber.inducedFunctor (p := forgetV) (S := fixedLabelsToAction τ V)
    (F := incl ⋙ restrictLift) ?_
  change (incl ⋙ restrictLift) ⋙ forgetV = _
  have comm : restrictLift ⋙ forgetV = forgetU ⋙ restrictBase := rfl
  refine (Functor.assoc _ _ _).trans ((congrArg (incl ⋙ ·) comm).trans ?_)
  refine (Functor.assoc _ _ _).symm.trans ?_
  have hincl : incl ⋙ forgetU =
      (Functor.const (HomotopyFixedFiber ρ A U)).obj (fixedLabelsToAction ρ U) :=
    Functor.Fiber.fiberInclusion_comp_eq_const
  refine (congrArg (· ⋙ restrictBase) hincl).trans ?_
  have target : L ⋙ fixedLabelsToAction ρ U = fixedLabelsToAction τ V :=
    (changeFixedLabels_comp_toAction ρ σ f).trans
      (congrArg (fun k => fixedLabelsToAction k V) h)
  apply CategoryTheory.Functor.ext (fun _ => target)

/-- The identity-arrow component of a fixed object in the total action category. -/
@[no_expose]
def HomotopyFixedFiber.evaluate {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    (U : C) : HomotopyFixedFiber ρ A U ⥤ A.action.Grothendieck := by
  unfold HomotopyFixedFiber
  exact Functor.Fiber.fiberInclusion (S := fixedLabelsToAction ρ U) ⋙
    (CategoryTheory.evaluation _ _).obj (fixedLabelIdentity H U)

/-- The arrow from the identity-labelled object over U to the image of the
identity-labelled object over V under changeFixedLabels (𝟙 H) f. Its component
in the opposite slice category is f, and its group-label component is 1 in H(V). -/
@[no_expose] def fixedLabelPullback (H : Cᵒᵖ ⥤ GrpCat.{r}) {V U : C} (f : V ⟶ U) :
    fixedLabelIdentity H U ⟶ (changeFixedLabels (𝟙 H) f).obj (fixedLabelIdentity H V) :=
  Grothendieck.toTransport (fixedLabelIdentity H U)
    (Over.homMk f (by change f ≫ 𝟙 U = 𝟙 V ≫ f; simp)).op

set_option backward.isDefEq.respectTransparency false in
/-- Include a fiber category into the total category over its base object. -/
def actionFiberInclusion {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    (U : C) : F.obj ⟨op U⟩ ⥤ A.action.Grothendieck := by
  let q := G.singleObjSection.toFunctor.obj (op U)
  have h : F.obj ⟨op U⟩ = A.action.obj ⟨q⟩ :=
    congrArg (fun P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z} => P.obj ⟨op U⟩) A.restrict.symm
  refine (eqToHom h).toFunctor ⋙ ?_
  refine
    { obj := fun x => ⟨q, x⟩
      map := fun {x y} f => ⟨𝟙 q, (A.action.mapId ⟨q⟩).hom.toNatTrans.app x ≫ f⟩
      map_id := ?_
      map_comp := ?_ }
  · intro x
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    simp only [Pseudofunctor.Grothendieck.categoryStruct_id_fiber,
      eqToHom_refl, Category.id_comp]
    exact Category.comp_id _
  · intro x y z f g
    apply Pseudofunctor.Grothendieck.Hom.ext _ _ (by simp)
    let a : A.action.Grothendieck := ⟨q, x⟩
    have hid := Pseudofunctor.Grothendieck.Hom.congr (Category.id_comp (𝟙 a))
    let M := (A.action.map (𝟙 (⟨q⟩ : LocallyDiscrete _))).toFunctor
    let η : M ⟶ 𝟭 _ := (A.action.mapId ⟨q⟩).hom.toNatTrans
    let b : LocallyDiscrete (Grothendieck (deloopedPresheaf G)) := ⟨q⟩
    let c := (A.action.mapComp (𝟙 b) (𝟙 b)).hom.toNatTrans.app x
    change c ≫ M.map (η.app x) ≫ η.app x = eqToHom _ ≫ η.app x at hid
    change eqToHom _ ≫ η.app x ≫ f ≫ g =
      c ≫ M.map (η.app x ≫ f) ≫ η.app y ≫ g
    have natural := η.naturality f
    change M.map f ≫ η.app y = η.app x ≫ f at natural
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, reassoc_of% natural]
    simpa only [Category.assoc] using congrArg (· ≫ f ≫ g) hid.symm

end HodgeAtoms
