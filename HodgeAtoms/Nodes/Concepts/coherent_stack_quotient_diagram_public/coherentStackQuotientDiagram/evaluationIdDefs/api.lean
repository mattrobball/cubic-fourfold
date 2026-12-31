module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.trivial_action_descent.base
import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_unique
import HodgeAtoms.Nodes.«def».stack_layer.torsor_evaluation_nat_iso
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.«def».api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap.api
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.locallyDiscrete_pseudofunctor_ext
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

/-- The label-forgetting functor for the trivial coherent action. -/
private noncomputable def trivialK1 (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (Z : FppfSliceStack S) :
    (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck ⥤
      Z.val.Grothendieck :=
  grothendieckPrecomp
    (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))) Z.val

/-- The label-forgetting functor for the restriction of the trivial action along the identity. -/
private noncomputable def restrictedK0 (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (Z : FppfSliceStack S) :
    (((HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).restrictGroup
      (yonedaGrp.map (𝟙 G))).action.Grothendieck) ⥤ Z.val.Grothendieck :=
  grothendieckPrecomp
      (CategoryTheory.Grothendieck.map
        (Functor.whiskerRight (yonedaGrp.map (𝟙 G))
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat)))
      (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action
    ⋙ trivialK1 G Z

set_option backward.isDefEq.respectTransparency false in
/-- The evaluation predicate with an arbitrary label-forgetting functor. -/
private def evalBody {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val)
    (K : B.action.Grothendieck ⥤ Z.val.Grothendieck)
    (c : A.action ⟶ B.action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val) : Prop := by
  let P := stackActionQuotientSlicePresentation G X A
  let post := P.2.val.functor ⋙ stackActionQuotientTotalMap G c
  let image := Pseudofunctor.CoGrothendieck.map d
  let z (t : P.1.CoGrothendieck) : Z.val.Grothendieck :=
    ⟨op (image.obj t).base, (image.obj t).fiber⟩
  let points (t : P.1.CoGrothendieck) :=
    SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)
  let eval (t : P.1.CoGrothendieck) (l : points t) :=
    K.obj ((post.obj t).fiber.val.obj l)
  letI (U : (Over S)ᵒᵖ) : IsGroupoid (Z.val.obj ⟨U⟩) := Z.property.1 U
  let reverse {t t' : P.1.CoGrothendieck} (m : t ⟶ t') : z t' ⟶ z t :=
    ⟨(image.map m).base.op, inv (image.map m).fiber⟩
  exact ∃ χ : ∀ (t : P.1.CoGrothendieck) (l : points t), z t ⟶ eval t l,
    (∀ (t : P.1.CoGrothendieck) (l : points t), let y := post.obj t
      let b : y.base.base = t.base := CategoryTheory.Functor.congr_obj P.2.property t
      let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
      HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom b).op) ∧
    (∀ t {l l' : points t} (a : l ⟶ l'),
      χ t l ≫ K.map ((post.obj t).fiber.val.map a) = χ t l') ∧
    ∀ {t t' : P.1.CoGrothendieck} (m : t ⟶ t') (l : points t),
      let f := (post.map m).base
      let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map f)).obj l
      let v := ((CategoryTheory.Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l)
      reverse m ≫ χ t l ≫ K.map v = χ t' l'

/-- The evaluation body predicate is invariant under changing the action data and the
label-forgetting functor along identifications. -/
private theorem evalBody_congr {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S}
    {A0' A1' : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (hA0 : A0' = A1')
    {B0' B1' : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val}
    (hB0 : B0' = B1')
    {K0' : B0'.action.Grothendieck ⥤ Z.val.Grothendieck}
    {K1' : B1'.action.Grothendieck ⥤ Z.val.Grothendieck}
    (hK0 : HEq K0' K1')
    {c0' : A0'.action ⟶ B0'.action} {c1' : A1'.action ⟶ B1'.action}
    (hc0 : HEq c0' c1')
    {d0' : (stackActionQuotientSlicePresentation G X A0').1 ⟶ Z.val}
    {d1' : (stackActionQuotientSlicePresentation G X A1').1 ⟶ Z.val}
    (hd0 : HEq d0' d1') :
    evalBody G X Z A0' B0' K0' c0' d0' =
      evalBody G X Z A1' B1' K1' c1' d1' := by
  cases hA0
  cases hB0
  cases eq_of_heq hc0
  cases eq_of_heq hd0
  cases eq_of_heq hK0
  rfl

/-- Pointwise objects of the identity label-forgetting functor. -/
private theorem trivialK1_obj_eq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S) :
    ∀ x : (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck,
      (trivialK1 G Z).obj x = (⟨x.base.base, x.fiber⟩ : Z.val.Grothendieck) := by
  intro x
  rfl

/-- Pointwise morphisms of the identity label-forgetting functor. -/
private theorem trivialK1_map_eq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S) :
    ∀ {x y : (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck}
      (f : x ⟶ y),
      (trivialK1 G Z).map f = (⟨f.base.base, f.fiber⟩ :
        (⟨x.base.base, x.fiber⟩ : Z.val.Grothendieck) ⟶
        (⟨y.base.base, y.fiber⟩ : Z.val.Grothendieck)) := by
  intro x y f
  rfl

/-- Pointwise objects of the restricted label-forgetting functor. -/
private theorem restrictedK0_obj_eq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S) :
    ∀ x : (((HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).restrictGroup
      (yonedaGrp.map (𝟙 G))).action.Grothendieck),
      (restrictedK0 G Z).obj x = (⟨x.base.base, x.fiber⟩ : Z.val.Grothendieck) := by
  intro x
  rfl

/-- Pointwise morphisms of the restricted label-forgetting functor. -/
private theorem restrictedK0_map_eq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S) :
    ∀ {x y : (((HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).restrictGroup
      (yonedaGrp.map (𝟙 G))).action.Grothendieck)} (f : x ⟶ y),
      (restrictedK0 G Z).map f = (⟨f.base.base, f.fiber⟩ :
        (⟨x.base.base, x.fiber⟩ : Z.val.Grothendieck) ⟶
        (⟨y.base.base, y.fiber⟩ : Z.val.Grothendieck)) := by
  intro x y f
  rfl

/-- The label-dropping functor out of the Grothendieck category of the trivial action. -/
private noncomputable abbrev forgetFunctorT {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S) :
    (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck ⥤
      Z.val.Grothendieck where
  obj x := ⟨x.base.base, x.fiber⟩
  map f := ⟨f.base.base, f.fiber⟩
  map_id x := by
    have h1 := trivialK1_map_eq (G := G) (Z := Z) (f := 𝟙 x)
    exact h1.symm.trans ((trivialK1 G Z).map_id x)
  map_comp f g := by
    have h1 := trivialK1_map_eq (G := G) (Z := Z) (f := f ≫ g)
    exact h1.symm.trans ((trivialK1 G Z).map_comp f g)

/-- The label-dropping functor out of the Grothendieck category of the restricted trivial
action. -/
private noncomputable abbrev forgetFunctorR {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S) :
    (((HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).restrictGroup
      (yonedaGrp.map (𝟙 G))).action.Grothendieck) ⥤ Z.val.Grothendieck where
  obj x := ⟨x.base.base, x.fiber⟩
  map f := ⟨f.base.base, f.fiber⟩
  map_id x := by
    have h1 := restrictedK0_map_eq (G := G) (Z := Z) (f := 𝟙 x)
    exact h1.symm.trans ((restrictedK0 G Z).map_id x)
  map_comp f g := by
    have h1 := restrictedK0_map_eq (G := G) (Z := Z) (f := f ≫ g)
    exact h1.symm.trans ((restrictedK0 G Z).map_comp f g)

/-- The identity label-forgetting functor equals its label-dropping normal form. -/
private theorem trivialK1_eq_forgetFunctorT {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S) :
    trivialK1 G Z = forgetFunctorT G Z := by
  apply CategoryTheory.Functor.hext
  · intro x
    exact trivialK1_obj_eq (G := G) (Z := Z) x
  · intro x y f
    exact heq_of_eq (trivialK1_map_eq (G := G) (Z := Z) (f := f))

/-- The restricted identity label-forgetting functor equals its label-dropping normal form. -/
private theorem restrictedK0_eq_forgetFunctorR {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S) :
    restrictedK0 G Z = forgetFunctorR G Z := by
  apply CategoryTheory.Functor.hext
  · intro x
    exact restrictedK0_obj_eq (G := G) (Z := Z) x
  · intro x y f
    exact heq_of_eq (restrictedK0_map_eq (G := G) (Z := Z) (f := f))

/-- The identity-action evaluation predicate equals the generic evaluation body with the identity
label-forgetting functor. -/
private theorem id_eq_evalBody {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val} :
    IsTorsorQuotientCoconeEvaluationId G X Z A c d =
      evalBody G X Z A
        (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val)
        (trivialK1 G Z) c d := by
  rw [trivialK1_eq_forgetFunctorT G Z]
  unfold IsTorsorQuotientCoconeEvaluationId evalBody
  dsimp only

/-- The general identity-restriction evaluation predicate equals the generic evaluation body with
the restricted label-forgetting functor. -/
private theorem gen_eq_evalBody {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {d0 : (stackActionQuotientSlicePresentation G X
      (A.restrictGroup (yonedaGrp.map (𝟙 G)))).1 ⟶ Z.val} :
    IsTorsorQuotientCoconeEvaluation (𝟙 G) X Z A c d0 =
      evalBody G X Z
        (A.restrictGroup (yonedaGrp.map (𝟙 G)))
        ((HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).restrictGroup
          (yonedaGrp.map (𝟙 G)))
        (restrictedK0 G Z)
        (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 G))
          (A := A) (A' := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val) c)
        d0 := by
  rw [restrictedK0_eq_forgetFunctorR G Z]
  unfold IsTorsorQuotientCoconeEvaluation evalBody
  dsimp only

/-- The identity-action evaluation predicate agrees with the general torsor quotient cocone
evaluation predicate along the identity restriction. -/
theorem IsTorsorQuotientCoconeEvaluationId.iff_evaluation {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {d0 : (stackActionQuotientSlicePresentation G X
      (A.restrictGroup (yonedaGrp.map (𝟙 G)))).1 ⟶ Z.val}
    {d1 : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val}
    (hd : HEq d0 d1) :
    IsTorsorQuotientCoconeEvaluationId G X Z A c d1 ↔
      IsTorsorQuotientCoconeEvaluation (𝟙 G) X Z A c d0 := by
  let labels := yonedaGrp.map (𝟙 G)
  let T := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val
  let A0 := A.restrictGroup labels
  let B0 := T.restrictGroup labels
  let c0 := CoherentGroupPresheafAction.restrictGroupHom labels (A := A) (A' := T) c
  have hA : A0 = A :=
    CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id G (F := X.val) A
  have hB : B0 = T :=
    CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id G (F := Z.val) T
  have hc : HEq c0 c :=
    restrictGroupHom_yonedaGrp_id_heq G (A := A) (A' := T) c
  have hK : HEq (restrictedK0 G Z) (trivialK1 G Z) := by
    exact trivialAction_restrictId_K_heq (G := G) Z
  have hbody1 : IsTorsorQuotientCoconeEvaluation (𝟙 G) X Z A c d0 =
      evalBody G X Z A0 B0 (restrictedK0 G Z) c0 d0 := by
    simpa only [labels, T, A0, B0, c0] using
      (gen_eq_evalBody (G := G) (X := X) (Z := Z) (A := A) (c := c) (d0 := d0))
  have hbody2 : IsTorsorQuotientCoconeEvaluationId G X Z A c d1 =
      evalBody G X Z A T (trivialK1 G Z) c d1 := by
    simpa only [T] using
      (id_eq_evalBody (G := G) (X := X) (Z := Z) (A := A) (c := c) (d := d1))
  rw [hbody1, hbody2]
  exact iff_of_eq (evalBody_congr (G := G) hA hB hK hc hd).symm


set_option backward.isDefEq.respectTransparency true in
/-- Two morphisms whose evaluation body is given by a label-forgetting functor preserving the
base over the slice are related by a natural isomorphism of total functors over the identity of
the slice. -/
private theorem existsIso_of_evalBody {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    (K : (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck ⥤
      Z.val.Grothendieck)
    (hK : K ⋙ Pseudofunctor.Grothendieck.forget Z.val =
      Pseudofunctor.Grothendieck.forget
          (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action ⋙
        Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
    {d d' : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val}
    (hd : evalBody G X Z A (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val) K c d)
    (hd' : evalBody G X Z A (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val) K c d') :
    ∃ e : Pseudofunctor.CoGrothendieck.map d ≅ Pseudofunctor.CoGrothendieck.map d',
      ∀ x, (Pseudofunctor.CoGrothendieck.forget Z.val).map (e.hom.app x) = 𝟙 x.base := by
  have hg (V : (Over S)ᵒᵖ) : IsGroupoid (Z.val.obj ⟨V⟩) := Z.property.1 V
  have : Z.val.IsStack (Scheme.fppfTopology.over S) := Z.property.2
  unfold evalBody at hd hd'
  dsimp only at hd hd'
  obtain ⟨χ, hb, ha, hm⟩ := hd
  obtain ⟨χ', hb', ha', hm'⟩ := hd'
  have hbase : ∀ t l, (χ' t l).base = (χ t l).base :=
    fun t l => eq_of_heq ((hb' t l).trans (hb t l).symm)
  apply torsorEvaluation_exists_natIso
    (H := G) (P := (stackActionQuotientSlicePresentation G X A).1) (Z := Z.val)
    (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val)
    (K := K) (hK := hK)
    (post := (stackActionQuotientSlicePresentation G X A).2.val.functor ⋙
      stackActionQuotientTotalMap G c)
    (hpost := fun t => CategoryTheory.Functor.congr_obj
      (stackActionQuotientSlicePresentation G X A).2.property t)
    (d := d) (d' := d') (χ := χ) (χ' := χ') (hb := hb) (hbase := hbase) ha ha' hm hm'

/-- Every restricted equivariant cocone descends to a morphism from the quotient slice
presentation of the original action satisfying the identity evaluation predicate. -/
theorem torsorQuotientCoconeDescent_id {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action) :
    ∃ d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val,
      IsTorsorQuotientCoconeEvaluationId G X Z A c d := by
  obtain ⟨d0, hd0⟩ :=
    torsorQuotientCoconeDescent (G := G) (H := G) (𝟙 G) X Z A c
  have hA : A.restrictGroup (yonedaGrp.map (𝟙 G)) = A :=
    CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id G (F := X.val) A
  let d1 : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val :=
    hA ▸ d0
  have hd : HEq d0 d1 := by
    exact (eqRec_heq (φ := fun A' =>
      (stackActionQuotientSlicePresentation G X A').1 ⟶ Z.val) hA d0).symm
  refine ⟨d1, ?_⟩
  exact (IsTorsorQuotientCoconeEvaluationId.iff_evaluation (G := G) (X := X) (Z := Z)
    (A := A) (c := c) (d0 := d0) (d1 := d1) hd).mpr hd0

/-- Two morphisms satisfying the identity evaluation predicate on the quotient slice
presentation of a coherent action are related by a natural isomorphism of total functors over
the identity of the slice. -/
theorem IsTorsorQuotientCoconeEvaluationId.existsIso {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {d d' : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val}
    (hd : IsTorsorQuotientCoconeEvaluationId G X Z A c d)
    (hd' : IsTorsorQuotientCoconeEvaluationId G X Z A c d') :
    ∃ e : Pseudofunctor.CoGrothendieck.map d ≅ Pseudofunctor.CoGrothendieck.map d',
      ∀ x, (Pseudofunctor.CoGrothendieck.forget Z.val).map (e.hom.app x) = 𝟙 x.base := by
  have hK : forgetFunctorT G Z ⋙ Pseudofunctor.Grothendieck.forget Z.val =
      Pseudofunctor.Grothendieck.forget
          (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action ⋙
        Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)) := by
    rfl
  have hdE : evalBody G X Z A (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val)
      (forgetFunctorT G Z) c d := by
    rw [← trivialK1_eq_forgetFunctorT, ← id_eq_evalBody]
    exact hd
  have hd'E : evalBody G X Z A (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val)
      (forgetFunctorT G Z) c d' := by
    rw [← trivialK1_eq_forgetFunctorT, ← id_eq_evalBody]
    exact hd'
  exact existsIso_of_evalBody G (forgetFunctorT G Z) hK hdE hd'E

end Stack

end HodgeAtoms

end
