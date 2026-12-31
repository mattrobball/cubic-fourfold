module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsPrecomp
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction

/-! # Point values of equivariant maps to a trivial action, over an arbitrary family of spaces

For the trivial action, the values of an equivariant map on labelled points may be read in the
total category of the stack, forgetting the group labels. An arrow of the total category of
equivariant maps then has a component at every labelled point. The family of spaces is a variable
functor, so that nothing about a particular family is ever unfolded. -/

public section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

universe u v₁ u₁ w w'

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
  {D : Type u₁} [Category.{v₁} D] (T : D ⥤ Mod (Over S) G.X)

/-- The equivariant maps to the trivial action on `F`, over the family of spaces `T`. -/
noncomputable abbrev trivialMapsDiagram : Dᵒᵖ ⥤ Cat.{u + 1, u + 1} :=
  T.op ⋙ coherentEquivariantMapsFunctor G (trivialCoherentAction (yonedaGrp.obj G) F)

/-- The value at a labelled point, labels forgotten, as a functor on equivariant maps. -/
noncomputable abbrev trivialLabelEval (d : D) (l : SchemeActionLabels G (T.obj d)) :
    ((trivialMapsDiagram G F T).obj (op d)) ⥤ F.Grothendieck :=
  show CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F) (T.obj d) ⥤
      F.Grothendieck from
    Functor.Fiber.fiberInclusion ⋙ (evaluation _ _).obj l ⋙
      grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F

variable {G F T}

private theorem labelEval_obj_map {x y : D} (f : x ⟶ y)
    (m : (trivialMapsDiagram G F T).obj (op y)) (l : SchemeActionLabels G (T.obj x)) :
    (trivialLabelEval G F T x l).obj (((trivialMapsDiagram G F T).map f.op).toFunctor.obj m) =
      (trivialLabelEval G F T y ((schemeActionLabelsMap G (T.map f)).obj l)).obj m := by rfl

private theorem labelEval_map_map {x y : D} (f : x ⟶ y)
    {m m' : (trivialMapsDiagram G F T).obj (op y)} (ξ : m ⟶ m')
    (l : SchemeActionLabels G (T.obj x)) :
    HEq ((trivialLabelEval G F T x l).map (((trivialMapsDiagram G F T).map f.op).toFunctor.map ξ))
      ((trivialLabelEval G F T y ((schemeActionLabelsMap G (T.map f)).obj l)).map ξ) := by
  exact HEq.rfl

private theorem comp_transport {C : Type*} [Category* C] {X Y Z W Y' Z' W' : C}
    {a : X ⟶ W} {b : X ⟶ Y} {c : Y ⟶ Z} {e : Z = W} {a' : X ⟶ W'} {b' : X ⟶ Y'} {c' : Y' ⟶ Z'}
    (h : Z' = W') (hY : Y = Y') (hZ : Z = Z') (hW : W = W') (ha : HEq a a') (hb : HEq b b')
    (hc : HEq c c') (k : a = b ≫ c ≫ eqToHom e) : a' = b' ≫ c' ≫ eqToHom h := by
  subst hY hZ hW
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hc
  exact k

/-- The components of a composite arrow are the composites of the components. The composite is a
variable, so that it is never unfolded. -/
@[blueprint "action_total_point_map"]
theorem trivialLabelEval_map_comp
    {t₁ t₂ t₃ : (strictPseudofunctor (trivialMapsDiagram G F T)).CoGrothendieck}
    (α : t₁ ⟶ t₂) (β : t₂ ⟶ t₃) (n : t₁ ⟶ t₃) (hn : n = α ≫ β)
    (l : SchemeActionLabels G (T.obj t₁.base))
    (h : (trivialLabelEval G F T t₃.base ((schemeActionLabelsMap G (T.map β.base)).obj
          ((schemeActionLabelsMap G (T.map α.base)).obj l))).obj t₃.fiber =
      (trivialLabelEval G F T t₃.base
        ((schemeActionLabelsMap G (T.map n.base)).obj l)).obj t₃.fiber)
    (a : (trivialLabelEval G F T t₁.base l).obj t₁.fiber ⟶
      (trivialLabelEval G F T t₃.base
        ((schemeActionLabelsMap G (T.map n.base)).obj l)).obj t₃.fiber)
    (b : (trivialLabelEval G F T t₁.base l).obj t₁.fiber ⟶
      (trivialLabelEval G F T t₂.base ((schemeActionLabelsMap G (T.map α.base)).obj l)).obj
        t₂.fiber)
    (c : (trivialLabelEval G F T t₂.base ((schemeActionLabelsMap G (T.map α.base)).obj l)).obj
        t₂.fiber ⟶
      (trivialLabelEval G F T t₃.base ((schemeActionLabelsMap G (T.map β.base)).obj
          ((schemeActionLabelsMap G (T.map α.base)).obj l))).obj t₃.fiber)
    (ha : HEq ((trivialLabelEval G F T t₁.base l).map n.fiber) a)
    (hb : HEq ((trivialLabelEval G F T t₁.base l).map α.fiber) b)
    (hc : HEq ((trivialLabelEval G F T t₂.base
      ((schemeActionLabelsMap G (T.map α.base)).obj l)).map β.fiber) c) :
    a = b ≫ c ≫ eqToHom h := by
  have hY := labelEval_obj_map (F := F) (T := T) α.base t₂.fiber l
  have hZ : (trivialLabelEval G F T t₁.base l).obj
        ((((trivialMapsDiagram G F T)).map α.base.op).toFunctor.obj
          ((((trivialMapsDiagram G F T)).map β.base.op).toFunctor.obj t₃.fiber)) =
      (trivialLabelEval G F T t₃.base ((schemeActionLabelsMap G (T.map β.base)).obj
          ((schemeActionLabelsMap G (T.map α.base)).obj l))).obj t₃.fiber :=
    (labelEval_obj_map α.base _ l).trans (labelEval_obj_map β.base t₃.fiber _)
  have hW := labelEval_obj_map (F := F) (T := T) n.base t₃.fiber l
  have k := strictPseudofunctor_map_comp_fiber (trivialMapsDiagram G F T)
    α β n hn (trivialLabelEval G F T t₁.base l) (hZ.trans (h.trans hW.symm))
  exact comp_transport h hY hZ hW ha
    hb ((labelEval_map_map α.base β.fiber l).trans hc) k

private theorem map_heq_id {C : Type*} [Category* C] {Z : Type*} [Category* Z] (Φ : C ⥤ Z)
    {x y : C} (h : x = y) (φ : x ⟶ y) (hφ : φ = eqToHom h) : HEq (Φ.map φ) (𝟙 (Φ.obj x)) := by
  subst h
  rw [hφ, eqToHom_refl, Φ.map_id]

/-- The components of an identity arrow are identities. -/
theorem trivialLabelEval_map_id
    (t : (strictPseudofunctor (trivialMapsDiagram G F T)).CoGrothendieck)
    (l : SchemeActionLabels G (T.obj t.base)) :
    HEq ((trivialLabelEval G F T t.base l).map (𝟙 t : t ⟶ t).fiber)
      (𝟙 ((trivialLabelEval G F T t.base l).obj t.fiber)) :=
  map_heq_id (trivialLabelEval G F T t.base l) _ _
    (strictPseudofunctor_mapId_inv_app (trivialMapsDiagram G F T) (op t.base) t.fiber)

section Points

variable (G F T)

/-- The values of an equivariant map on labelled points, forgetting the labels. -/
noncomputable abbrev trivialPointValues {d : D}
    (x : (trivialMapsDiagram G F T).obj (op d)) : SchemeActionLabels G (T.obj d) ⥤ F.Grothendieck :=
  Functor.Fiber.fiberInclusion.obj
      (show CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F) (T.obj d) from x) ⋙
    grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F

/-- The component at a labelled point of an arrow of equivariant maps. -/
noncomputable abbrev trivialPointMap
    {w w' : (strictPseudofunctor (trivialMapsDiagram G F T)).CoGrothendieck} (α : w ⟶ w')
    (l : SchemeActionLabels G (T.obj w.base)) :
    (trivialPointValues G F T w.fiber).obj l ⟶ (trivialPointValues G F T w'.fiber).obj
      ((schemeActionLabelsMap G (T.map α.base)).obj l) :=
  (trivialLabelEval G F T w.base l).map α.fiber

variable {G F T}

/-- A value of the equivariant map lies over the scheme of the labelled point. -/
theorem trivialPointValues_base {d : D} (x : (trivialMapsDiagram G F T).obj (op d))
    (l : SchemeActionLabels G (T.obj d)) :
    ((trivialPointValues G F T x).obj l).base = l.base.base :=
  congrArg Grothendieck.base (Functor.congr_obj (show CoherentEquivariantMaps G
    (trivialCoherentAction (yonedaGrp.obj G) F) (T.obj d) from x).property l)

/-- The components of an arrow are natural in the labelled point. -/
theorem trivialPointMap_naturality
    {w w' : (strictPseudofunctor (trivialMapsDiagram G F T)).CoGrothendieck} (α : w ⟶ w')
    {l m : SchemeActionLabels G (T.obj w.base)} (a : l ⟶ m) :
    (trivialPointValues G F T w.fiber).map a ≫ trivialPointMap G F T α m =
      trivialPointMap G F T α l ≫ (trivialPointValues G F T w'.fiber).map
        ((schemeActionLabelsMap G (T.map α.base)).map a) := by
  exact (Functor.whiskerRight (Functor.Fiber.fiberInclusion.map
    (show (show CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
        (T.obj w.base) from w.fiber) ⟶
      (coherentEquivariantMapsPrecomp G (trivialCoherentAction (yonedaGrp.obj G) F)
        (T.map α.base)).obj w'.fiber from α.fiber))
    (grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F)).naturality a

/-- The components of a composite arrow are the composites of the components. The composite is a
variable, so that it is never unfolded. -/
theorem trivialPointMap_comp
    {w w' w'' : (strictPseudofunctor (trivialMapsDiagram G F T)).CoGrothendieck} (α : w ⟶ w')
    (β : w' ⟶ w'') (n : w ⟶ w'') (hn : n = α ≫ β) (l : SchemeActionLabels G (T.obj w.base))
    (h : (trivialPointValues G F T w''.fiber).obj ((schemeActionLabelsMap G (T.map β.base)).obj
          ((schemeActionLabelsMap G (T.map α.base)).obj l)) =
      (trivialPointValues G F T w''.fiber).obj ((schemeActionLabelsMap G (T.map n.base)).obj l)) :
    trivialPointMap G F T n l = trivialPointMap G F T α l ≫
      trivialPointMap G F T β ((schemeActionLabelsMap G (T.map α.base)).obj l) ≫ eqToHom h :=
  trivialLabelEval_map_comp (G := G) (F := F) (T := T) α β n hn l h
    (trivialPointMap G F T n l) (trivialPointMap G F T α l)
    (trivialPointMap G F T β ((schemeActionLabelsMap G (T.map α.base)).obj l))
    HEq.rfl HEq.rfl HEq.rfl

/-- The components of an identity arrow are identities. -/
theorem trivialPointMap_id
    (w : (strictPseudofunctor (trivialMapsDiagram G F T)).CoGrothendieck)
    (l : SchemeActionLabels G (T.obj w.base)) :
    HEq (trivialPointMap G F T (𝟙 w) l) (𝟙 ((trivialPointValues G F T w.fiber).obj l)) :=
  trivialLabelEval_map_id (G := G) (F := F) (T := T) w l

end Points

end HodgeAtoms.Stack
