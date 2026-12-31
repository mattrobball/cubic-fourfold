module

public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_category
import all HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_category
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app

/-!
# API for the square category of a morphism of algebraic spaces

A constructor for objects of `Sq(c)` from a morphism of algebraic spaces lying over `c`, and its
first projection.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- The square of `Sq(c)` with source chart `B`, target chart `V` and underlying morphism of
algebraic spaces `s`, from the equation `v_V ∘ s = c ∘ v_B` of presheaf maps. -/
noncomputable def inverseImageSquareMk {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object))
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object))
    (s : B.object.V ⟶ V.object.V)
    (h : s.hom ≫ homOfStrongTrans V.object.v = homOfStrongTrans B.object.v ≫ c.hom) :
    (inverseImageSquareCategory X₁ X₂ c).1 :=
  ⟨Comma.mk B V s, fun T x => by
    have happ := congr_arg (fun f => (f.app T) x) h
    simp only [NatTrans.comp_app, types_comp_apply] at happ
    rw [homOfStrongTrans_app, homOfStrongTrans_app] at happ
    exact happ⟩

/-- The first projection of `Sq(c)` sends `inverseImageSquareMk c B V s h` to `B`. -/
theorem inverseImageSquareMk_fst {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object))
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object))
    (s : B.object.V ⟶ V.object.V)
    (h : s.hom ≫ homOfStrongTrans V.object.v = homOfStrongTrans B.object.v ≫ c.hom) :
    (inverseImageSquareCategory X₁ X₂ c).2.1.obj (inverseImageSquareMk c B V s h) = B := by
  rfl

/-- The comma left of `inverseImageSquareMk c B V s h` is the source chart `B`. -/
theorem inverseImageSquareMk_left {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object))
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object))
    (s : B.object.V ⟶ V.object.V)
    (h : s.hom ≫ homOfStrongTrans V.object.v = homOfStrongTrans B.object.v ≫ c.hom) :
    (inverseImageSquareMk c B V s h).obj.left = B := by
  rfl

/-- The comma right of `inverseImageSquareMk c B V s h` is the target chart `V`. -/
theorem inverseImageSquareMk_right {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object))
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object))
    (s : B.object.V ⟶ V.object.V)
    (h : s.hom ≫ homOfStrongTrans V.object.v = homOfStrongTrans B.object.v ≫ c.hom) :
    (inverseImageSquareMk c B V s h).obj.right = V := by
  rfl

/-- A morphism from `inverseImageSquareMk c B V s h` to a square `T`, from a site arrow
on the source charts and a site arrow on the target charts which commute with the
underlying maps of algebraic spaces. -/
noncomputable def inverseImageSquareHomMk {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)}
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {s : B.object.V ⟶ V.object.V}
    {h : s.hom ≫ homOfStrongTrans V.object.v = homOfStrongTrans B.object.v ≫ c.hom}
    {T : (inverseImageSquareCategory X₁ X₂ c).1}
    (f₁ : B ⟶ T.obj.left) (f₂ : V ⟶ T.obj.right)
    (w : EtaleSiteHom.φ f₁.hom ≫ T.obj.hom = s ≫ EtaleSiteHom.φ f₂.hom) :
    inverseImageSquareMk c B V s h ⟶ T :=
  ObjectProperty.homMk (CommaMorphism.mk f₁ f₂ w)

/-- A morphism between two squares built by `inverseImageSquareMk`, from site arrows on
the source and target charts that commute with the underlying maps of algebraic spaces.
The commutativity hypothesis is stated with the constructing maps `s` and `s'`, so callers
never need the sealed comma projections of either square. -/
noncomputable def inverseImageSquareHomMkBetween {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {B B' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)}
    {V V' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {s : B.object.V ⟶ V.object.V}
    {s' : B'.object.V ⟶ V'.object.V}
    {h : s.hom ≫ homOfStrongTrans V.object.v = homOfStrongTrans B.object.v ≫ c.hom}
    {h' : s'.hom ≫ homOfStrongTrans V'.object.v = homOfStrongTrans B'.object.v ≫ c.hom}
    (f₁ : B ⟶ B') (f₂ : V ⟶ V')
    (w : EtaleSiteHom.φ f₁.hom ≫ s' = s ≫ EtaleSiteHom.φ f₂.hom) :
    inverseImageSquareMk c B V s h ⟶ inverseImageSquareMk c B' V' s' h' :=
  ObjectProperty.homMk (CommaMorphism.mk f₁ f₂ (by
    change EtaleSiteHom.φ f₁.hom ≫ s' = s ≫ EtaleSiteHom.φ f₂.hom
    exact w))

/-- The first projection of `inverseImageSquareHomMk c f₁ f₂ w`, transported along
`inverseImageSquareMk_fst`, is `f₁`. -/
theorem inverseImageSquareHomMk_fst_map {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)}
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {s : B.object.V ⟶ V.object.V}
    {h : s.hom ≫ homOfStrongTrans V.object.v = homOfStrongTrans B.object.v ≫ c.hom}
    {T : (inverseImageSquareCategory X₁ X₂ c).1}
    (f₁ : B ⟶ T.obj.left) (f₂ : V ⟶ T.obj.right)
    (w : EtaleSiteHom.φ f₁.hom ≫ T.obj.hom = s ≫ EtaleSiteHom.φ f₂.hom) :
    (inverseImageSquareCategory X₁ X₂ c).2.1.map (inverseImageSquareHomMk c f₁ f₂ w) =
      eqToHom (inverseImageSquareMk_fst c B V s h) ≫ f₁ :=
  (Category.id_comp f₁).symm

/-- The second projection of `Sq(c)` sends `inverseImageSquareMk c B V s h` to `V`. -/
theorem inverseImageSquareMk_snd {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object))
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object))
    (s : B.object.V ⟶ V.object.V)
    (h : s.hom ≫ homOfStrongTrans V.object.v = homOfStrongTrans B.object.v ≫ c.hom) :
    (inverseImageSquareCategory X₁ X₂ c).2.2.obj (inverseImageSquareMk c B V s h) = V := by
  rfl

/-- The second projection of `inverseImageSquareHomMk c f₁ f₂ w`, transported along
`inverseImageSquareMk_snd`, is `f₂`. -/
theorem inverseImageSquareHomMk_snd_map {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)}
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {s : B.object.V ⟶ V.object.V}
    {h : s.hom ≫ homOfStrongTrans V.object.v = homOfStrongTrans B.object.v ≫ c.hom}
    {T : (inverseImageSquareCategory X₁ X₂ c).1}
    (f₁ : B ⟶ T.obj.left) (f₂ : V ⟶ T.obj.right)
    (w : EtaleSiteHom.φ f₁.hom ≫ T.obj.hom = s ≫ EtaleSiteHom.φ f₂.hom) :
    (inverseImageSquareCategory X₁ X₂ c).2.2.map (inverseImageSquareHomMk c f₁ f₂ w) =
      eqToHom (inverseImageSquareMk_snd c B V s h) ≫ f₂ :=
  (Category.id_comp f₂).symm

/-- The first projection of `inverseImageSquareHomMkBetween` is `f₁` after transport
along `inverseImageSquareMk_fst` on source and target. -/
theorem inverseImageSquareHomMkBetween_fst_map {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {B B' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)}
    {V V' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {s : B.object.V ⟶ V.object.V}
    {s' : B'.object.V ⟶ V'.object.V}
    {h : s.hom ≫ homOfStrongTrans V.object.v = homOfStrongTrans B.object.v ≫ c.hom}
    {h' : s'.hom ≫ homOfStrongTrans V'.object.v = homOfStrongTrans B'.object.v ≫ c.hom}
    (f₁ : B ⟶ B') (f₂ : V ⟶ V')
    (w : EtaleSiteHom.φ f₁.hom ≫ s' = s ≫ EtaleSiteHom.φ f₂.hom) :
    (inverseImageSquareCategory X₁ X₂ c).2.1.map
        (inverseImageSquareHomMkBetween c f₁ f₂ w) =
      eqToHom (inverseImageSquareMk_fst c B V s h) ≫ f₁ ≫
        eqToHom (inverseImageSquareMk_fst c B' V' s' h').symm :=
  (Category.comp_id f₁).symm.trans (Category.id_comp _).symm

/-- The second projection of `inverseImageSquareHomMkBetween` is `f₂` after transport
along `inverseImageSquareMk_snd` on source and target. -/
theorem inverseImageSquareHomMkBetween_snd_map {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {B B' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)}
    {V V' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {s : B.object.V ⟶ V.object.V}
    {s' : B'.object.V ⟶ V'.object.V}
    {h : s.hom ≫ homOfStrongTrans V.object.v = homOfStrongTrans B.object.v ≫ c.hom}
    {h' : s'.hom ≫ homOfStrongTrans V'.object.v = homOfStrongTrans B'.object.v ≫ c.hom}
    (f₁ : B ⟶ B') (f₂ : V ⟶ V')
    (w : EtaleSiteHom.φ f₁.hom ≫ s' = s ≫ EtaleSiteHom.φ f₂.hom) :
    (inverseImageSquareCategory X₁ X₂ c).2.2.map
        (inverseImageSquareHomMkBetween c f₁ f₂ w) =
      eqToHom (inverseImageSquareMk_snd c B V s h) ≫ f₂ ≫
        eqToHom (inverseImageSquareMk_snd c B' V' s' h').symm :=
  (Category.comp_id f₂).symm.trans (Category.id_comp _).symm

/-- A morphism from a square `T` to `inverseImageSquareMk c B V s h`, from a site arrow
on the source charts and a site arrow on the target charts which commute with the
underlying maps of algebraic spaces. -/
noncomputable def inverseImageSquareHomMkTo {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)}
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {s : B.object.V ⟶ V.object.V}
    {h : s.hom ≫ homOfStrongTrans V.object.v = homOfStrongTrans B.object.v ≫ c.hom}
    {T : (inverseImageSquareCategory X₁ X₂ c).1}
    (f₁ : T.obj.left ⟶ B) (f₂ : T.obj.right ⟶ V)
    (w : EtaleSiteHom.φ f₁.hom ≫ s = T.obj.hom ≫ EtaleSiteHom.φ f₂.hom) :
    T ⟶ inverseImageSquareMk c B V s h :=
  ObjectProperty.homMk (CommaMorphism.mk f₁ f₂ w)

/-- The first projection of `inverseImageSquareHomMkTo c f₁ f₂ w`, followed by the
transport along `inverseImageSquareMk_fst`, is `f₁`. -/
theorem inverseImageSquareHomMkTo_fst_map {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)}
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {s : B.object.V ⟶ V.object.V}
    {h : s.hom ≫ homOfStrongTrans V.object.v = homOfStrongTrans B.object.v ≫ c.hom}
    {T : (inverseImageSquareCategory X₁ X₂ c).1}
    (f₁ : T.obj.left ⟶ B) (f₂ : T.obj.right ⟶ V)
    (w : EtaleSiteHom.φ f₁.hom ≫ s = T.obj.hom ≫ EtaleSiteHom.φ f₂.hom) :
    (inverseImageSquareCategory X₁ X₂ c).2.1.map (inverseImageSquareHomMkTo c f₁ f₂ w) ≫
        eqToHom (inverseImageSquareMk_fst c B V s h) = f₁ :=
  Category.comp_id f₁

/-- The second projection of `inverseImageSquareHomMkTo c f₁ f₂ w`, followed by the
transport along `inverseImageSquareMk_snd`, is `f₂`. -/
theorem inverseImageSquareHomMkTo_snd_map {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)}
    {V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)}
    {s : B.object.V ⟶ V.object.V}
    {h : s.hom ≫ homOfStrongTrans V.object.v = homOfStrongTrans B.object.v ≫ c.hom}
    {T : (inverseImageSquareCategory X₁ X₂ c).1}
    (f₁ : T.obj.left ⟶ B) (f₂ : T.obj.right ⟶ V)
    (w : EtaleSiteHom.φ f₁.hom ≫ s = T.obj.hom ≫ EtaleSiteHom.φ f₂.hom) :
    (inverseImageSquareCategory X₁ X₂ c).2.2.map (inverseImageSquareHomMkTo c f₁ f₂ w) ≫
        eqToHom (inverseImageSquareMk_snd c B V s h) = f₂ :=
  Category.comp_id f₂

/-- The first projection of `Sq(c)` sends a morphism to its first comma component. -/
theorem inverseImageSquareFst_map_hom_left {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {S T : (inverseImageSquareCategory X₁ X₂ c).1} (m : S ⟶ T) :
    (inverseImageSquareCategory X₁ X₂ c).2.1.map m = m.hom.left := rfl

/-- The second projection of `Sq(c)` sends a morphism to its second comma component. -/
theorem inverseImageSquareSnd_map_hom_right {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {S T : (inverseImageSquareCategory X₁ X₂ c).1} (m : S ⟶ T) :
    (inverseImageSquareCategory X₁ X₂ c).2.2.map m = m.hom.right := rfl

/-- Two morphisms of `Sq(c)` are equal if their images under both projections
are equal. -/
theorem inverseImageSquareHom_ext {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {S T : (inverseImageSquareCategory X₁ X₂ c).1} {m n : S ⟶ T}
    (h1 : (inverseImageSquareCategory X₁ X₂ c).2.1.map m =
      (inverseImageSquareCategory X₁ X₂ c).2.1.map n)
    (h2 : (inverseImageSquareCategory X₁ X₂ c).2.2.map m =
      (inverseImageSquareCategory X₁ X₂ c).2.2.map n) : m = n := by
  apply ObjectProperty.hom_ext
  apply CommaMorphism.ext
  · exact h1
  · exact h2

end HodgeAtoms.Stack
