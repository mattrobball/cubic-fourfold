module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
/-- The points of the group over a test of the stack. -/
local notation "Label[" T ", " F ", " x "]" =>
  Σ g, ((schemeOverStack (Grp.X T)).toBase.app ⟨op (x).base⟩).toFunctor.obj g ≅
    ((StackOver.toBase (OnBase F)).app ⟨op (x).base⟩).toFunctor.obj (x).fiber
/-- The test of the product given by a point of the group. -/
local notation "pt[" T ", " F ", " x ", " g "]" =>
  (⟨(x).base, ⟨(g).1, (x).fiber, (g).2⟩⟩ :
    (StackOver.X (groupSchemeActionProduct (Grp.X T) (OnBase F))).toSchPseudofunctor.CoGrothendieck)
/-- The group element of a point of the group. -/
local notation "elt[" F ", " x ", " g "]" =>
  sliceExtensionActionGroupPoint (F).property.1 (F).property.2 (x).base ⟨(g).1, (x).fiber, (g).2⟩

/-- Isomorphisms in a fibre of the stack of a scheme are unique. -/
theorem schemeStack_iso_unique {S V : Scheme.{u}}
    {a b : (schemeStack S).toSchPseudofunctor.obj ⟨op V⟩} (i j : a ≅ b) : i = j := by
  exact Iso.ext (HodgeAtoms.schemeStack_hom_subsingleton (S := S) ⟨op V⟩ _ _)

/-- Two points of the product of a scheme with a stack over the base with the same projections are
equal. -/
theorem actionProduct_point_ext {S : Scheme.{u}} (G : Over S) (F : StackOver S) {V : Scheme.{u}}
    (a b : (groupSchemeActionProduct G F).X.toSchPseudofunctor.obj ⟨op V⟩)
    (h₁ : ((actFst (G := G) F.toBase).app ⟨op V⟩).toFunctor.obj a =
      ((actFst (G := G) F.toBase).app ⟨op V⟩).toFunctor.obj b)
    (h₂ : ((groupSchemeActionProjectionPseudofunctor G F).app ⟨op V⟩).toFunctor.obj a =
      ((groupSchemeActionProjectionPseudofunctor G F).app ⟨op V⟩).toFunctor.obj b) : a = b := by
  obtain ⟨g, s, i⟩ := a
  obtain ⟨g', s', i'⟩ := b
  change g = g' at h₁
  change s = s' at h₂
  subst h₁ h₂
  exact congrArg _ (schemeStack_iso_unique i i')

/-- The underlying map of the group element of a point of the group. -/
theorem groupPoint_left {S : Scheme.{u}} (F : FppfSliceStack S) (T : Grp (Over S))
    (x : (OnBase F).X.toSchPseudofunctor.CoGrothendieck) (g : Label[T, F, x]) :
    (show x.fiber.1.base.left ⟶ T.X.left from
      CommaMorphism.left (show x.fiber.1.base ⟶ T.X from elt[F, x, g])) =
      eqToHom x.fiber.2 ≫ g.1.down.as := rfl

/-- The unit section of the trivial action sends a test to its point at the unit of the group. -/
theorem unitMap_point {S : Scheme.{u}} (F : FppfSliceStack S) (T : Grp (Over S))
    (x : (OnBase F).X.toSchPseudofunctor.CoGrothendieck) (g : Label[T, F, x])
    (hg : elt[F, x, g] = 1) :
    (Pseudofunctor.CoGrothendieck.map (trivialDmStackGroupAction T F).unitMap).obj x =
      pt[T, F, x, g] := by
  refine congrArg (fun a => (⟨x.base, a⟩ : (StackOver.X (groupSchemeActionProduct T.X
    (OnBase F))).toSchPseudofunctor.CoGrothendieck)) ?_
  apply actionProduct_point_ext T.X (OnBase F)
  · refine (congrArg (fun t : StackInGroupoids.Hom (OnBase F).X (schemeStack T.X.left) =>
      (t.app ⟨op x.base⟩).toFunctor.obj x.fiber)
        (trivialDmStackGroupAction T F).unitMap_fst).trans ?_
    have h := groupPoint_left F T x g
    rw [hg] at h
    obtain ⟨V, a⟩ := x
    obtain ⟨⟨⟨U, ⟨⟨⟩⟩, fU⟩, ξ⟩, hleft⟩ := a
    change U = V at hleft
    subst hleft
    have h' : (toUnit (Over.mk fU) ≫ η[T.X]).left = 𝟙 U ≫ g.1.down.as := h
    rw [Category.id_comp, Over.comp_left, Over.toUnit_left] at h'
    refine ULift.ext (Discrete.ext ?_)
    refine Eq.trans ?_ h'
    exact congrArg (fun k => k ≫ _) (Category.id_comp fU)
  · exact congrArg (fun t : StackInGroupoids.Hom (OnBase F).X (OnBase F).X =>
      (t.app ⟨op x.base⟩).toFunctor.obj x.fiber) (trivialDmStackGroupAction T F).unitMap_snd

/-- Two points of the group over a test and their product come from one point of the triple
product, by the three faces of the trivial action. -/
theorem exists_face_point {S : Scheme.{u}} (F : FppfSliceStack S) (T : Grp (Over S))
    (x : (OnBase F).X.toSchPseudofunctor.CoGrothendieck) (g h l : Label[T, F, x])
    (hl : elt[F, x, l] = elt[F, x, g] * elt[F, x, h]) :
    ∃ y : (tripDom (S := S) (G := T.X) (OnBase F).toBase).toSchPseudofunctor.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.map (trivialDmStackGroupAction T F).mulWhisker).obj y =
          pt[T, F, x, l] ∧
      (Pseudofunctor.CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp
        (trivialDmStackGroupAction T F).assoc (trivialDmStackGroupAction T F).actWhisker)).obj y =
          pt[T, F, x, g] ∧
      (Pseudofunctor.CoGrothendieck.map (trivialDmStackGroupAction T F).faceDrop).obj y =
          pt[T, F, x, h] := by
  let A := trivialDmStackGroupAction T F
  let V := x.base
  let gT : x.fiber.1.base ⟶ T.X := elt[F, x, g]
  let hT : x.fiber.1.base ⟶ T.X := elt[F, x, h]
  let lT : x.fiber.1.base ⟶ T.X := elt[F, x, l]
  have hlT : lT = lift gT hT ≫ μ[T.X] := hl
  have hV : V = x.fiber.1.base.left := x.fiber.2.symm
  let v : V ⟶ (T.X ⊗ T.X).left := eqToHom hV ≫ (lift gT hT).left
  let k : (schemeStack (T.X ⊗ T.X).left).toSchPseudofunctor.obj ⟨op V⟩ := ULift.up ⟨v⟩
  have cancel (t : Label[T, F, x]) : eqToHom hV ≫ eqToHom x.fiber.2 ≫ t.1.down.as =
      t.1.down.as := by
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have v₁ : v ≫ (fst T.X T.X).left = g.1.down.as := by
    have e : (lift gT hT).left ≫ (fst T.X T.X).left = gT.left := by
      rw [← Over.comp_left, lift_fst]
    exact (Category.assoc _ _ _).trans ((congrArg (fun k => eqToHom hV ≫ k)
      (e.trans (groupPoint_left F T x g))).trans (cancel g))
  have v₂ : v ≫ (snd T.X T.X).left = h.1.down.as := by
    have e : (lift gT hT).left ≫ (snd T.X T.X).left = hT.left := by
      rw [← Over.comp_left, lift_snd]
    exact (Category.assoc _ _ _).trans ((congrArg (fun k => eqToHom hV ≫ k)
      (e.trans (groupPoint_left F T x h))).trans (cancel h))
  have v₃ : v ≫ (μ[T.X]).left = l.1.down.as := by
    have e : (lift gT hT).left ≫ (μ[T.X]).left = lT.left := by
      rw [← Over.comp_left, hlT]
    exact (Category.assoc _ _ _).trans ((congrArg (fun k => eqToHom hV ≫ k)
      (e.trans (groupPoint_left F T x l))).trans (cancel l))
  let z := (A.schemeProdCompare.app ⟨op V⟩).toFunctor.obj k
  have z₁ : ((gSqFst (S := S) (G := T.X)).app ⟨op V⟩).toFunctor.obj z = g.1 :=
    (congrArg (fun t : StackInGroupoids.Hom (schemeStack (T.X ⊗ T.X).left) (schemeStack T.X.left) =>
      (t.app ⟨op V⟩).toFunctor.obj k) A.schemeProdCompare_fst).trans
        (ULift.ext (Discrete.ext v₁))
  have z₂ : ((gSqSnd (S := S) (G := T.X)).app ⟨op V⟩).toFunctor.obj z = h.1 :=
    (congrArg (fun t : StackInGroupoids.Hom (schemeStack (T.X ⊗ T.X).left) (schemeStack T.X.left) =>
      (t.app ⟨op V⟩).toFunctor.obj k) A.schemeProdCompare_snd).trans
        (ULift.ext (Discrete.ext v₂))
  have z₃ : (A.mulStack.app ⟨op V⟩).toFunctor.obj z = l.1 :=
    (congrArg (fun t : StackInGroupoids.Hom (schemeStack (T.X ⊗ T.X).left) (schemeStack T.X.left) =>
      (t.app ⟨op V⟩).toFunctor.obj k) A.mulStack_eq_monoidal).trans
        (ULift.ext (Discrete.ext v₃))
  let i : ((gSqToS (S := S) (G := T.X)).app ⟨op V⟩).toFunctor.obj z ≅
      ((OnBase F).toBase.app ⟨op V⟩).toFunctor.obj x.fiber :=
    eqToIso (congrArg (fun a => ((groupToBase (G := T.X)).app ⟨op V⟩).toFunctor.obj a) z₁) ≪≫ g.2
  let y : (tripDom (S := S) (G := T.X) (OnBase F).toBase).toSchPseudofunctor.obj ⟨op V⟩ :=
    ⟨z, x.fiber, i⟩
  have mk {f : StackInGroupoids.Hom (tripDom (S := S) (G := T.X) (OnBase F).toBase)
      (StackOver.X (groupSchemeActionProduct T.X (OnBase F)))} (t : Label[T, F, x])
      (h₁ : ((actFst (G := T.X) (OnBase F).toBase).app ⟨op V⟩).toFunctor.obj
        ((f.app ⟨op V⟩).toFunctor.obj y) = t.1)
      (h₂ : ((groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).app ⟨op V⟩).toFunctor.obj
        ((f.app ⟨op V⟩).toFunctor.obj y) = x.fiber) :
      (Pseudofunctor.CoGrothendieck.map f).obj ⟨V, y⟩ = pt[T, F, x, t] :=
    congrArg (fun a => (⟨V, a⟩ : (StackOver.X (groupSchemeActionProduct T.X
      (OnBase F))).toSchPseudofunctor.CoGrothendieck))
      (actionProduct_point_ext T.X (OnBase F) _ ⟨t.1, x.fiber, t.2⟩ h₁ h₂)
  refine ⟨⟨V, y⟩, mk l ?_ ?_, mk g ?_ ?_, mk h ?_ ?_⟩
  · exact (congrArg (fun t : StackInGroupoids.Hom (tripDom (S := S) (G := T.X) (OnBase F).toBase)
      (schemeStack T.X.left) => (t.app ⟨op V⟩).toFunctor.obj y) A.mulWhisker_fst).trans z₃
  · exact congrArg (fun t : StackInGroupoids.Hom (tripDom (S := S) (G := T.X) (OnBase F).toBase)
      (OnBase F).X => (t.app ⟨op V⟩).toFunctor.obj y) A.mulWhisker_snd
  · refine (congrArg (fun t : StackInGroupoids.Hom (twoFibreProductStack (groupToBase (G := T.X))
      (groupSchemeActionProduct T.X (OnBase F)).toBase) (schemeStack T.X.left) =>
        (t.app ⟨op V⟩).toFunctor.obj ((A.assoc.app ⟨op V⟩).toFunctor.obj y))
          A.actWhisker_fst).trans ?_
    exact (congrArg (fun t : StackInGroupoids.Hom (tripDom (S := S) (G := T.X) (OnBase F).toBase)
      (schemeStack T.X.left) => (t.app ⟨op V⟩).toFunctor.obj y) A.assoc_fst).trans z₁
  · refine (congrArg (fun t : StackInGroupoids.Hom (twoFibreProductStack (groupToBase (G := T.X))
      (groupSchemeActionProduct T.X (OnBase F)).toBase) (OnBase F).X =>
        (t.app ⟨op V⟩).toFunctor.obj ((A.assoc.app ⟨op V⟩).toFunctor.obj y))
          A.actWhisker_snd).trans ?_
    let r : StackInGroupoids.Hom (twoFibreProductStack (groupToBase (G := T.X))
      (groupSchemeActionProduct T.X (OnBase F)).toBase) (groupSchemeActionProduct T.X (OnBase F)).X :=
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} _ _
    let w := (r.app ⟨op V⟩).toFunctor.obj ((A.assoc.app ⟨op V⟩).toFunctor.obj y)
    refine (congrArg (fun t : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X
      (OnBase F).X => (t.app ⟨op V⟩).toFunctor.obj w)
        (trivialDmStackGroupAction_smul_eq_proj T F)).trans ?_
    exact congrArg (fun t : StackInGroupoids.Hom (tripDom (S := S) (G := T.X) (OnBase F).toBase)
      (OnBase F).X => (t.app ⟨op V⟩).toFunctor.obj y) A.assoc_snd_snd
  · exact (congrArg (fun t : StackInGroupoids.Hom (tripDom (S := S) (G := T.X) (OnBase F).toBase)
      (schemeStack T.X.left) => (t.app ⟨op V⟩).toFunctor.obj y) A.faceDrop_fst).trans z₂
  · exact congrArg (fun t : StackInGroupoids.Hom (tripDom (S := S) (G := T.X) (OnBase F).toBase)
      (OnBase F).X => (t.app ⟨op V⟩).toFunctor.obj y) A.faceDrop_snd

end HodgeAtoms
