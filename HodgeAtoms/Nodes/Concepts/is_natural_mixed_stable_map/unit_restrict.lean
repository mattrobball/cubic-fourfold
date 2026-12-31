module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.Algebra.Polynomial.Basic
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- Restrict a unit along a base map, retaining its value at every point
whose base component factors through the map. -/
theorem naturalUnit_restrict_scheme {S E D : Scheme.{0}} (Y : StackOver S)
    (wL : E ⟶ S) (πA : D ⟶ E) :
    let YL := twoFibreProductStack Y.toBase (schemeStackMap wL)
    let YA := twoFibreProductStack Y.toBase (schemeStackMap (πA ≫ wL))
    ∀ (g : ∀ V : Scheme.{0}, YL.toSchPseudofunctor.obj ⟨op V⟩ → Γ(V, ⊤)ˣ),
      (∀ (V : Scheme.{0}) {x y : YL.toSchPseudofunctor.obj ⟨op V⟩}, (x ⟶ y) → g V x = g V y) →
      (∀ {V' V : Scheme.{0}} (k : V' ⟶ V) (x : YL.toSchPseudofunctor.obj ⟨op V⟩),
        g V' ((YL.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj x) =
          Units.map k.appTop.hom.toMonoidHom (g V x)) →
      ∃ h : ∀ V : Scheme.{0}, YA.toSchPseudofunctor.obj ⟨op V⟩ → Γ(V, ⊤)ˣ,
        (∀ {V : Scheme.{0}} {x y : YA.toSchPseudofunctor.obj ⟨op V⟩}, (x ⟶ y) → h V x = h V y) ∧
        (∀ {V' V : Scheme.{0}} (k : V' ⟶ V) (x : YA.toSchPseudofunctor.obj ⟨op V⟩),
          h V' ((YA.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj x) =
            Units.map k.appTop.hom.toMonoidHom (h V x)) ∧
        ∀ (V : Scheme.{0}) (x : YL.toSchPseudofunctor.obj ⟨op V⟩) (b : V ⟶ D),
          x.snd.down.as = b ≫ πA →
          ∃ y : YA.toSchPseudofunctor.obj ⟨op V⟩, y.snd = ⟨⟨b⟩⟩ ∧ h V y = g V x := by
  intro YL YA g gnat gpull
  let wA := πA ≫ wL
  have schemeStackMap_obj : ∀ {U W : Scheme.{0}} (f : U ⟶ W) (V : Scheme.{0})
      (x : (schemeStack U).toSchPseudofunctor.obj ⟨op V⟩),
      ((schemeStackMap f).app ⟨op V⟩).toFunctor.obj x = ⟨⟨x.down.as ≫ f⟩⟩ := fun f V x =>
    schemeStackMap_app_obj_point f (b := op V) x.down.as
  let toYLObj (V : Scheme.{0}) (p : YA.toSchPseudofunctor.obj ⟨op V⟩) :
      YL.toSchPseudofunctor.obj ⟨op V⟩ :=
    { fst := p.fst
      snd := ⟨⟨p.snd.down.as ≫ πA⟩⟩
      iso := p.iso ≪≫ eqToIso (by
        have h1 := schemeStackMap_obj wA V p.snd
        have h2 := schemeStackMap_obj wL V ⟨⟨p.snd.down.as ≫ πA⟩⟩
        exact h1.trans ((congrArg (fun k => (⟨⟨k⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op V⟩))
          (Category.assoc _ _ _).symm).trans h2.symm)) }
  have toYL_map : ∀ {V : Scheme.{0}} {p q : YA.toSchPseudofunctor.obj ⟨op V⟩} (m : p ⟶ q),
      g V (toYLObj V p) = g V (toYLObj V q) := by
    intro V p q m
    have hsnd : p.snd.down.as = q.snd.down.as := Discrete.eq_of_hom m.snd
    let m' : toYLObj V p ⟶ toYLObj V q :=
      { fst := m.fst
        snd := Discrete.eqToHom (congrArg (· ≫ πA) hsnd)
        w := Discrete.hom_eq }
    exact gnat V m'
  have toYL_pull : ∀ {V' V : Scheme.{0}} (k : V' ⟶ V) (p : YA.toSchPseudofunctor.obj ⟨op V⟩),
      g V' (toYLObj V' ((YA.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj p)) =
        Units.map k.appTop.hom.toMonoidHom (g V (toYLObj V p)) := by
    intro V' V k p
    rw [← gpull k (toYLObj V p)]
    let lhs := toYLObj V' ((YA.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj p)
    let rhs := (YL.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj (toYLObj V p)
    have hsnd : lhs.snd = rhs.snd := by
      apply ULift.ext; apply Discrete.ext
      exact Category.assoc k p.snd.down.as πA
    let e : lhs ⟶ rhs :=
      { fst := 𝟙 lhs.fst
        snd := eqToHom hsnd
        w := Discrete.hom_eq }
    exact gnat V' e
  refine ⟨fun V p => g V (toYLObj V p), toYL_map, toYL_pull, ?_⟩
  intro V x b hb
  let y : YA.toSchPseudofunctor.obj ⟨op V⟩ :=
    { fst := x.fst
      snd := ⟨⟨b⟩⟩
      iso := x.iso ≪≫ eqToIso (by
        rw [schemeStackMap_obj wL V x.snd, schemeStackMap_obj (πA ≫ wL) V ⟨⟨b⟩⟩]
        simp only [hb, Category.assoc]
        rfl) }
  refine ⟨y, rfl, gnat V ?_⟩
  exact ⟨𝟙 x.fst, Discrete.eqToHom hb.symm, Discrete.hom_eq⟩

end HodgeAtoms.Stack
