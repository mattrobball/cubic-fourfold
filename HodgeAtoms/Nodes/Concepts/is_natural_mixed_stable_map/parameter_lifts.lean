module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

/-- The total projection of a product with a scheme is faithful, lifts precisely
the parameter-preserving arrows and realizes every choice of parameter. -/
theorem total_parameter_lifts {S : Scheme.{u}} {M : StackOver S} {P : StackInGroupoids.{u}}
    (U : Over S) (p : StackInGroupoids.Hom P M.X) (b : StackInGroupoids.Hom P (schemeStack U.left))
    (e : (p ≫ M.toBase : P.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      b ≫ schemeStackMap U.hom)
    (sq : IsTwoCartesianWithCell M.toBase (schemeStackMap U.hom) p b e) :
    let L := map p
    let s : ∀ x : P.toSchPseudofunctor.CoGrothendieck, x.base ⟶ U.left :=
      fun x => ((map b).obj x).fiber.down.as
    L.Faithful ∧
    (∀ x, s x ≫ U.hom = M.str (L.obj x).fiber) ∧
    (∀ {x y : P.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y), f.base ≫ s y = s x) ∧
    (∀ {x y} (f : L.obj x ⟶ L.obj y), f.base ≫ s y = s x → ∃ g : x ⟶ y, L.map g = f) ∧
    ∀ (a : M.X.toSchPseudofunctor.CoGrothendieck) (u : a.base ⟶ U.left),
      u ≫ U.hom = M.str a.fiber → ∃ (x : P.toSchPseudofunctor.CoGrothendieck)
        (i : L.obj x ≅ a), i.hom.base ≫ u = s x := by
  intro L s
  obtain ⟨faith, full, ess⟩ := isTwoCartesianWithCell_iff_points.mp sq
  refine ⟨⟨?_⟩, fun x => ?_, fun f => ?_, ?_, ?_⟩
  · intro x y f g h
    rcases f with ⟨a, f⟩
    rcases g with ⟨c, g⟩
    have hac : a = c := congrArg (fun z => z.base) h
    subst c
    have hf := Hom.congr h
    simp only [eqToHom_refl, Category.comp_id] at hf
    let i := (Cat.Hom.toNatIso (p.naturality a.op.toLoc)).app y.fiber
    have hfg : (p.app ⟨op x.base⟩).toFunctor.map f ≫ i.hom =
        (p.app ⟨op x.base⟩).toFunctor.map g ≫ i.hom := hf
    have he := faith _ _ _ f g ((cancel_mono i.hom).mp hfg) Discrete.hom_eq
    cases he
    rfl
  · exact (hom_eq (yoneda.obj S) (T := x.base) ((e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)).symm
  · exact ((map b).map f).fiber.eq.symm
  · intro x y f h
    rcases f with ⟨a, f⟩
    let z := (P.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y.fiber
    let i := (Cat.Hom.toNatIso (p.naturality a.op.toLoc)).app y.fiber
    have hz : s x = ((b.app ⟨op x.base⟩).toFunctor.obj z).down.as :=
      h.symm.trans ((b.naturality a.op.toLoc).hom.toNatTrans.app y.fiber).eq.symm
    let k : (b.app ⟨op x.base⟩).toFunctor.obj x.fiber ⟶ (b.app ⟨op x.base⟩).toFunctor.obj z :=
      eqToHom (congrArg (fun g => ULift.up (Discrete.mk g)) hz)
    obtain ⟨m, hm, _⟩ := full ⟨op x.base⟩ x.fiber z (f ≫ i.inv) k Discrete.hom_eq
    refine ⟨⟨a, m⟩, ?_⟩
    have eq : (p.app ⟨op x.base⟩).toFunctor.map m ≫ i.hom = f := by
      rw [hm, Category.assoc, i.inv_hom_id]
      exact Category.comp_id f
    exact congrArg (fun l => (⟨a, l⟩ : L.obj x ⟶ L.obj y)) eq
  · intro a u hu
    let z : (schemeStack U.left).toSchPseudofunctor.obj ⟨op a.base⟩ := ⟨⟨u⟩⟩
    let k : (M.toBase.app ⟨op a.base⟩).toFunctor.obj a.fiber ⟶
        ((schemeStackMap U.hom).app ⟨op a.base⟩).toFunctor.obj z :=
      eqToHom (congrArg (fun g => ULift.up (Discrete.mk g)) hu.symm)
    obtain ⟨x, f, g, _⟩ := ess ⟨op a.base⟩ a.fiber z k
    have : IsIso f := IsGroupoid.all_isIso f
    refine ⟨⟨a.base, x⟩, (ι M.X.toSchPseudofunctor a.base).mapIso (asIso f), ?_⟩
    exact (Category.id_comp u).trans g.eq.symm

end HodgeAtoms.Stack
