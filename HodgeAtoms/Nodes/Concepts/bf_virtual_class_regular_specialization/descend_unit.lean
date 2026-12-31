module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».chow.stack_function_field.api
import HodgeAtoms.Nodes.«def».stack_layer.generate_singleton_mem_fppf
import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleGlobalFunctions
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Compatible local units on covers of reduced tests over a point give
a unique stack rational unit, with the prescribed pullbacks on every test. -/
theorem regularSpecialization_descendUnit (X : StackInGroupoids.{0}) (ξ : StackPoints X) :
    let A := {a : (T : Scheme.{0}) × X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}
    ∀ (U : A → Scheme.{0}) (p : ∀ a : A, U a ⟶ a.1.1),
      (∀ a, Etale (p a)) → (∀ a, Surjective (p a)) →
      ∀ (v : ∀ a, Γ(U a, ⊤)ˣ),
      (∀ (a b : A) (g : b.1.1 ⟶ a.1.1),
        Nonempty (b.1.2 ≅ (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a.1.2) →
        ∀ (Z : Scheme.{0}) (i : Z ⟶ U b) (j : Z ⟶ U a),
        i ≫ p b ≫ g = j ≫ p a →
          Units.map i.appTop.hom.toMonoidHom (v b) = Units.map j.appTop.hom.toMonoidHom (v a)) →
      ∃! f : (functionField X ξ)ˣ, ∀ a : A, (p a).appTop (f.val.1 a) = (v a).val := by
  classical
  intro A U p hp hs v hv
  letI : ∀ a, Etale (p a) := hp
  letI : ∀ a, Surjective (p a) := hs
  have glue (w : ∀ a, Γ(U a, ⊤))
      (hw : ∀ (a b : A) (g : b.1.1 ⟶ a.1.1),
        Nonempty (b.1.2 ≅ (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a.1.2) →
        ∀ (Z : Scheme.{0}) (i : Z ⟶ U b) (j : Z ⟶ U a),
        i ≫ p b ≫ g = j ≫ p a → i.appTop (w b) = j.appTop (w a)) :
      ∃ f : functionField X ξ, ∀ a : A, (p a).appTop (f.1 a) = w a := by
    have aux (a : A) : ∃ s : Γ(a.1.1, ⊤), (p a).appTop s = w a := by
      have h := Stacks.Sites.isSheaf_fpqcTopology_globalSections.isSheafFor
        (Presieve.singleton (p a)) (Scheme.fppfTopology_le_fpqcTopology _
          (generate_singleton_mem_fppf (p a)))
      apply (Presieve.isSheafFor_singleton.mp h (w a) ?_).exists
      intro Z i j e
      exact hw a a (𝟙 _) ⟨(Cat.Hom.toNatIso
        (X.toSchPseudofunctor.mapId (.mk (op a.1.1)))).symm.app _⟩ Z i j
        (by rw [Category.comp_id, e])
    choose s eq using aux
    refine ⟨⟨s, (mem_functionField_iff X ξ s).mpr ?_⟩, eq⟩
    intro a b g h
    let i := pullback.fst (p b ≫ g) (p a)
    let j := pullback.snd (p b ≫ g) (p a)
    apply Stacks.AlgebraicGeometry.Scheme.Hom.appTop_injective_of_flat_of_surjective (p b)
    apply Stacks.AlgebraicGeometry.Scheme.Hom.appTop_injective_of_flat_of_surjective i
    have comm : i ≫ p b ≫ g = j ≫ p a := pullback.condition
    have e := hw a b g h _ i j comm
    rw [← eq a, ← eq b] at e
    refine e.trans ?_
    have ee := congrArg (fun l => Scheme.Hom.appTop l (s a)) comm.symm
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at ee
    exact ee
  obtain ⟨s, h⟩ := glue (fun a => (v a).val)
    (fun a b g e Z i j h => congrArg Units.val (hv a b g e Z i j h))
  obtain ⟨t, k⟩ := glue (fun a => ((v a)⁻¹).val)
    (fun a b g e Z i j h => congrArg (fun u => (u⁻¹).val) (hv a b g e Z i j h))
  have hst : s * t = 1 := by
    apply Subtype.ext
    funext a
    change s.1 a * t.1 a = 1
    apply Stacks.AlgebraicGeometry.Scheme.Hom.appTop_injective_of_flat_of_surjective (p a)
    rw [map_mul, map_one, h, k, Units.mul_inv]
  refine ⟨⟨s, t, hst, (mul_comm t s).trans hst⟩, h, ?_⟩
  intro u hu
  apply Units.ext
  apply Subtype.ext
  funext a
  exact Stacks.AlgebraicGeometry.Scheme.Hom.appTop_injective_of_flat_of_surjective
    (p a) ((hu a).trans (h a).symm)

end HodgeAtoms.Stack
