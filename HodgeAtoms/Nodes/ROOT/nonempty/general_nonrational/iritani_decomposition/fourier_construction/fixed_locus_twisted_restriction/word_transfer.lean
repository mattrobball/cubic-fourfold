module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chern_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes.capped.api


public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- An additive map that intertwines single caps intertwines ordered words of caps. -/
private theorem opCap_word_intertwine {J : Type*} (X Z : AffineEquivariantDMStack ℂ 1)
    (E : equivariantChowTotalModule X ≃+ equivariantChowTotalModule Z)
    (c : J → equivariantOperationalChowRing X) (c' : J → equivariantOperationalChowRing Z)
    (h : ∀ i y, E (equivariantOpCap X (c i) y) = equivariantOpCap Z (c' i) (E y))
    (p : List J) (x : equivariantChowTotalModule X) :
    E (equivariantOpCap X (p.map c).prod x) = equivariantOpCap Z (p.map c').prod (E x) := by
  have cons (W : AffineEquivariantDMStack ℂ 1) (a l : equivariantOperationalChowRing W)
      (y : equivariantChowTotalModule W) :
      equivariantOpCap W (a * l) y = equivariantOpCap W a (equivariantOpCap W l y) := by
    rw [map_mul]
    rfl
  induction p generalizing x with
  | nil => simp [map_one]
  | cons i p ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, cons, cons, h, ih]

/-- Homological restriction intertwines one first Chern cap with that of the restricted bundle, for
any operations with the given underlying classes. -/
private theorem single_cap_transfer (b : T ⟶ T) (X₀ X : AffineEquivariantDMStack ℂ 1)
    (hres : X₀.restrictGroup b = X)
    (q : X₀.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
      (stackActionQuotientSliceStack T X₀.stack X₀.action).val).action)
    (hq : IsTorsorQuotientCoconeEvaluationId T X₀.stack
      (stackActionQuotientSliceStack T X₀.stack X₀.action) X₀.action q (𝟙 _))
    (E : equivariantChowTotalModule X₀ ≃+ equivariantChowTotalModule X)
    (hE : ∀ (j l : ℤ) (z : EquivariantChowGroup X₀ j) (w : EquivariantChowGroup X l), l = j →
      HEq (equivariantChowHomologicalRestriction b X₀ j z) w →
      E (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X₀ i) j z) =
        DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) l w)
    (B : StackFiniteLocallyFreeModule (stackActionQuotient T X₀.stack X₀.action).X)
    (B' : StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
    (hB : Nonempty ((cast (congrArg (fun Z : AffineEquivariantDMStack ℂ 1 =>
        StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X) hres.symm)
          B').carrier ≅
      (stackFiniteLocallyFree_pullback
        (stackActionQuotientChangeGroupMap T b X₀.stack X₀.action q).left B).carrier))
    (c : equivariantOperationalChowRing X₀) (c' : equivariantOperationalChowRing X)
    (hc : c.val = (equivariantChowChernClass X₀ B 1).val)
    (hc' : c'.val = (equivariantChowChernClass X B' 1).val)
    (y : equivariantChowTotalModule X₀) :
    E (equivariantOpCap X₀ c y) = equivariantOpCap X c' (E y) := by
  subst hres
  rw [cast_eq] at hB
  exact bigJFixed_chern_base_change b X₀ q hq B B' hB c c' hc hc' E hE y

/-- Total homological restriction intertwines an ordered word of first Chern caps on the original
stack with the word of the corresponding bundles on the restricted stack. -/
theorem bigJFixed_word_transfer {n : ℕ} (b : T ⟶ T) (X₀ X : AffineEquivariantDMStack ℂ 1)
    (hres : X₀.restrictGroup b = X)
    (q : X₀.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
      (stackActionQuotientSliceStack T X₀.stack X₀.action).val).action)
    (hq : IsTorsorQuotientCoconeEvaluationId T X₀.stack
      (stackActionQuotientSliceStack T X₀.stack X₀.action) X₀.action q (𝟙 _))
    (E : equivariantChowTotalModule X₀ ≃+ equivariantChowTotalModule X)
    (hE : ∀ (j l : ℤ) (z : EquivariantChowGroup X₀ j) (w : EquivariantChowGroup X l), l = j →
      HEq (equivariantChowHomologicalRestriction b X₀ j z) w →
      E (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X₀ i) j z) =
        DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) l w)
    (L₀ : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X₀.stack X₀.action).X)
    (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
    (hL : ∀ i, Nonempty ((cast (congrArg (fun Z : AffineEquivariantDMStack ℂ 1 =>
        StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X) hres.symm)
          (L i)).carrier ≅
      (stackFiniteLocallyFree_pullback
        (stackActionQuotientChangeGroupMap T b X₀.stack X₀.action q).left (L₀ i)).carrier))
    (p : List (Fin n)) (x : equivariantChowTotalModule X₀) :
    let ch₀ := fun i => (⟨(equivariantChowChernClass X₀ (L₀ i) 1).val,
      Algebra.subset_adjoin (Set.mem_iUnion_of_mem (1 : ℤ)
        (SetLike.mem_coe.mpr (equivariantChowChernClass X₀ (L₀ i) 1).property))⟩ :
        equivariantOperationalChowRing X₀)
    let ch := fun i => (⟨(equivariantChowChernClass X (L i) 1).val,
      Algebra.subset_adjoin (Set.mem_iUnion_of_mem (1 : ℤ)
        (SetLike.mem_coe.mpr (equivariantChowChernClass X (L i) 1).property))⟩ :
        equivariantOperationalChowRing X)
    E (equivariantOpCap X₀ (p.map ch₀).prod x) = equivariantOpCap X (p.map ch).prod (E x) := by
  intro ch₀ ch
  exact opCap_word_intertwine X₀ X E ch₀ ch
    (fun i y => single_cap_transfer b X₀ X hres q hq E hE (L₀ i) (L i) (hL i) (ch₀ i) (ch i)
      rfl rfl y) p x

/-- The value of an additive functional on the capped source of the restricted stack, from its value
on the original word and its law for the character power. -/
theorem bigJFixed_capped_source_value {n : ℕ} (b : T ⟶ T) (X₀ X : AffineEquivariantDMStack ℂ 1)
    (hres : X₀.restrictGroup b = X)
    (q : X₀.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
      (stackActionQuotientSliceStack T X₀.stack X₀.action).val).action)
    (hq : IsTorsorQuotientCoconeEvaluationId T X₀.stack
      (stackActionQuotientSliceStack T X₀.stack X₀.action) X₀.action q (𝟙 _))
    (E : equivariantChowTotalModule X₀ ≃+ equivariantChowTotalModule X)
    (hE : ∀ (j l : ℤ) (z : EquivariantChowGroup X₀ j) (w : EquivariantChowGroup X l), l = j →
      HEq (equivariantChowHomologicalRestriction b X₀ j z) w →
      E (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X₀ i) j z) =
        DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) l w)
    (L₀ : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X₀.stack X₀.action).X)
    (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
    (hL : ∀ i, Nonempty ((cast (congrArg (fun Z : AffineEquivariantDMStack ℂ 1 =>
        StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X) hres.symm)
          (L i)).carrier ≅
      (stackFiniteLocallyFree_pullback
        (stackActionQuotientChangeGroupMap T b X₀.stack X₀.action q).left (L₀ i)).carrier))
    (k : Fin n → ℕ) (m : ℕ) (x₀ : equivariantChowTotalModule X₀)
    (x : equivariantChowTotalModule X) (hx : E x₀ = x)
    {R : Type*} [AddCommMonoid R] (Φ : equivariantChowTotalModule X₀ →+ R) (f : R → R) (a : R)
    (hchar : ∀ y : equivariantChowTotalModule X,
      y = equivariantOpCap X (((List.ofFn fun i => List.replicate (k i) i).flatten.reverse.map
        (fun i => (⟨(equivariantChowChernClass X (L i) 1).val,
          Algebra.subset_adjoin (Set.mem_iUnion_of_mem (1 : ℤ)
            (SetLike.mem_coe.mpr (equivariantChowChernClass X (L i) 1).property))⟩ :
            equivariantOperationalChowRing X))).prod) x →
      Φ (E.symm ((equivariantOpCap X (equivariantChowCoefficientMap X
        (equivariantChowCharacterGenerator (r := 1)
          (Finsupp.single (ULift.up (0 : Fin 1)) 1))) ^ m) y)) = f (Φ (E.symm y)))
    (hval : Φ (equivariantOpCap X₀
      (((List.ofFn fun i => List.replicate (k i) i).flatten.reverse.map
        (fun i => (⟨(equivariantChowChernClass X₀ (L₀ i) 1).val,
          Algebra.subset_adjoin (Set.mem_iUnion_of_mem (1 : ℤ)
            (SetLike.mem_coe.mpr (equivariantChowChernClass X₀ (L₀ i) 1).property))⟩ :
            equivariantOperationalChowRing X₀))).prod) x₀) = a) :
    Φ (E.symm (bigJFixed_capped_source X x L k m)) = f a := by
  subst hx
  rw [bigJFixed_capped_source_eq, hchar _ rfl,
    ← bigJFixed_word_transfer b X₀ X hres q hq E hE L₀ L hL _ x₀, E.symm_apply_apply, hval]

end HodgeAtoms
