module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.orbit_nonconstant_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stackLine_fixed_torsion_weight_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stackLine_field_ne_zero

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Q : StackInGroupoids.{u}}

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "fib" K:max => Q.toSchPseudofunctor.obj (LocallyDiscrete.mk (op (pt K)))
local notation "tot" => Q.toSchPseudofunctor.CoGrothendieck
local notation "ringQ" => TauCeti.SheafOfModules.ringCatSheaf
  (StackBigFlatSite.structureSheaf Q.toSchPseudofunctor Q.isGroupoid)

/-- Either a comparison of infinite character order and finite marked order,
or a nonconstant function of the framed orbit, suffices for the scalar criterion. -/
theorem stackLine_orbit_scalar_of_cases (P L : StackFiniteLocallyFreeModule Q)
    {K : Type u} [Field K] (x : fib K)
    (hP : ∀ s, (P.pullback ⟨pt K,x⟩).rank s = 1)
    (hL : ∀ s, (L.pullback ⟨pt K,x⟩).rank s = 1)
    (b : P.carrier.val.obj (op (⟨pt K, x⟩ : tot))) (hb : b ≠ 0)
    (v : L.carrier.val.obj (op (⟨pt K, x⟩ : tot))) (hv : v ≠ 0)
    (a : ℤ) (ha : a ≠ 0)
    (htrans : ∀ (F : Type u) [Field F] (z : fib F)
      (f g : (⟨pt F,z⟩ : tot) ⟶ ⟨pt K,x⟩),
      ∃ u : ((ringQ).obj.obj (op (⟨pt F,z⟩ : tot)))ˣ,
        P.carrier.val.map g.op b = (u ^ a).val • P.carrier.val.map f.op b ∧
        L.carrier.val.map g.op v = u.val • L.carrier.val.map f.op v)
    (hcases :
      (∃ (F : Type u) (iF : Field F),
        letI : Field F := iF
        ∃ (z : fib F) (f g : (⟨pt F,z⟩ : tot) ⟶ ⟨pt K,x⟩) (t : Fˣ) (r : F) (m : ℕ),
          (∀ j : ℤ, t ^ j = 1 → j = 0) ∧ m ≠ 0 ∧ r ^ m = 1 ∧
          L.carrier.val.map g.op v = specSectionScalar (Q := Q) z t.val • L.carrier.val.map f.op v ∧
          P.carrier.val.map g.op b = specSectionScalar (Q := Q) z r • P.carrier.val.map f.op b) ∨
      (∃ (y : fib (RatFunc K)) (δ : (⟨pt (RatFunc K),y⟩ : tot) ⟶ ⟨pt K,x⟩)
        (d : RatFunc K),
        δ.base = Spec.map (CommRingCat.ofHom (RatFunc.C : K →+* RatFunc K)) ∧
        (∀ c, d ≠ RatFunc.C c) ∧
        let v' := specSectionScalar (Q := Q) y RatFunc.X • L.carrier.val.map δ.op v
        ∀ (F : Type u) [Field F] (z : fib F)
          (p q : (⟨pt F,z⟩ : tot) ⟶ ⟨pt (RatFunc K),y⟩),
          L.carrier.val.map p.op v' = L.carrier.val.map q.op v' →
          (ringQ).obj.map p.op (specSectionScalar (Q := Q) y d) =
            (ringQ).obj.map q.op (specSectionScalar (Q := Q) y d))) :
    ∃ (n : ℕ) (c : K), 0 < n ∧ c ≠ 0 ∧
      ∀ (F : Type u) [Field F] (z : fib F) (f g : (⟨pt F, z⟩ : tot) ⟶ ⟨pt K, x⟩),
        ∃ l r : K →+* F, ∃ T : Fˣ,
          f.base = Spec.map (CommRingCat.ofHom l) ∧ g.base = Spec.map (CommRingCat.ofHom r) ∧
          L.carrier.val.map g.op v = specSectionScalar (Q := Q) z T.val • L.carrier.val.map f.op v ∧
          l c * T.val ^ n = r c := by
  rcases hcases with hfix | ⟨y,δ,d,hδ,hd,he⟩
  · obtain ⟨F,iF,fix⟩ := hfix
    letI : Field F := iF
    obtain ⟨z,f,g,t,r,m,ht,hm,hr,hv',hb'⟩ := fix
    obtain ⟨u,hp,hl⟩ := htrans F z f g
    exact (ha (stackLine_fixed_torsion_weight_zero P L x z hP hL b hb v hv f g a u hp hl
      t ht r m hm hr hv' hb')).elim
  · obtain ⟨n,c,hn,hc,h⟩ := orbit_nonconstant_scalar L δ hδ v _ rfl
      (fun _ _ z f => stackLine_field_ne_zero L x z hL v hv f) d hd he
    refine ⟨n,c,hn,hc,?_⟩
    intro F _ z f g
    obtain ⟨u,_,hu⟩ := htrans F z f g
    exact h F z f g u hu

end HodgeAtoms.Stack
