module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_equivalence
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete

import Mathlib.Data.Fin.Tuple.Basic

public noncomputable section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

variable {S : Scheme.{u}} {C F : StackOver S}
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
set_option quotPrecheck false in
local notation "fib(" A "," V ")" => (StackOver.X A).toSchPseudofunctor.obj V
open TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Bicategory



local notation "base₀" => baseStackL S
local notation "out(" X ")" => toBaseHomL (X)

/-- Starting at the last arm, the product over the base realizes all compatible
tuples and its arrows are precisely the independent arrows on the arms. -/
theorem bigJFixed_arm_product_fibres {m : ℕ} (B : Fin (m+1) → StackOver S)
    (a : Fin (m+1) → Hom C F) (b : ∀ j, Hom (B j) F) :
    let R := bigJFixedOrderedMatching (C := B (Fin.last m)) (F := base₀)
      (fun j : Fin m => B j.castSucc) (fun _ => out(B (Fin.last m))) (fun j => out(B j.castSucc))
    let proj : ∀ j, Hom R.1 (B j) :=
      Fin.lastCases (motive := fun j => Hom R.1 (B j)) R.2.1 R.2.2
    (∀ V (c : fib(C,V)) (z : ∀ j, fib(B j,V)),
      (∀ j, pt(a j,V).obj c = pt(b j,V).obj (z j)) →
      ∃ t, pt(out(R.1),V).obj t = pt(out(C),V).obj c ∧ ∀ j, pt(proj j,V).obj t = z j) ∧
    (∀ V (t t' : fib(R.1,V)), Function.Bijective fun f : t ⟶ t' => fun j => pt(proj j,V).map f) := by
  intro R proj
  have disc : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, IsDiscrete (fib(base₀,V)) := by
    intro V
    change IsDiscrete ((schemeStack S).toSchPseudofunctor.obj V)
    exact Pseudofunctor.isDiscrete_ofPresheaf_obj.{u+1} (yoneda.obj S) V
  have product := bigJFixed_node_product (C := B (Fin.last m)) (F := base₀)
    (fun j : Fin m => B j.castSucc) (fun _ => out(B (Fin.last m))) (fun j => out(B j.castSucc)) disc
  have pl : proj (Fin.last m) = R.2.1 := by simp [proj]
  have pc : (fun j : Fin m => proj j.castSucc) = R.2.2 := by funext j; simp [proj]
  constructor
  · intro V c z he
    have eq : ∀ j, pt(out(B j),V).obj (z j) = pt(out(C),V).obj c := by
      intro j
      have wb : (b j).left.vcomp F.toBase = (B j).toBase := Over.w (b j)
      have wa : (a j).left.vcomp F.toBase = C.toBase := Over.w (a j)
      rw [toBaseHomL_left,toBaseHomL_left]
      change (((B j).toBase.app V).toFunctor.obj (z j)) = (C.toBase.app V).toFunctor.obj c
      rw [← wb,← wa]
      exact congrArg (F.toBase.app V).toFunctor.obj (he j).symm
    obtain ⟨t,⟨hl,hc⟩,_⟩ := (product V).2.1 (z (Fin.last m)) (fun j => z j.castSucc)
      (fun j => (eq (Fin.last m)).trans (eq j.castSucc).symm)
    refine ⟨t,?_,?_⟩
    · have wr : R.2.1.left.vcomp (B (Fin.last m)).toBase = R.1.toBase := Over.w R.2.1
      rw [toBaseHomL_left]
      change (R.1.toBase.app V).toFunctor.obj t = _
      rw [← wr]
      have h := (congrArg (pt(out(B (Fin.last m)),V).obj) hl).trans (eq (Fin.last m))
      rw [toBaseHomL_left] at h
      exact h
    · intro j
      induction j using Fin.lastCases with
      | last => rw [pl]; exact hl
      | cast j => rw [congrFun pc j]; exact hc j
  · intro V t t'
    let A := fun j => (pt(proj j,V).obj t ⟶ pt(proj j,V).obj t')
    apply (Function.Bijective.of_comp_iff' (Fin.snocEquiv A).symm.bijective _).mp
    change Function.Bijective (fun f : t ⟶ t' => (pt(proj (Fin.last m),V).map f,
      fun j : Fin m => pt(proj j.castSucc,V).map f))
    have h := (product V).2.2 t t'
    rw [pl]
    exact (show ∀ q : ∀ j : Fin m, Hom R.1 (B j.castSucc), q = R.2.2 →
      Function.Bijective fun f : t ⟶ t' => (pt(R.2.1,V).map f, fun j => pt(q j,V).map f)
      from fun q e => e.symm ▸ h) _ pc

end HodgeAtoms
