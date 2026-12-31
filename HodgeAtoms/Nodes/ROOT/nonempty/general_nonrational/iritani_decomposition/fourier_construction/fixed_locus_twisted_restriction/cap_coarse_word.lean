module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_factor_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_target
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "real" => complexAlgebraicSpaceRealization

/-- Algebraic agreement of all marked evaluations gives the same ordered
polynomial after pulling the fixed and tower words to the common component. -/
theorem bigJFixed_cap_coarse_word {G F Q : StackOver S}
    (hg : IsSeparatedDMFiniteType G) (hf : IsSeparatedDMFiniteType F) (hq : IsSeparatedDMFiniteType Q)
    (g : StackOver.Hom G F) (i : StackOver.Hom G Q)
    {A B C : Over (AlgSpace.ofScheme.obj S)}
    (a : StackOver.Hom G (StackOver.ofAlgSpace A))
    (ha : coarseModuliSpaceDMStack G hg.1 hg.2.1 hg.2.2 A.left a.left)
    (b : StackOver.Hom F (StackOver.ofAlgSpace B))
    (hb : coarseModuliSpaceDMStack F hf.1 hf.2.1 hf.2.2 B.left b.left)
    (c : StackOver.Hom Q (StackOver.ofAlgSpace C))
    (hc : coarseModuliSpaceDMStack Q hq.1 hq.2.1 hq.2.2 C.left c.left)
    (u : A ⟶ B) (hu : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.left.vcomp (Stack.ofPresheafHom u.left.hom)) (g.left.vcomp b.left)))
    (v : A ⟶ C) (hv : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.left.vcomp (Stack.ofPresheafHom v.left.hom)) (i.left.vcomp c.left)))
    (Y : Over S) [MulAction ℂˣ (ComplexPoint Y)] [ContinuousSMul ℂˣ (ComplexPoint Y)]
    {n : ℕ} (p : Fin (n+1) → StackOver.Hom F Rep(Y)) (q : Fin (n+1) → StackOver.Hom Q Rep(Y))
    (eq : ∀ l V x, (pt(p l,V).obj (pt(g,V).obj x)).down.as = (pt(q l,V).obj (pt(i,V).obj x)).down.as) :
    let U := (real).obj A
    let V := (real).obj B
    let W := (real).obj C
    letI : MulAction ℂˣ U := Action.instMulAction (Action.trivial (V := Type) ℂˣ U)
    letI : ContinuousSMul ℂˣ U := trivialTorusAction_continuousSMul U
    letI : MulAction ℂˣ V := Action.instMulAction (Action.trivial (V := Type) ℂˣ V)
    letI : ContinuousSMul ℂˣ V := trivialTorusAction_continuousSMul V
    letI : MulAction ℂˣ W := Action.instMulAction (Action.trivial (V := Type) ℂˣ W)
    letI : ContinuousSMul ℂˣ W := trivialTorusAction_continuousSMul W
    let j := (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)).symm.toContinuousMap
    let evF := fun l => j.comp ((real).map (coarseModuliFactorOver hf b hb (p l)).val).hom
    let evQ := fun l => j.comp ((real).map (coarseModuliFactorOver hq c hc (q l)).val).hom
    ∀ (hp : ∀ l (t : ℂˣ) (x : V), evF l (t • x) = t • evF l x)
      (hq' : ∀ l (t : ℂˣ) (x : W), evQ l (t • x) = t • evQ l x)
      (β : Fin n → BorelCohomologyRing (ComplexPoint Y) ℂ) (z : BorelCohomologyRing (ComplexPoint Y) ℂ),
    let r := fun l y => (borelTrivialActionPolynomialEquiv V (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) (evF l) (hp l) y)
    let s := fun l y => (borelTrivialActionPolynomialEquiv W (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) (evQ l) (hq' l) y)
    ((List.ofFn fun l => r l.castSucc (β l)).prod * r (Fin.last n) z).map
      (ordinaryCohomologyPullback ℂ ((real).map u).hom).toRingHom =
    ((List.ofFn fun l => s l.castSucc (β l)).prod * s (Fin.last n) z).map
      (ordinaryCohomologyPullback ℂ ((real).map v).hom).toRingHom := by
  intro U V W
  let : MulAction ℂˣ U := Action.instMulAction (Action.trivial (V := Type) ℂˣ U)
  let : ContinuousSMul ℂˣ U := trivialTorusAction_continuousSMul U
  let : MulAction ℂˣ V := Action.instMulAction (Action.trivial (V := Type) ℂˣ V)
  let : ContinuousSMul ℂˣ V := trivialTorusAction_continuousSMul V
  let : MulAction ℂˣ W := Action.instMulAction (Action.trivial (V := Type) ℂˣ W)
  let : ContinuousSMul ℂˣ W := trivialTorusAction_continuousSMul W
  intro j evF evQ hp hq' β z
  refine bigJFixed_cap_factor_word (A := U) (B := V) (C := W) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) ((real).map u).hom ((real).map v).hom evF evQ hp hq' ?_ β z
  intro l
  have H := congrArg (fun h => j.comp ((real).map h).hom)
    (bigJFixed_cap_square hg hf hq g i a ha b hb c hc u hu v hv (p l) (q l) (eq l))
  rw [Functor.map_comp, Functor.map_comp] at H
  exact H

end HodgeAtoms
