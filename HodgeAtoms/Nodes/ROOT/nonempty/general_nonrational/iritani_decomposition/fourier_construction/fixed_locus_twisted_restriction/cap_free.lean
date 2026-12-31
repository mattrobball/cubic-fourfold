module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_letter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_target
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

/-- A free or output mark factors through the fixed centre, so the pull
of the central restriction is the original Borel insertion on the tower. -/
theorem bigJFixed_cap_free (F Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (j : F.over ⟶ Y.over)
    (hj : ∀ (t : ℂˣ) (x : ComplexPoint F.over), t • Point.map j x = Point.map j x)
    (b : BorelCohomologyRing (ComplexPoint Y.over) ℂ) :
    let Z := ComplexPoint F.over
    letI : MulAction ℂˣ Z := Action.instMulAction (Action.trivial (V := Type) ℂˣ Z)
    letI : ContinuousSMul ℂˣ Z := trivialTorusAction_continuousSMul Z
    let h : ∀ (t : ℂˣ) (x : Z), Point.continuousMap j (t • x) = t • Point.continuousMap j x :=
      fun t x => (hj t x).symm
    let w := (borelTrivialActionPolynomialEquiv Z (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap j) h b)
      ∀ {B : StackOver S} (hB : IsSeparatedDMFiniteType B)
        {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom B (StackOver.ofAlgSpace M))
        (hc : coarseModuliSpaceDMStack B hB.1 hB.2.1 hB.2.2 M.left π.left)
      (r : StackOver.Hom B Rep(F.over)) (e : StackOver.Hom B Rep(Y.over)),
      let A := complexAlgebraicSpaceRealization.obj M
      letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
      letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
      let ev := fun (Z : Over S) (u : StackOver.Hom B Rep(Z)) =>
        (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
          (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
          (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hB π hc u).val).hom
      (∀ z, (pt(r,⟨op S⟩).obj z).down.as ≫ j.left = (pt(e,⟨op S⟩).obj z).down.as) →
      ∀ (he : ∀ (t : ℂˣ) (x : A), ev Y.over e (t • x) = t • ev Y.over e x),
        w.map (ordinaryCohomologyPullback ℂ (ev F.over r)).toRingHom =
          (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
            (borelCohomologyRingPullback (R := ℂ) (ev Y.over e) he b) := by
  intro Z
  let : MulAction ℂˣ Z := Action.instMulAction (Action.trivial (V := Type) ℂˣ Z)
  let : ContinuousSMul ℂˣ Z := trivialTorusAction_continuousSMul Z
  intro h w B hB M π hc r e A
  let : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
  let : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
  intro ev sq he
  exact bigJFixed_cap_letter (L := Z) (A := A) (fun _ _ => rfl) (Point.continuousMap j) h b
    (fun _ _ => rfl) (ev F.over r) (ev Y.over e) he ((bigJFixed_branch_endpoint hB π hc j e).2 r sq)

end HodgeAtoms
