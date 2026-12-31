module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eval_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_endpoint.api
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

/-- A moving arm admits a smooth projective evaluation target over the
node carrying its homogeneous polynomial. Its pullback recovers the
original ordered word on every compatible coarse presentation. -/
theorem bigJFixed_arm_target (F Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {X : StackOver S} (c : StackOver.Hom X (schemeOverStack F.over)) {k : ℕ}
    (f : Fin k → StackOver.Hom X Rep(Y.over))
    (fac : ∀ i, ∃ (Z : SmoothProjectiveComplexVariety) (j : Z.over ⟶ Y.over)
        (u : StackOver.Hom X (schemeOverStack Z.over)),
      (∀ (t : ℂˣ) (v : ComplexPoint Z.over), t • Point.map j v = Point.map j v) ∧
      ∀ V z, (pt(u,V).obj z).down.as ≫ j.left = (pt(f i,V).obj z).down.as)
    (b : Fin k → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (d : Fin k → ℕ)
    (hb : ∀ i n, n ≠ d i → b i n = 0) :
    ∃ (L : SmoothProjectiveComplexVariety) (D : ℕ) (a : L.over ⟶ F.over)
        (p : Fin k → (L.over ⟶ Y.over)) (g : StackOver.Hom X (schemeOverStack L.over))
        (w : Polynomial (OrdinaryCohomologyRing (ComplexPoint L.over) ℂ)),
      Flat a.left ∧ (∃ l, SmoothOfRelativeDimension l a.left) ∧ IsProper a.left ∧ SmoothOfRelativeDimension D L.over.hom ∧
      (∀ V z, (pt(g,V).obj z).down.as ≫ a.left = (pt(c,V).obj z).down.as ∧
        ∀ i, (pt(g,V).obj z).down.as ≫ (p i).left = (pt(f i,V).obj z).down.as) ∧
      w.map (ordinaryCohomologyParity (ComplexPoint L.over)).toRingEquiv.toRingHom =
        (-1 : ℂ)^(∑ i, d i) • w ∧
      ∀ {B : StackOver S} (hB : IsSeparatedDMFiniteType B)
        {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom B (StackOver.ofAlgSpace M))
        (hc : coarseModuliSpaceDMStack B hB.1 hB.2.1 hB.2.2 M.left π.left)
        (r : StackOver.Hom B Rep(L.over)) (e : Fin k → StackOver.Hom B Rep(Y.over)),
      let A := complexAlgebraicSpaceRealization.obj M
      letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
      letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
      let ev := fun (Z : Over S) (u : StackOver.Hom B Rep(Z)) =>
        (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
          (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
          (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hB π hc u).val).hom
      (∀ i z, (pt(r,⟨op S⟩).obj z).down.as ≫ (p i).left = (pt(e i,⟨op S⟩).obj z).down.as) →
      ∀ (he : ∀ i (t : ℂˣ) (x : A), ev Y.over (e i) (t • x) = t • ev Y.over (e i) x),
        w.map (ordinaryCohomologyPullback ℂ (ev L.over r)).toRingHom =
          (List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
            (borelCohomologyRingPullback (R := ℂ) (ev Y.over (e i)) (he i) (b i))).prod := by
  choose Z j u hj hu using fac
  obtain ⟨L,D,a,p,g,flat,smooth,proper,dim,hg⟩ := bigJFixed_eval_family F k Z c u
  let q := fun i => p i ≫ j i
  let A := ComplexPoint L.over
  let : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
  let : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
  have hq (i) (t : ℂˣ) (v : A) :
      (Point.continuousMap (q i)) (t • v) = t • (Point.continuousMap (q i)) v := by
    change Point.map (p i ≫ j i) v = t • Point.map (p i ≫ j i) v
    rw [Point.map_comp_apply, hj]
  obtain ⟨par,word⟩ := bigJFixed_arm_word (L := A) (fun _ _ => rfl)
    (fun i => Point.continuousMap (q i)) hq b d hb
  refine ⟨L,D,a,q,g,_,flat,smooth,proper,dim,?_,par,?_⟩
  · intro V z
    refine ⟨(hg V z).1,fun i => ?_⟩
    erw [show (q i).left = (p i).left ≫ (j i).left from rfl, ← Category.assoc,
      (hg V z).2, hu]
  · intro B hB M π hc r e A' ev h he
    let : MulAction ℂˣ A' := Action.instMulAction (Action.trivial (V := Type) ℂˣ A')
    let : ContinuousSMul ℂˣ A' := trivialTorusAction_continuousSMul A'
    exact word (A := A') (fun _ _ => rfl) (ev L.over r) (fun i => ev Y.over (e i)) he
      (fun i => (bigJFixed_branch_endpoint hB π hc (q i) (e i)).2 r (h i))

end HodgeAtoms
