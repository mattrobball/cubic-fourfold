module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open AlgebraicTopology.Singular
open scoped Pseudofunctor.StrongTrans TensorProduct Classical
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "rep(" f ")" => StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map f)
open CategoryTheory.Limits

/-- The evaluations on the central power give actual maps at each mark
on the tower and the signed scalar of its ordered insertion word. -/
theorem bigJFixed_cap_zero_word (F Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (i : F.over ⟶ Y.over)
    (hi : ∀ (t : ℂˣ) (x : ComplexPoint F.over), t • Point.map i x = Point.map i x)
    {B : StackOver S} (hB : IsSeparatedDMFiniteType B)
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom B (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack B hB.1 hB.2.1 hB.2.2 M.left π.left)
    {m h : ℕ} (σ : Fin h → Fin m)
    (b : Fin h → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (δ : Fin h → ℕ)
    (hb : ∀ a k, k ≠ δ a → b a k = 0) (z : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (fev : StackOver.Hom B Rep(schemePower F.over (m+1)))
    (mark : Fin (m+1) → StackOver.Hom B Rep(F.over))
    (hm : ∀ V x k, (pt(fev,V).obj x).down.as ≫ WidePullback.π (fun _ : Fin (m+1) => F.over.hom) k =
      (pt(mark k,V).obj x).down.as)
    (card : ∀ k, (Finset.univ.filter fun a => σ a = k).card = 1) :
    let ZF := ComplexPoint F.over
    letI : MulAction ℂˣ ZF := Action.instMulAction (Action.trivial (V := Type) ℂˣ ZF)
    letI : ContinuousSMul ℂˣ ZF := trivialTorusAction_continuousSMul ZF
    let hF : ∀ (t : ℂˣ) (x : ZF), Point.continuousMap i (t • x) = t • Point.continuousMap i x :=
      fun t x => (hi t x).symm
    let res := fun y => (borelTrivialActionPolynomialEquiv ZF (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap i) hF y)
    let H' := complexAlgebraicSpaceRealization.obj M
    letI : MulAction ℂˣ H' := Action.instMulAction (Action.trivial (V := Type) ℂˣ H')
    letI : ContinuousSMul ℂˣ H' := trivialTorusAction_continuousSMul H'
    let ev := fun (Z : Over S) (g : StackOver.Hom B Rep(Z)) =>
      (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hB π hc g).val).hom
    let src₀ := Fin.snoc (α := fun _ => Polynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ))
      (fun k => ∑ a ∈ Finset.univ.filter (fun a => σ a = k), res (b a)) (res z)
    ∃ qY : Fin (h+1) → StackOver.Hom B Rep(Y.over),
      (∀ a V x, (pt(mark (σ a).castSucc,V).obj x).down.as ≫ i.left =
        (pt(qY a.castSucc,V).obj x).down.as) ∧
      (∀ V x, (pt(mark (Fin.last m),V).obj x).down.as ≫ i.left =
        (pt(qY (Fin.last h),V).obj x).down.as) ∧
      ∃ hq : ∀ k (t : ℂˣ) (x : H'), ev Y.over (qY k) (t • x) = t • ev Y.over (qY k) x,
      let sA := fun k y => (borelTrivialActionPolynomialEquiv H' (fun _ _ => rfl)).symm
        (borelCohomologyRingPullback (R := ℂ) (ev Y.over (qY k)) (hq k) y)
      let pQw := (List.ofFn fun k : Fin h => sA k.castSucc (b k)).prod * sA (Fin.last h) z
      let g := ev (schemePower F.over (m+1)) fev
      let c := fun k => (schemePowerProjTop F.over (m+1) k).hom.comp g
      let word := List.ofFn fun k => (src₀ k).map (ordinaryCohomologyPullback ℂ (c k)).toRingHom
      let inv := ∑ a : Fin h, ∑ c : Fin h, if a < c ∧ σ c < σ a then δ a * δ c else 0
      ∀ x : DirectSum ℕ (fun v => LaurentPolynomial ℂ ⊗[ℚ] (Homology ℚ H' v : Type)),
        bigJFixed_componentScalar H' x pQw =
          ((-1 : ℂ)^inv) • bigJFixed_componentScalar H' x word.prod := by
  intro ZF hF res H' ev src₀
  let R := schemePower F.over (m+1)
  let cproj : Fin (m+1) → (R ⟶ F.over) := fun k =>
    Over.homMk (WidePullback.π (fun _ : Fin (m+1) => F.over.hom) k)
      (WidePullback.π_arrow (fun _ : Fin (m+1) => F.over.hom) k)
  have hs (a : Fin h) : src₀ (σ a).castSucc = res (b a) := by
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (card (σ a))
    have he : a = x := Finset.mem_singleton.mp (hx ▸
      (show a ∈ Finset.univ.filter (fun j => σ j = σ a) from Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩))
    unfold src₀
    rw [Fin.snoc_castSucc, hx, Finset.sum_singleton, he]
  have ht : src₀ (Fin.last m) = res z := by simp [src₀]
  obtain ⟨tY,hc',hl,hq,he⟩ := bigJFixed_zero_word F Y i hi hB π hc σ b δ hb z fev cproj src₀ card hs ht
  let qY := fun k => cmp fev rep(tY k)
  have eq (k : Fin (m+1)) (j : Fin (h+1)) (hj : tY j = cproj k ≫ i) :
      ∀ V x, (pt(mark k,V).obj x).down.as ≫ i.left = (pt(qY j,V).obj x).down.as := by
    intro V x
    have e : (qY j).left = fev.left.vcomp
        (ofPresheafHom ((Over.post AlgSpace.ofScheme).map (tY j)).left.hom) :=
      congrArg (fun u => fev.left.vcomp u) (StackOver.ofAlgSpaceMap_left _)
    rw [e,hj,← hm]
    erw [Category.assoc]
    rfl
  exact ⟨qY,fun a => eq _ _ (hc' a),eq _ _ hl,hq,he⟩

end HodgeAtoms
