module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_sign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_free
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.point_continuous_map_comp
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

/-- With no arms, the evaluations of the central tower at all slots and at the output go
through the fixed centre, and the ordered Borel word of these evaluations is the signed
word of the central restrictions. -/
theorem bigJFixed_zero_word (F Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (i : F.over ⟶ Y.over)
    (hi : ∀ (t : ℂˣ) (x : ComplexPoint F.over), t • Point.map i x = Point.map i x)
    {B : StackOver S} (hB : IsSeparatedDMFiniteType B)
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom B (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack B hB.1 hB.2.1 hB.2.2 M.left π.left)
    {m h : ℕ} (σ : Fin h → Fin m)
    (b : Fin h → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (δ : Fin h → ℕ)
    (hb : ∀ a k, k ≠ δ a → b a k = 0) (z : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    {R : Over S} (fev : StackOver.Hom B Rep(R))
    (cproj : Fin (m+1) → (R ⟶ F.over))
    (src₀ : Fin (m+1) → Polynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) :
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
    (∀ k, (Finset.univ.filter fun a => σ a = k).card = 1) →
    (∀ a, src₀ (σ a).castSucc = res (b a)) →
    src₀ (Fin.last m) = res z →
    ∃ (tY : Fin (h+1) → (R ⟶ Y.over)),
      (∀ a, tY a.castSucc = cproj (σ a).castSucc ≫ i) ∧
      tY (Fin.last h) = cproj (Fin.last m) ≫ i ∧
      let qY := fun k => cmp fev rep(tY k)
      ∃ hq : ∀ k (t : ℂˣ) (x : H'), ev Y.over (qY k) (t • x) = t • ev Y.over (qY k) x,
      let sA := fun k y => (borelTrivialActionPolynomialEquiv H' (fun _ _ => rfl)).symm
        (borelCohomologyRingPullback (R := ℂ) (ev Y.over (qY k)) (hq k) y)
      let pQw := (List.ofFn fun k : Fin h => sA k.castSucc (b k)).prod * sA (Fin.last h) z
      let g := ev R fev
      let c := fun k => (complexAnalytification.map (cproj k)).hom.comp g
      let word := List.ofFn fun k => (src₀ k).map (ordinaryCohomologyPullback ℂ (c k)).toRingHom
      let inv := ∑ a : Fin h, ∑ c : Fin h, if a < c ∧ σ c < σ a then δ a * δ c else 0
      ∀ x : DirectSum ℕ (fun v => LaurentPolynomial ℂ ⊗[ℚ] (Homology ℚ H' v : Type)),
        bigJFixed_componentScalar H' x pQw =
          ((-1 : ℂ)^inv) • bigJFixed_componentScalar H' x word.prod := by
  intro ZF
  let : MulAction ℂˣ ZF := Action.instMulAction (Action.trivial (V := Type) ℂˣ ZF)
  let : ContinuousSMul ℂˣ ZF := trivialTorusAction_continuousSMul ZF
  intro hF res H'
  let : MulAction ℂˣ H' := Action.instMulAction (Action.trivial (V := Type) ℂˣ H')
  let : ContinuousSMul ℂˣ H' := trivialTorusAction_continuousSMul H'
  intro ev card hsrc hlast
  let tY : Fin (h+1) → (R ⟶ Y.over) :=
    Fin.lastCases (cproj (Fin.last m) ≫ i) (fun a => cproj (σ a).castSucc ≫ i)
  have tY_last : tY (Fin.last h) = cproj (Fin.last m) ≫ i := Fin.lastCases_last
  have tY_cast : ∀ a, tY a.castSucc = cproj (σ a).castSucc ≫ i :=
    fun a => Fin.lastCases_castSucc a
  refine ⟨tY, tY_cast, tY_last, ?_⟩
  intro qY
  have sq : ∀ {Z Z' : Over S} (g : StackOver.Hom B Rep(Z)) (f : Z ⟶ Z')
      (x : B.X.toSchPseudofunctor.obj ⟨op S⟩),
      (pt(g,⟨op S⟩).obj x).down.as ≫ f.left = (pt(cmp g rep(f),⟨op S⟩).obj x).down.as := by
    intro Z Z' g f x
    have e : (cmp g rep(f)).left = g.left.vcomp
        (ofPresheafHom ((Over.post AlgSpace.ofScheme).map f).left.hom) :=
      congrArg (fun k => g.left.vcomp k) (StackOver.ofAlgSpaceMap_left _)
    exact (congrArg (fun k => ((Pseudofunctor.StrongTrans.app k ⟨op S⟩).toFunctor.obj x).down.as)
      e).symm
  have evc : ∀ {Z Z' : Over S} (g : StackOver.Hom B Rep(Z)) (f : Z ⟶ Z'),
      ev Z' (cmp g rep(f)) = (Point.continuousMap f).comp (ev Z g) :=
    fun g f => (bigJFixed_branch_endpoint hB π hc f (cmp g rep(f))).2 g (fun x => sq g f x)
  have evi : ∀ {Z : Over S} (f : Z ⟶ F.over) (g : StackOver.Hom B Rep(Z)),
      ev Y.over (cmp g rep(f ≫ i)) = (Point.continuousMap i).comp (ev F.over (cmp g rep(f))) :=
    fun f g => (evc g _).trans ((congrArg (fun c => c.comp (ev _ g))
      (Point_continuousMap_comp f i)).trans ((ContinuousMap.comp_assoc _ _ _).trans
        (congrArg (fun c => (Point.continuousMap i).comp c) (evc g f).symm)))
  have hfix : ∀ k (t : ℂˣ) (x : H'), ev Y.over (cmp fev rep(cproj k ≫ i)) (t • x) =
      t • ev Y.over (cmp fev rep(cproj k ≫ i)) x := by
    intro k t x
    rw [evi (cproj k) fev]
    exact (hi t _).symm
  have q_cast : ∀ a, qY a.castSucc = cmp fev rep(cproj (σ a).castSucc ≫ i) :=
    fun a => congrArg (fun f => cmp fev rep(f)) (tY_cast a)
  have q_last : qY (Fin.last h) = cmp fev rep(cproj (Fin.last m) ≫ i) :=
    congrArg (fun f => cmp fev rep(f)) tY_last
  have hq_last : ∀ (t : ℂˣ) (x : H'), ev Y.over (qY (Fin.last h)) (t • x) =
      t • ev Y.over (qY (Fin.last h)) x := by
    rw [q_last]
    exact hfix (Fin.last m)
  have hq_cast : ∀ (a : Fin h) (t : ℂˣ) (x : H'), ev Y.over (qY a.castSucc) (t • x) =
      t • ev Y.over (qY a.castSucc) x := by
    intro a
    rw [q_cast a]
    exact hfix (σ a).castSucc
  have hq : ∀ k (t : ℂˣ) (x : H'), ev Y.over (qY k) (t • x) = t • ev Y.over (qY k) x :=
    fun k => Fin.lastCases (motive := fun k => ∀ (t : ℂˣ) (x : H'),
      ev Y.over (qY k) (t • x) = t • ev Y.over (qY k) x) hq_last hq_cast k
  refine ⟨hq, ?_⟩
  intro sA pQw g c word inv x
  let free := fun k => (src₀ k).map (ordinaryCohomologyPullback ℂ (c k)).toRingHom
  have hfree : ∀ k (a : Fin (h+1)) (y : BorelCohomologyRing (ComplexPoint Y.over) ℂ),
      qY a = cmp fev rep(cproj k ≫ i) → src₀ k = res y → free k = sA a y := by
    intro k a y qa hs
    have e1 : free k = (src₀ k).map (ordinaryCohomologyPullback ℂ
        (ev F.over (cmp fev rep(cproj k)))).toRingHom :=
      congrArg (fun c => (src₀ k).map (ordinaryCohomologyPullback ℂ c).toRingHom)
        (evc fev (cproj k)).symm
    rw [e1, hs]
    exact bigJFixed_cap_free F Y i hi y hB π hc (cmp fev rep(cproj k)) (qY a)
      (fun x => (congrArg (· ≫ i.left) (sq fev (cproj k) x).symm).trans
        ((Category.assoc _ _ _).trans ((sq fev (cproj k ≫ i) x).trans
          (congrArg (fun g => (pt(g,⟨op S⟩).obj x).down.as) qa.symm))))
      (hq a)
  let u₀ : Fin 0 ↪ Fin m := ⟨fun j => j.elim0, fun j => j.elim0⟩
  have hext : Function.extend (u₀.trans Fin.castSuccEmb)
      (fun j : Fin 0 => (j.elim0 : Polynomial (OrdinaryCohomologyRing H' ℂ))) free = free :=
    funext fun k => Function.extend_apply' _ _ _ (fun ⟨j, _⟩ => j.elim0)
  have key := bigJFixed_cap_sign H' (fun _ _ => rfl) u₀ σ (fun a => ev Y.over (qY a.castSucc))
    (fun a => hq a.castSucc) b δ hb (sA (Fin.last h) z)
    (fun j : Fin 0 => (j.elim0 : Polynomial (OrdinaryCohomologyRing H' ℂ))) free
    (fun k _ => card k)
    (fun a _ => hfree _ a.castSucc (b a) (q_cast a) (hsrc a))
    (hfree _ (Fin.last h) z q_last hlast) (fun j => j.elim0) x
  rw [hext] at key
  exact key

end HodgeAtoms
