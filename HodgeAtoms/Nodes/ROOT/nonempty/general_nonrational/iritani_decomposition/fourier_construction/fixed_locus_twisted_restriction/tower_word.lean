module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_sign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_free
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.point_continuous_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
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

/-- The evaluations of the tower at all slots and at the output, through the arm targets
and through the fixed centre, and the signed equality of the ordered Borel word of these
evaluations with the tower word of arm classes and central restrictions. -/
theorem bigJFixed_tower_word (F Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (i : F.over ⟶ Y.over)
    (hi : ∀ (t : ℂˣ) (x : ComplexPoint F.over), t • Point.map i x = Point.map i x)
    {B : StackOver S} (hB : IsSeparatedDMFiniteType B)
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom B (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack B hB.1 hB.2.1 hB.2.2 M.left π.left)
    {n m h : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h → Fin m)
    (b : Fin h → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (δ : Fin h → ℕ)
    (hb : ∀ a k, k ≠ δ a → b a k = 0) (z : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    {W L R : Over S} (evH : StackOver.Hom B Rep(W)) (l : W ⟶ L) (r : W ⟶ R)
    (L₀ : Fin n → Over S) (projections : ∀ j, L ⟶ L₀ j)
    (A : ∀ j, Polynomial (OrdinaryCohomologyRing (ComplexPoint (L₀ j)) ℂ))
    (p : ∀ j, Fin (Finset.univ.filter fun a => σ a = u j).card → (L₀ j ⟶ Y.over))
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
    let slots := fun k => Finset.univ.filter fun a => σ a = k
    let ord := fun k => (slots k).orderEmbOfFin rfl
    (∀ k, k ∉ Set.range u → (slots k).card = 1) →
    (∀ a, σ a ∉ Set.range u → src₀ (σ a).castSucc = res (b a)) →
    src₀ (Fin.last m) = res z →
    (∀ j a (t : ℂˣ) (x : H'),
      ev Y.over (cmp evH rep((l ≫ projections j) ≫ p j a)) (t • x) =
        t • ev Y.over (cmp evH rep((l ≫ projections j) ≫ p j a)) x) →
    (∀ j (g : StackOver.Hom B Rep(L₀ j))
      (e : Fin (slots (u j)).card → StackOver.Hom B Rep(Y.over)),
      (∀ a x, (pt(g,⟨op S⟩).obj x).down.as ≫ (p j a).left = (pt(e a,⟨op S⟩).obj x).down.as) →
      ∀ he : ∀ a (t : ℂˣ) (x : H'), ev Y.over (e a) (t • x) = t • ev Y.over (e a) x,
        (A j).map (ordinaryCohomologyPullback ℂ (ev (L₀ j) g)).toRingHom =
          (List.ofFn fun a => (borelTrivialActionPolynomialEquiv H' (fun _ _ => rfl)).symm
            (borelCohomologyRingPullback (R := ℂ) (ev Y.over (e a)) (he a)
              (b (ord (u j) a)))).prod) →
    ∃ (tY : Fin (h+1) → (W ⟶ Y.over)),
      (∀ j a, tY (ord (u j) a).castSucc = (l ≫ projections j) ≫ p j a) ∧
      (∀ a, σ a ∉ Set.range u → tY a.castSucc = (r ≫ cproj (σ a).castSucc) ≫ i) ∧
      tY (Fin.last h) = (r ≫ cproj (Fin.last m)) ≫ i ∧
      let qY := fun k => cmp evH rep(tY k)
      ∃ hq : ∀ k (t : ℂˣ) (x : H'), ev Y.over (qY k) (t • x) = t • ev Y.over (qY k) x,
      let sA := fun k y => (borelTrivialActionPolynomialEquiv H' (fun _ _ => rfl)).symm
        (borelCohomologyRingPullback (R := ℂ) (ev Y.over (qY k)) (hq k) y)
      let pQw := (List.ofFn fun k : Fin h => sA k.castSucc (b k)).prod * sA (Fin.last h) z
      let rH := ev W evH
      let pull := fun {X X' : Over S} (f : X ⟶ X') =>
        show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ]
            OrdinaryCohomologyRing (ComplexPoint X) ℂ from
          ordinaryCohomologyPullback ℂ (complexAnalytification.map f).hom
      let insA := (Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ rH).toRingHom).comp
        (Polynomial.mapRingHom (pull l).toRingHom)
      let P' := (Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ rH).toRingHom).comp
        (Polynomial.mapRingHom (pull r).toRingHom)
      let free := fun k => (src₀ k).map (pull (cproj k)).toRingHom
      let pol := fun j => Polynomial.mapRingHom (pull (projections j)).toRingHom (A j)
      let w' := Function.extend (u.trans Fin.castSuccEmb) (fun j => insA (pol j))
        (fun k => P' (free k))
      let inv := ∑ a : Fin h, ∑ c : Fin h, if a < c ∧ σ c < σ a then δ a * δ c else 0
      ∀ x : DirectSum ℕ (fun v => LaurentPolynomial ℂ ⊗[ℚ] (Homology ℚ H' v : Type)),
        bigJFixed_componentScalar H' x pQw =
          ((-1 : ℂ)^inv) • bigJFixed_componentScalar H' x (List.ofFn w').prod := by
  intro ZF
  let : MulAction ℂˣ ZF := Action.instMulAction (Action.trivial (V := Type) ℂˣ ZF)
  let : ContinuousSMul ℂˣ ZF := trivialTorusAction_continuousSMul ZF
  intro hF res H'
  let : MulAction ℂˣ H' := Action.instMulAction (Action.trivial (V := Type) ℂˣ H')
  let : ContinuousSMul ℂˣ H' := trivialTorusAction_continuousSMul H'
  intro ev slots ord card hsrc hlast harm armLaw
  have ordσ : ∀ k a', σ (ord k a') = k := by
    intro k a'
    exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (slots k) rfl a')).2
  have ordex : ∀ a j, σ a = u j → ∃ a', ord (u j) a' = a := by
    intro a j hj
    have mem : a ∈ Set.range (ord (u j)) := by
      rw [show Set.range (ord (u j)) = ↑(slots (u j)) from Finset.range_orderEmbOfFin _ rfl]
      simp [slots, hj]
    exact mem
  have ex : ∀ a : Fin h, ∃ t : W ⟶ Y.over,
      (∀ j a', a = ord (u j) a' → t = (l ≫ projections j) ≫ p j a') ∧
      (σ a ∉ Set.range u → t = (r ≫ cproj (σ a).castSucc) ≫ i) := by
    intro a
    by_cases ha : σ a ∈ Set.range u
    · obtain ⟨j, hj⟩ := ha
      obtain ⟨a', rfl⟩ := ordex a j hj.symm
      refine ⟨(l ≫ projections j) ≫ p j a', fun j2 a2 e2 => ?_, fun hn => absurd ⟨j, hj⟩ hn⟩
      have hjj : j2 = j :=
        u.injective ((ordσ (u j2) a2).symm.trans ((congrArg σ e2).symm.trans (ordσ (u j) a')))
      subst hjj
      have haa : a2 = a' := (ord (u j2)).injective e2.symm
      subst haa
      rfl
    · exact ⟨(r ≫ cproj (σ a).castSucc) ≫ i,
        fun j a' e => absurd ⟨j, (e ▸ ordσ (u j) a').symm⟩ ha, fun _ => rfl⟩
  choose t₀ ht₀ using ex
  let tY : Fin (h+1) → (W ⟶ Y.over) := Fin.lastCases ((r ≫ cproj (Fin.last m)) ≫ i) t₀
  have tY_last : tY (Fin.last h) = (r ≫ cproj (Fin.last m)) ≫ i := Fin.lastCases_last
  have tY_cast : ∀ a, tY a.castSucc = t₀ a := fun a => Fin.lastCases_castSucc a
  have tY_arm : ∀ j a, tY (ord (u j) a).castSucc = (l ≫ projections j) ≫ p j a :=
    fun j a => (tY_cast _).trans ((ht₀ _).1 j a rfl)
  have tY_free : ∀ a, σ a ∉ Set.range u → tY a.castSucc = (r ≫ cproj (σ a).castSucc) ≫ i :=
    fun a ha => (tY_cast a).trans ((ht₀ a).2 ha)
  refine ⟨tY, tY_arm, tY_free, tY_last, ?_⟩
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
  have hfix : ∀ k (t : ℂˣ) (x : H'), ev Y.over (cmp evH rep((r ≫ cproj k) ≫ i)) (t • x) =
      t • ev Y.over (cmp evH rep((r ≫ cproj k) ≫ i)) x := by
    intro k t x
    rw [evi (r ≫ cproj k) evH]
    exact (hi t _).symm
  have q_arm : ∀ j a, qY (ord (u j) a).castSucc = cmp evH rep((l ≫ projections j) ≫ p j a) :=
    fun j a => congrArg (fun f => cmp evH rep(f)) (tY_arm j a)
  have q_free : ∀ a, σ a ∉ Set.range u →
      qY a.castSucc = cmp evH rep((r ≫ cproj (σ a).castSucc) ≫ i) :=
    fun a ha => congrArg (fun f => cmp evH rep(f)) (tY_free a ha)
  have q_last : qY (Fin.last h) = cmp evH rep((r ≫ cproj (Fin.last m)) ≫ i) :=
    congrArg (fun f => cmp evH rep(f)) tY_last
  have hq_last : ∀ (t : ℂˣ) (x : H'), ev Y.over (qY (Fin.last h)) (t • x) =
      t • ev Y.over (qY (Fin.last h)) x := by
    rw [q_last]
    exact hfix (Fin.last m)
  have hq_cast : ∀ (a : Fin h) (t : ℂˣ) (x : H'), ev Y.over (qY a.castSucc) (t • x) =
      t • ev Y.over (qY a.castSucc) x := by
    intro a
    by_cases ha : σ a ∈ Set.range u
    · obtain ⟨j, hj⟩ := ha
      obtain ⟨a', rfl⟩ := ordex a j hj.symm
      rw [q_arm j a']
      exact harm j a'
    · rw [q_free a ha]
      exact hfix (σ a).castSucc
  have hq : ∀ k (t : ℂˣ) (x : H'), ev Y.over (qY k) (t • x) = t • ev Y.over (qY k) x :=
    fun k => Fin.lastCases (motive := fun k => ∀ (t : ℂˣ) (x : H'),
      ev Y.over (qY k) (t • x) = t • ev Y.over (qY k) x) hq_last hq_cast k
  refine ⟨hq, ?_⟩
  intro sA pQw rH pull insA P' free pol w' inv x
  have pullc : ∀ {X X' X'' : Over S} (f : X ⟶ X') (g : X' ⟶ X'')
      (Q : Polynomial (OrdinaryCohomologyRing (ComplexPoint X'') ℂ)),
      (Q.map (pull g).toRingHom).map (pull f).toRingHom = Q.map (pull (f ≫ g)).toRingHom := by
    intro X X' X'' f g Q
    rw [Polynomial.map_map]
    congr 1
    refine RingHom.ext fun y => ?_
    exact (ordinaryCohomologyPullback_comp (Point.continuousMap f) (Point.continuousMap g)
      y).symm.trans (congrArg (fun c => ordinaryCohomologyPullback ℂ c y)
        (Point_continuousMap_comp f g).symm)
  have mapc : ∀ {Z Z' : Over S} (f : Z ⟶ Z') (g : StackOver.Hom B Rep(Z))
      (Q : Polynomial (OrdinaryCohomologyRing (ComplexPoint Z') ℂ)),
      (Q.map (pull f).toRingHom).map (ordinaryCohomologyPullback ℂ (ev Z g)).toRingHom =
        Q.map (ordinaryCohomologyPullback ℂ (ev Z' (cmp g rep(f)))).toRingHom := by
    intro Z Z' f g Q
    rw [Polynomial.map_map, evc g f]
    congr 1
    refine RingHom.ext fun y => ?_
    exact (ordinaryCohomologyPullback_comp (ev Z g) (Point.continuousMap f) y).symm
  have hfree : ∀ k (a : Fin (h+1)) (y : BorelCohomologyRing (ComplexPoint Y.over) ℂ),
      qY a = cmp evH rep((r ≫ cproj k) ≫ i) → src₀ k = res y → P' (free k) = sA a y := by
    intro k a y qa hs
    have e1 : P' (free k) = (src₀ k).map (ordinaryCohomologyPullback ℂ
        (ev F.over (cmp evH rep(r ≫ cproj k)))).toRingHom :=
      (congrArg (fun Q => Q.map (ordinaryCohomologyPullback ℂ rH).toRingHom)
        (pullc r (cproj k) (src₀ k))).trans (mapc (r ≫ cproj k) evH (src₀ k))
    rw [e1, hs]
    exact bigJFixed_cap_free F Y i hi y hB π hc (cmp evH rep(r ≫ cproj k)) (qY a)
      (fun x => (congrArg (· ≫ i.left) (sq evH (r ≫ cproj k) x).symm).trans
        ((Category.assoc _ _ _).trans ((sq evH ((r ≫ cproj k) ≫ i) x).trans
          (congrArg (fun g => (pt(g,⟨op S⟩).obj x).down.as) qa.symm))))
      (hq a)
  have harm' : ∀ j, insA (pol j) = (List.ofFn fun a : Fin (slots (u j)).card =>
      sA (ord (u j) a).castSucc (b (ord (u j) a))).prod := by
    intro j
    have e1 : insA (pol j) = (A j).map (ordinaryCohomologyPullback ℂ
        (ev (L₀ j) (cmp evH rep(l ≫ projections j)))).toRingHom :=
      (congrArg (fun Q => Q.map (ordinaryCohomologyPullback ℂ rH).toRingHom)
        (pullc l (projections j) (A j))).trans (mapc (l ≫ projections j) evH (A j))
    rw [e1]
    exact armLaw j (cmp evH rep(l ≫ projections j)) (fun a => qY (ord (u j) a).castSucc)
      (fun a x => (congrArg (· ≫ (p j a).left) (sq evH (l ≫ projections j) x).symm).trans
        ((Category.assoc _ _ _).trans ((sq evH ((l ≫ projections j) ≫ p j a) x).trans
          (congrArg (fun g => (pt(g,⟨op S⟩).obj x).down.as) (q_arm j a).symm))))
      (fun a => hq _)
  exact bigJFixed_cap_sign H' (fun _ _ => rfl) u σ (fun a => ev Y.over (qY a.castSucc))
    (fun a => hq a.castSucc) b δ hb (sA (Fin.last h) z) (fun j => insA (pol j))
    (fun k => P' (free k)) card
    (fun a ha => hfree _ a.castSucc (b a) (q_free a ha) (hsrc a ha))
    (hfree _ (Fin.last h) z q_last hlast) harm' x

end HodgeAtoms
