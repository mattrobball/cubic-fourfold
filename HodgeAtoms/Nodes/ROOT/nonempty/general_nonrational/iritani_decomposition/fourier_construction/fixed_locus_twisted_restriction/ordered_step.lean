module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.has_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_binary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_pull
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "cmp" => @CategoryStruct.comp (Over (schemeStack base)) inferInstance _ _ _
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))

/-- Two equal marks on components of a prefix are equal as marks of the prefix. -/
theorem bigJFixed_prefix_mark_eq {N : ℕ} {κ : Fin (N+1) → Type*} {i j : Fin N}
    {y : κ i.castSucc} {y' : κ j.castSucc}
    (h : (⟨i.castSucc, y⟩ : Σ i, κ i) = ⟨j.castSucc, y'⟩) :
    (⟨i, y⟩ : Σ i : Fin N, κ i.castSucc) = ⟨j, y'⟩ := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := Fin.castSucc_injective _ h1
  obtain rfl := eq_of_heq h2
  rfl

set_option cleanup.letToHave false in
/-- **The step of the ordered normalization.** Let the family of the first pieces have a
normalization with glued map `g'`, and let `g` be glued at one node from `g'` and the last
piece. If every test carries a marked pullback of `g'` and a cell from each mark of `g'` to the
mark of its piece, then the whole family has a normalization with glued map `g`. -/
theorem bigJFixed_ordered_step {X : StackOver base} (Y : SmoothProjectiveComplexVariety)
    {F : SmoothProjectiveComplexVariety} (f₀ : F.over ⟶ Y.over) (n k h : ℕ) (m : Fin (n+2) → ℕ)
    {d d' : H₂(Y)} (g : StackOver.Hom X M(Y,k,d)) (g' : StackOver.Hom X M(Y,h,d')) :
    let W := Fin.cons (n := (n+1)) (α := fun _ : Fin (n+2) => SmoothProjectiveComplexVariety) F
      (fun _ => Y)
    let f := Fin.cons (n := (n+1)) (α := fun i => (W i).over ⟶ Y.over) f₀ (fun _ => 𝟙 Y.over)
    ∀ (β : ∀ i, H₂(W i)) (u : Fin (n+1) ↪ Fin (m 0)) (v : ∀ w : Fin (n+1), Fin (m w.succ))
      (c : Fin k → Fin (n+2)) (a : ∀ j, Fin (m (c j)))
      (x : ∀ i, StackOver.Hom X M(W i,m i,β i)),
    let M := fun i : Fin (n+1) => m i.castSucc
    let U : Fin n ↪ Fin (M 0) := ⟨fun w => u w.castSucc,
      fun _ _ h => Fin.castSucc_injective _ (u.injective h)⟩
    let V : ∀ w : Fin n, Fin (M w.succ) := fun w => v w.castSucc
    ∀ (C : Fin h → Fin (n+1)) (A : ∀ j, Fin (M (C j)))
      (l : Fin h) (e : OneNodeMarks l (v (Fin.last n)) ≃ Fin k),
      -- the node of the prefix is the last node of the centre
      (⟨(C l).castSucc,A l⟩ : Σ i, Fin (m i)) = ⟨0,u (Fin.last n)⟩ →
      -- the other marks of the prefix and of the last piece are the marks of the whole
      (∀ t : {t // t ≠ l},
        (⟨(C t.val).castSucc,A t.val⟩ : Σ i, Fin (m i)) = ⟨c (e (.inl t)),a (e (.inl t))⟩) →
      (∀ t : {t // t ≠ v (Fin.last n)},
        (⟨Fin.last (n+1),t.val⟩ : Σ i, Fin (m i)) = ⟨c (e (.inr t)),a (e (.inr t))⟩) →
      -- the one-node gluing of the prefix with the last piece
      OneNodeCutGluing Y (β₂ := β (Fin.last (n+1))) l (v (Fin.last n)) e g'
        (x (Fin.last (n+1))) g →
      -- GAP 1: every test carries a marked pullback of the glued prefix
      (∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) (j : StackOver.Hom Q X)
        (Ω : DifferentialStackModules (schemeStack Y.scheme))
        (_ : SheafOfModules.isFiniteLocallyFree
          (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y.scheme]) Ω),
        ∃ (B' : D[Q.X])
          (w' : ∀ (l : Fin h) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
            Cell(Q.X,schemeStack Y.scheme; (cmp j g').left.vcomp ev(Y,h,d',𝟙 Y.over,l),t) →
              (B' ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj
                (complexDual ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y.scheme)) 0).obj Ω)))),
          bigJFixed_isMarkedPullback hQ
            (complexDual ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y.scheme)) 0).obj Ω))
            (𝟙 Y.over) (cmp j g') B' w') →
      -- GAP 2: each mark of the glued prefix evaluates as the mark of its piece
      (∀ {Q : StackOver base} (j : StackOver.Hom Q X) (t : Fin h),
        Nonempty Cell(Q.X,schemeStack Y.scheme;
          (cmp j g').left.vcomp ev(Y,h,d',𝟙 Y.over,t),
          (cmp j (x (C t).castSucc)).left.vcomp
            ev(W (C t).castSucc,m (C t).castSucc,β (C t).castSucc,f (C t).castSucc,A t))) →
      bigJFixed_hasNormalization Y n h M (W := fun i => W i.castSucc) (f := fun i => f i.castSucc)
        (fun i => β i.castSucc) U V C A (fun i => x i.castSucc) g' →
      bigJFixed_hasNormalization Y (n+1) k m (W := W) (f := f) β u v c a x g := by
  intro W f β u v c a x M U V C A l e hl hinl hinr cut model cells ih
  refine (bigJFixed_hasNormalization_iff Y (n+1) k m (W := W) (f := f) β u v c a x g).2 ?_
  intro Q hQ j Ω hΩ Z G p T y z A₀ B w b hw hb t L R N diff
  obtain ⟨B', w', hB'⟩ := model hQ j Ω hΩ
  obtain ⟨res', δ', tri', sur'⟩ := (bigJFixed_hasNormalization_iff Y n h M
    (W := fun i => W i.castSucc) (f := fun i => f i.castSucc) (fun i => β i.castSucc) U V C A
    (fun i => x i.castSucc) g').1 ih hQ j Ω hΩ B' (fun i => B i.castSucc) w'
    (fun i => b i.castSucc) hB' (fun i => hb i.castSucc) (fun r => t r.castSucc)
    (fun r => L r.castSucc) (fun r => R r.castSucc)
  obtain ⟨cutQ, -⟩ := cut.exists_pull j (cmp j g') (cmp j (x (Fin.last (n+1)))) (cmp j g)
    rfl rfl rfl
  have hl' : (⟨C l, A l⟩ : Σ i : Fin (n+1), Fin (m i.castSucc)) = ⟨0, u (Fin.last n)⟩ :=
    bigJFixed_prefix_mark_eq (κ := fun i => Fin (m i)) (j := 0) hl
  obtain ⟨⟨ζ⟩, hnode⟩ := Eq.subst
    (motive := fun q : Σ i : Fin (n+1), Fin (m i.castSucc) =>
      Nonempty Cell(Q.X,schemeStack Y.scheme;
        (cmp j g').left.vcomp ev(Y,h,d',𝟙 Y.over,l), y q.1.castSucc q.2) ∧
      ∀ (ε : Cell(Q.X,schemeStack Y.scheme;
          (cmp j g').left.vcomp ev(Y,h,d',𝟙 Y.over,l), t (Fin.last n)))
        (η : Cell(Q.X,schemeStack Y.scheme; y q.1.castSucc q.2, t (Fin.last n))),
        w' l (t (Fin.last n)) ε = res' q.1 ≫ b q.1.castSucc q.2 (t (Fin.last n)) η)
    hl' ⟨cells j l, fun ε η => sur' l (t (Fin.last n)) ε η⟩
  obtain ⟨lft, r, δ₀, tri₀, sl, sr⟩ := bigJFixed_marked_binary hQ cutQ Ω hΩ A₀ B'
    (B (Fin.last (n+1))) w w' (b (Fin.last (n+1))) hw hB' (hb (Fin.last (n+1)))
    (t (Fin.last n)) (ζ ≪≫ L (Fin.last n)) (R (Fin.last n))
  have tri₁ := Eq.subst
    (motive := fun φ : B' ⟶ T (t (Fin.last n)) =>
      Triangle.mk (biprod.lift lft r)
        ((biprod.fst : B' ⊞ B (Fin.last (n+1)) ⟶ B') ≫ φ -
          (biprod.snd : B' ⊞ B (Fin.last (n+1)) ⟶ B (Fin.last (n+1))) ≫
            b (Fin.last (n+1)) (v (Fin.last n)) (t (Fin.last n)) (R (Fin.last n))) δ₀ ∈
        distTriang _)
    (hnode (ζ ≪≫ L (Fin.last n)) (L (Fin.last n))) tri₀
  obtain ⟨sf, δ, hs, hlast, tri⟩ := bigJFixed_ordered_normalization B (fun r => T (t r))
    (fun r => b 0 (u r) (t r) (L r)) (fun r => b r.succ (v r) (t r) (R r)) lft r res' tri₁ tri'
  refine ⟨sf, δ, tri, ?_⟩
  intro l' σ ε η
  obtain ⟨o, rfl⟩ := e.surjective l'
  rcases o with o | o
  · obtain ⟨⟨ζ'⟩, hq⟩ := Eq.subst
      (motive := fun q : Σ i, Fin (m i) =>
        Nonempty Cell(Q.X,schemeStack Y.scheme;
          (cmp j g').left.vcomp ev(Y,h,d',𝟙 Y.over,o.val), y q.1 q.2) ∧
        ∀ (σ : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
          (ε' : Cell(Q.X,schemeStack Y.scheme;
            (cmp j g').left.vcomp ev(Y,h,d',𝟙 Y.over,o.val), σ))
          (η' : Cell(Q.X,schemeStack Y.scheme; y q.1 q.2, σ)),
          lft ≫ w' o.val σ ε' = sf q.1 ≫ b q.1 q.2 σ η')
      (hinl o) ⟨cells j o.val, fun σ ε' η' =>
        (congrArg (fun φ => lft ≫ φ) (sur' o.val σ ε' η')).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (fun φ => φ ≫ b (C o.val).castSucc (A o.val) σ η') (hs (C o.val)).symm))⟩
    exact (sl o σ ε (ζ' ≪≫ η)).trans (hq σ (ζ' ≪≫ η) η)
  · exact Eq.subst
      (motive := fun q : Σ i, Fin (m i) =>
        ∀ (σ : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
          (ε : Cell(Q.X,schemeStack Y.scheme; z (e (.inr o)), σ))
          (η' : Cell(Q.X,schemeStack Y.scheme; y q.1 q.2, σ)),
          w (e (.inr o)) σ ε = sf q.1 ≫ b q.1 q.2 σ η')
      (hinr o) (fun σ ε η' => (sr o σ ε η').trans
        (congrArg (fun φ => φ ≫ b (Fin.last (n+1)) o.val σ η') hlast.symm)) σ ε η

end HodgeAtoms.Stack
