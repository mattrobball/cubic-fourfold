module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_left_stages
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe w
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "vars(" A ")" =>
  (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
local notation "pair(" R ")" =>
  (Arrow.leftFunc ⋙ Under.forget R ⋙ forget CommRingCat).prod'
    (Arrow.rightFunc ⋙ Under.forget R ⋙ forget CommRingCat)
local notation "atPair(" i ")" =>
  (((evaluation _ (Type _)).obj i).prod ((evaluation _ (Type _)).obj i))
open TauCeti.PolynomialResolution
local notation "alg(" u "," i ")" =>
  (@CommAlgCat.of _ _ _ _ ((u).app i).hom.toAlgebra)

/-- The two first-coordinate comparisons intertwine any sectionwise tower
lift satisfying the generator recursion with ordinary polynomial substitution. -/
theorem bigJFixed_tower_left_coordinates {C D : Type w} [SmallCategory C] [SmallCategory D]
    {A P R : Cᵒᵖ ⥤ CommRingCat.{w}} {B Q S : Dᵒᵖ ⥤ CommRingCat.{w}}
    {L : (Cᵒᵖ ⥤ Type w) × (Cᵒᵖ ⥤ Type w) ⥤ Arrow (Under A)}
    {M : (Dᵒᵖ ⥤ Type w) × (Dᵒᵖ ⥤ Type w) ⥤ Arrow (Under B)}
    (a : L ⊣ vars(A)) (b : M ⊣ vars(B)) (u : A ⟶ P) (v : P ⟶ R) (u' : B ⟶ Q) (v' : Q ⟶ S) :
    let G := a.toComonad
    let H := b.toComonad
    let X := towerTarget u v
    let Y := towerTarget u' v'
    let Z := presheafCotangentAugmentedStages u
    let Z' := presheafCotangentAugmentedStages u'
    let T := G.simplicialResolution.obj X
    let T' := H.simplicialResolution.obj Y
    ∃ (ℓ : ∀ n, (Z.obj n).left.right ⟶ (T.obj n).left.right)
      (ℓ' : ∀ n, (Z'.obj n).left.right ⟶ (T'.obj n).left.right),
    (∀ {n m} (θ : n ⟶ m), (Z.map θ).left.right ≫ ℓ m = ℓ n ≫ (T.map θ).left.right) ∧
    (∀ n, (Z.obj n).left.hom ≫ ℓ n = (T.obj n).left.hom) ∧
    (∀ n, ℓ n ≫ ((G.simplicialResolutionAugmentation X).app n).left.right =
      (Z.obj n).hom.right) ∧
    (∀ {n m} (θ : n ⟶ m), (Z'.map θ).left.right ≫ ℓ' m = ℓ' n ≫ (T'.map θ).left.right) ∧
    (∀ n, (Z'.obj n).left.hom ≫ ℓ' n = (T'.obj n).left.hom) ∧
    (∀ n, ℓ' n ≫ ((H.simplicialResolutionAugmentation Y).app n).left.right =
      (Z'.obj n).hom.right) ∧
    ∀ (i : Cᵒᵖ) (j : Dᵒᵖ) (α : A.obj i ⟶ B.obj j) (β : P.obj i ⟶ Q.obj j),
      let U := (Under.post (X := A) ((evaluation _ _).obj i)).mapArrow
      let F := (Under.post (X := B) ((evaluation _ _).obj j) ⋙ Under.map α).mapArrow
      let W := pair(A.obj i)
      ∀ p : ∀ n, U.obj ((G.resolutionStage n).obj X) ⟶ F.obj ((H.resolutionStage n).obj Y),
        (p 0).left.right = β →
        (∀ n, atPair(i).map (a.unit.app (vars(A).obj ((G.resolutionStage n).obj X))) ≫
          W.map (p (n+1)) = W.map (p n) ≫
          atPair(j).map (b.unit.app (vars(B).obj ((H.resolutionStage n).obj Y)))) →
        ∀ n (x : (Z.obj (op (SimplexCategory.mk n))).left.right.obj i),
          (p (n+1)).left.right ((ℓ (op (SimplexCategory.mk n))).app i x) =
            (ℓ' (op (SimplexCategory.mk n))).app j ((stageEquiv u' j (n+1)).symm
              (TauCeti.PolynomialResolution.map α.hom β.hom (n+1) (stageEquiv u i (n+1) x))) := by
  intro G H X Y Z Z' T T'
  obtain ⟨ℓ,hn,hc,he,h⟩ := bigJFixed_tower_left_stages a u v
  obtain ⟨ℓ',hn',hc',he',h'⟩ := bigJFixed_tower_left_stages b u' v'
  refine ⟨ℓ,ℓ',hn,hc,he,hn',hc',he',?_⟩
  intro i j α β U F W p p0 ps n x
  obtain ⟨t,t0,tc,tx,te⟩ := h i
  obtain ⟨s,s0,sc,sx,se⟩ := h' j
  let m := TauCeti.PolynomialResolution.map (B := alg(u,i)) (C := alg(u',j)) α.hom β.hom
  have eq (k : ℕ) : (p k).left.right.hom.comp (t k) = (s k).comp (m k) := by
    induction k with
    | zero =>
      apply RingHom.ext
      intro y
      erw [RingHom.comp_apply, RingHom.comp_apply, t0, s0, p0]
      unfold m
      rw [map_stage_zero]
      rfl
    | succ k ih =>
      apply MvPolynomial.ringHom_ext
      · intro c
        have em : m (k+1) (MvPolynomial.C c) = MvPolynomial.C (α.hom c) := by
          unfold m
          rw [map_stage_succ]
          change MvPolynomial.map α.hom (MvPolynomial.rename (m k) (MvPolynomial.C c)) = _
          rw [MvPolynomial.rename_C, MvPolynomial.map_C]
        change (p (k+1)).left.right (t (k+1) (MvPolynomial.C c)) =
          s (k+1) (m (k+1) (MvPolynomial.C c))
        erw [tc, em, sc]
        exact congrArg (fun f => f c) (Under.w (p (k+1)).left)
      · intro y
        have em : m (k+1) (MvPolynomial.X y) = MvPolynomial.X (m k y) := by
          unfold m
          rw [map_stage_succ]
          change MvPolynomial.map α.hom (MvPolynomial.rename (m k) (MvPolynomial.X y)) = _
          rw [MvPolynomial.rename_X, MvPolynomial.map_X]
        change (p (k+1)).left.right (t (k+1) (MvPolynomial.X y)) =
          s (k+1) (m (k+1) (MvPolynomial.X y))
        erw [tx, em, sx]
        have e : (p k).left.right (t k y) = s k (m k y) := DFunLike.congr_fun ih y
        rw [← e]
        exact congrArg (fun f => f.1 (t k y)) (ps k)
  have e := DFunLike.congr_fun (eq (n+1)) (stageEquiv u i (n+1) x)
  erw [RingHom.comp_apply, RingHom.comp_apply, te, se, RingEquiv.symm_apply_apply] at e
  exact e

end HodgeAtoms.Stack
