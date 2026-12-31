module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_pair
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe w
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "ev(" A "," i ")" => (Under.post (X := A) ((evaluation _ _).obj i)).mapArrow
local notation "res(" B "," j "," α ")" =>
  (Under.post (X := B) ((evaluation _ _).obj j) ⋙ Under.map α).mapArrow

/-- A family of sectionwise tower squares lifts simultaneously to augmented
simplicial arrows. Compatible restrictions still commute, and both
comparisons with ordinary polynomial substitution hold on generators. -/
theorem bigJFixed_tower_present {C D : Type w} [SmallCategory C] [SmallCategory D]
    {A P R : Cᵒᵖ ⥤ CommRingCat.{w}} {B Q S : Dᵒᵖ ⥤ CommRingCat.{w}}
    (u : A ⟶ P) (v : P ⟶ R) (u' : B ⟶ Q) (v' : Q ⟶ S)
    {I : Type w} (i : I → Cᵒᵖ) (j : I → Dᵒᵖ)
    (α : ∀ t, A.obj (i t) ⟶ B.obj (j t))
    (β : ∀ t, P.obj (i t) ⟶ Q.obj (j t))
    (γ : ∀ t, R.obj (i t) ⟶ S.obj (j t))
    (h : ∀ t, u.app (i t) ≫ β t = α t ≫ u'.app (j t))
    (k : ∀ t, v.app (i t) ≫ γ t = β t ≫ v'.app (j t)) :
    let X := towerTarget u v
    let Y := towerTarget u' v'
    let Z := presheafCotangentAugmentedStages u
    let Z' := presheafCotangentAugmentedStages u'
    let W := towerStages u v
    let T := W ⋙ Over.forget X
    let W' := towerStages u' v'
    let T' := W' ⋙ Over.forget Y
    ∃ (ℓ : ∀ n, (Z.obj n).left.right ⟶ (T.obj n).left.right)
      (ℓ' : ∀ n, (Z'.obj n).left.right ⟶ (T'.obj n).left.right),
    (∀ {n m} (θ : n ⟶ m), (Z.map θ).left.right ≫ ℓ m = ℓ n ≫ (T.map θ).left.right) ∧
    (∀ n, (Z.obj n).left.hom ≫ ℓ n = (T.obj n).left.hom) ∧
    (∀ n, ℓ n ≫ (W.obj n).hom.left.right =
      (Z.obj n).hom.right) ∧
    (∀ {n m} (θ : n ⟶ m), (Z'.map θ).left.right ≫ ℓ' m = ℓ' n ≫ (T'.map θ).left.right) ∧
    (∀ n, (Z'.obj n).left.hom ≫ ℓ' n = (T'.obj n).left.hom) ∧
    (∀ n, ℓ' n ≫ (W'.obj n).hom.left.right =
      (Z'.obj n).hom.right) ∧
    let Zr := presheafCotangentAugmentedStages v
    ∃ (ψ : ∀ n, (T.obj n).right.right ⟶ (Zr.obj n).left.right),
      (∀ {n m} (θ : n ⟶ m), (T.map θ).right.right ≫ ψ m = ψ n ≫ (Zr.map θ).left.right) ∧
      (∀ n, ψ n ≫ (Zr.obj n).hom.right = (W.obj n).hom.right.right) ∧
      (∀ n, (T.obj n).hom.right ≫ ψ n = (W.obj n).hom.left.right ≫ (Zr.obj n).left.hom) ∧
    let Zr' := presheafCotangentAugmentedStages v'
    ∃ (ψ' : ∀ n, (T'.obj n).right.right ⟶ (Zr'.obj n).left.right),
      (∀ {n m} (θ : n ⟶ m), (T'.map θ).right.right ≫ ψ' m = ψ' n ≫ (Zr'.map θ).left.right) ∧
      (∀ n, ψ' n ≫ (Zr'.obj n).hom.right = (W'.obj n).hom.right.right) ∧
      (∀ n, (T'.obj n).hom.right ≫ ψ' n = (W'.obj n).hom.left.right ≫ (Zr'.obj n).left.hom) ∧
    ∃ r : ∀ t, T ⋙ ev(A,i t) ⟶ T' ⋙ res(B,j t,α t),
      (∀ t n,
        ((W.obj n).hom.left.right.app (i t) ≫ β t =
          ((r t).app n).left.right ≫
            (W'.obj n).hom.left.right.app (j t)) ∧
        ((W.obj n).hom.right.right.app (i t) ≫ γ t =
          ((r t).app n).right.right ≫
            (W'.obj n).hom.right.right.app (j t))) ∧
      (∀ t n (x : (Z.obj (op (SimplexCategory.mk n))).left.right.obj (i t)),
        ((r t).app (op (SimplexCategory.mk n))).left.right
          ((ℓ (op (SimplexCategory.mk n))).app (i t) x) =
          (ℓ' (op (SimplexCategory.mk n))).app (j t) ((stageEquiv u' (j t) (n+1)).symm
            (TauCeti.PolynomialResolution.map (α t).hom (β t).hom (n+1)
              (stageEquiv u (i t) (n+1) x)))) ∧
      (∀ t n (x : (T.obj (op (SimplexCategory.mk n))).right.right.obj (i t)),
        (ψ' (op (SimplexCategory.mk n))).app (j t)
          (((r t).app (op (SimplexCategory.mk n))).right.right x) =
          (stageEquiv v' (j t) (n+1)).symm
            (TauCeti.PolynomialResolution.map (β t).hom (γ t).hom (n+1)
              (stageEquiv v (i t) (n+1) ((ψ (op (SimplexCategory.mk n))).app (i t) x)))) ∧
      ∀ t s (c : i t ⟶ i s) (d : j t ⟶ j s),
        A.map c ≫ α s = α t ≫ B.map d →
        P.map c ≫ β s = β t ≫ Q.map d →
        R.map c ≫ γ s = γ t ≫ S.map d →
        ∀ n, (T.obj n).left.right.map c ≫ ((r s).app n).left.right =
          ((r t).app n).left.right ≫ (T'.obj n).left.right.map d ∧
          (T.obj n).right.right.map c ≫ ((r s).app n).right.right =
          ((r t).app n).right.right ≫ (T'.obj n).right.right.map d := by
  obtain ⟨L,a,M,b,ha,hb,pair⟩ := bigJFixed_tower_pair u v u' v' i j α β γ h k
  intro X Y Z Z' W T W' T'
  let pack {E : Type (w+1)} [Category.{w} E] (V : SimplicialObject.Augmented E) :
      Σ e : E, SimplicialObject (Over e) :=
    ⟨V.right, V.left.toOver _ V.hom.app
      (fun f => (V.hom.naturality f).trans (Category.comp_id _))⟩
  have e : towerStages u v =
      (pack (a.toComonad.augmentedSimplicialResolution.obj X)).2 := by
    exact eq_of_heq (Sigma.mk.inj (congrArg (fun F : Arrow (Under A) ⥤ SimplicialObject.Augmented (Arrow (Under A)) => pack (F.obj X)) ha)).2
  have e' : towerStages u' v' =
      (pack (b.toComonad.augmentedSimplicialResolution.obj Y)).2 := by
    exact eq_of_heq (Sigma.mk.inj (congrArg (fun F : Arrow (Under B) ⥤ SimplicialObject.Augmented (Arrow (Under B)) => pack (F.obj Y)) hb)).2
  unfold T T' W W'
  rw [e, e']
  exact pair

end HodgeAtoms.Stack
