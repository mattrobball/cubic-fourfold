module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_left_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_tower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_sections_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_right_coordinates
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
theorem bigJFixed_tower_pair {C D : Type w} [SmallCategory C] [SmallCategory D]
    {A P R : Cᵒᵖ ⥤ CommRingCat.{w}} {B Q S : Dᵒᵖ ⥤ CommRingCat.{w}}
    (u : A ⟶ P) (v : P ⟶ R) (u' : B ⟶ Q) (v' : Q ⟶ S)
    {I : Type w} (i : I → Cᵒᵖ) (j : I → Dᵒᵖ)
    (α : ∀ t, A.obj (i t) ⟶ B.obj (j t))
    (β : ∀ t, P.obj (i t) ⟶ Q.obj (j t))
    (γ : ∀ t, R.obj (i t) ⟶ S.obj (j t))
    (h : ∀ t, u.app (i t) ≫ β t = α t ≫ u'.app (j t))
    (k : ∀ t, v.app (i t) ≫ γ t = β t ≫ v'.app (j t)) :
    ∃ (L : (Cᵒᵖ ⥤ Type w) × (Cᵒᵖ ⥤ Type w) ⥤ Arrow (Under A)) (a : L ⊣
      (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A))
      (M : (Dᵒᵖ ⥤ Type w) × (Dᵒᵖ ⥤ Type w) ⥤ Arrow (Under B)) (b : M ⊣
      (Arrow.leftFunc ⋙ forgetFunctor B).prod' (Arrow.rightFunc ⋙ forgetFunctor B)),
      towerResolution A = a.toComonad.augmentedSimplicialResolution ∧
      towerResolution B = b.toComonad.augmentedSimplicialResolution ∧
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
    let Zr := presheafCotangentAugmentedStages v
    ∃ (ψ : ∀ n, (T.obj n).right.right ⟶ (Zr.obj n).left.right),
      (∀ {n m} (θ : n ⟶ m), (T.map θ).right.right ≫ ψ m = ψ n ≫ (Zr.map θ).left.right) ∧
      (∀ n, ψ n ≫ (Zr.obj n).hom.right = ((G.simplicialResolutionAugmentation X).app n).right.right) ∧
      (∀ n, (T.obj n).hom.right ≫ ψ n = ((G.simplicialResolutionAugmentation X).app n).left.right ≫ (Zr.obj n).left.hom) ∧
    let Zr' := presheafCotangentAugmentedStages v'
    ∃ (ψ' : ∀ n, (T'.obj n).right.right ⟶ (Zr'.obj n).left.right),
      (∀ {n m} (θ : n ⟶ m), (T'.map θ).right.right ≫ ψ' m = ψ' n ≫ (Zr'.map θ).left.right) ∧
      (∀ n, ψ' n ≫ (Zr'.obj n).hom.right = ((H.simplicialResolutionAugmentation Y).app n).right.right) ∧
      (∀ n, (T'.obj n).hom.right ≫ ψ' n = ((H.simplicialResolutionAugmentation Y).app n).left.right ≫ (Zr'.obj n).left.hom) ∧
    ∃ r : ∀ t, T ⋙ ev(A,i t) ⟶ T' ⋙ res(B,j t,α t),
      (∀ t n,
        (((G.simplicialResolutionAugmentation X).app n).left.right.app (i t) ≫ β t =
          ((r t).app n).left.right ≫
            ((H.simplicialResolutionAugmentation Y).app n).left.right.app (j t)) ∧
        (((G.simplicialResolutionAugmentation X).app n).right.right.app (i t) ≫ γ t =
          ((r t).app n).right.right ≫
            ((H.simplicialResolutionAugmentation Y).app n).right.right.app (j t))) ∧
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
  obtain ⟨L,a,M,b,ha,hb,lift⟩ := bigJFixed_section_tower A B
  refine ⟨L,a,M,b,ha,hb,?_⟩
  intro G H X Y Z Z' T T'
  obtain ⟨l,l',l₁,l₂,l₃,l₄,l₅,l₆,gen⟩ := bigJFixed_tower_left_coordinates a b u v u' v'
  obtain ⟨ψ,n₁,e₁,c₁,ψ',n₂,e₂,c₂,sub⟩ := bigJFixed_tower_right_coordinates a b u v u' v'
  refine ⟨l,l',l₁,l₂,l₃,l₄,l₅,l₆,ψ,n₁,e₁,c₁,ψ',n₂,e₂,c₂,?_⟩
  let f (t : I) : ev(A,i t).obj X ⟶ res(B,j t,α t).obj Y :=
    Arrow.homMk (Under.homMk (β t) (h t)) (Under.homMk (γ t) (by
      change (u.app (i t) ≫ v.app (i t)) ≫ γ t = α t ≫ u'.app (j t) ≫ v'.app (j t)
      rw [Category.assoc, k, ← Category.assoc, h, Category.assoc])) (by
        apply Under.UnderMorphism.ext
        exact (k t).symm)
  choose p hp ps r hr er using fun t => lift (i t) (j t) (α t) X Y (f t)
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · intro t n
    exact ⟨congrArg (fun m => m.left.right) (hr t n),
      congrArg (fun m => m.right.right) (hr t n)⟩
  · intro t n x
    rw [er]
    exact gen (i t) (j t) (α t) (β t) (p t) (by rw [hp]; rfl) (ps t) n x
  · intro t n x
    rw [er]
    exact sub (i t) (j t) (α t) (β t) (γ t) (h t) (k t) (p t)
      (by rw [hp]; rfl) (by rw [hp]; rfl) (ps t) n x
  · intro t s c d hc hd he n
    obtain ⟨⟨n⟩⟩ := n
    rw [er, er]
    exact bigJFixed_tower_square A B a b X Y c d (α t) (α s) hc
      (p t) (p s) (ps t) (ps s) (by dsimp only; rw [hp, hp]; exact ⟨hd,he⟩) (n+1)

end HodgeAtoms.Stack
