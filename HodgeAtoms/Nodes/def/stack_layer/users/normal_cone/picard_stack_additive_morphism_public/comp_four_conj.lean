module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex

public section

set_option linter.style.haveILetI false

open CategoryTheory MonoidalCategory

namespace HodgeAtoms.Stack

universe u v u' v'

/-- A comparison `θ : R ⋙ S ≅ P ⋙ Q` conjugated by identifications of two composable pairs of
arrows of `Cat` with the four functors is monoidal for any braided structures on the arrows,
provided `θ.inv` is monoidal for all braided structures on the four functors heterogeneously
equal to the given ones. -/
theorem isMonoidal_conj_four {A B₁ B₂ Z : Cat.{v', u'}}
    {mA : MonoidalCategory A} {mB₁ : MonoidalCategory B₁} {mB₂ : MonoidalCategory B₂}
    {mZ : MonoidalCategory Z} {bA : BraidedCategory A} {bB₁ : BraidedCategory B₁}
    {bB₂ : BraidedCategory B₂} {bZ : BraidedCategory Z}
    {a₁ : A ⟶ B₁} {a₂ : B₁ ⟶ Z} {b₁ : A ⟶ B₂} {b₂ : B₂ ⟶ Z}
    {P : A ⥤ B₁} {Q : B₁ ⥤ Z} {R : A ⥤ B₂} {S : B₂ ⥤ Z}
    (h₁ : a₁ = P.toCatHom) (h₂ : a₂ = Q.toCatHom) (h₃ : b₁ = R.toCatHom) (h₄ : b₂ = S.toCatHom)
    (i₁ : a₁.toFunctor.Braided) (i₂ : a₂.toFunctor.Braided) (i₃ : b₁.toFunctor.Braided)
    (i₄ : b₂.toFunctor.Braided) (θ : R ⋙ S ≅ P ⋙ Q)
    (hθ : ∀ (j₁ : P.Braided) (j₂ : Q.Braided) (j₃ : R.Braided) (j₄ : S.Braided),
      HEq i₁ j₁ → HEq i₂ j₂ → HEq i₃ j₃ → HEq i₄ j₄ →
      letI : P.LaxMonoidal := j₁.toMonoidal.toLaxMonoidal
      letI : Q.LaxMonoidal := j₂.toMonoidal.toLaxMonoidal
      letI : R.LaxMonoidal := j₃.toMonoidal.toLaxMonoidal
      letI : S.LaxMonoidal := j₄.toMonoidal.toLaxMonoidal
      NatTrans.IsMonoidal θ.inv) :
    letI : (a₁ ≫ a₂).toFunctor.Braided :=
      letI := i₁; letI := i₂; (inferInstance : (a₁.toFunctor ⋙ a₂.toFunctor).Braided)
    letI : (b₁ ≫ b₂).toFunctor.Braided :=
      letI := i₃; letI := i₄; (inferInstance : (b₁.toFunctor ⋙ b₂.toFunctor).Braided)
    NatTrans.IsMonoidal (eqToHom (congrArg₂ (· ≫ ·) h₁ h₂) ≫ (Cat.Hom.isoMk θ.symm).hom ≫
      eqToHom (congrArg₂ (· ≫ ·) h₃ h₄).symm).toNatTrans := by
  subst h₁ h₂ h₃ h₄
  letI := i₁; letI := i₂; letI := i₃; letI := i₄
  simpa using (hθ i₁ i₂ i₃ i₄ HEq.rfl HEq.rfl HEq.rfl HEq.rfl)

/-- A comparison `θ : F₀ ⋙ F₁ ⋙ F₂ ⋙ F₃ ≅ G` conjugated by identifications of a
left-associated four-fold composite `((a₀ ≫ a₁) ≫ a₂) ≫ a₃` of arrows of `Cat` with the four
functors and of a single arrow `b` with `G` is monoidal, provided `θ` is monoidal for all braided
structures on the five functors heterogeneously equal to the given ones. -/
theorem isMonoidal_conj_comp_four {A₀ A₁ B₁ B₂ Z : Cat.{v', u'}}
    {mA₀ : MonoidalCategory A₀} {mA₁ : MonoidalCategory A₁} {mB₁ : MonoidalCategory B₁}
    {mB₂ : MonoidalCategory B₂} {mZ : MonoidalCategory Z}
    {bA₀ : BraidedCategory A₀} {bA₁ : BraidedCategory A₁} {bB₁ : BraidedCategory B₁}
    {bB₂ : BraidedCategory B₂} {bZ : BraidedCategory Z}
    {a₀ : A₀ ⟶ A₁} {a₁ : A₁ ⟶ B₁} {a₂ : B₁ ⟶ B₂} {a₃ : B₂ ⟶ Z} {b : A₀ ⟶ Z}
    {F₀ : A₀ ⥤ A₁} {F₁ : A₁ ⥤ B₁} {F₂ : B₁ ⥤ B₂} {F₃ : B₂ ⥤ Z} {G : A₀ ⥤ Z}
    (h₀ : a₀ = F₀.toCatHom) (h₁ : a₁ = F₁.toCatHom) (h₂ : a₂ = F₂.toCatHom)
    (h₃ : a₃ = F₃.toCatHom) (hG : b = G.toCatHom)
    (hF : ((a₀ ≫ a₁) ≫ a₂) ≫ a₃ = (F₀ ⋙ F₁ ⋙ F₂ ⋙ F₃).toCatHom)
    (i₀ : a₀.toFunctor.Braided) (i₁ : a₁.toFunctor.Braided) (i₂ : a₂.toFunctor.Braided)
    (i₃ : a₃.toFunctor.Braided) (iG : b.toFunctor.Braided) (θ : F₀ ⋙ F₁ ⋙ F₂ ⋙ F₃ ≅ G)
    (hθ : ∀ (j₀ : F₀.Braided) (j₁ : F₁.Braided) (j₂ : F₂.Braided) (j₃ : F₃.Braided)
      (jG : G.Braided), HEq i₀ j₀ → HEq i₁ j₁ → HEq i₂ j₂ → HEq i₃ j₃ → HEq iG jG →
      letI : F₀.LaxMonoidal := j₀.toMonoidal.toLaxMonoidal
      letI : F₁.LaxMonoidal := j₁.toMonoidal.toLaxMonoidal
      letI : F₂.LaxMonoidal := j₂.toMonoidal.toLaxMonoidal
      letI : F₃.LaxMonoidal := j₃.toMonoidal.toLaxMonoidal
      letI : G.LaxMonoidal := jG.toMonoidal.toLaxMonoidal
      NatTrans.IsMonoidal θ.hom) :
    letI : (a₀ ≫ a₁).toFunctor.Braided :=
      letI := i₀; letI := i₁; (inferInstance : (a₀.toFunctor ⋙ a₁.toFunctor).Braided)
    letI : ((a₀ ≫ a₁) ≫ a₂).toFunctor.Braided :=
      letI := i₂; (inferInstance : ((a₀ ≫ a₁).toFunctor ⋙ a₂.toFunctor).Braided)
    letI : (((a₀ ≫ a₁) ≫ a₂) ≫ a₃).toFunctor.Braided :=
      letI := i₃; (inferInstance : (((a₀ ≫ a₁) ≫ a₂).toFunctor ⋙ a₃.toFunctor).Braided)
    letI : b.toFunctor.Braided := iG
    NatTrans.IsMonoidal (eqToHom hF ≫ (Cat.Hom.isoMk θ).hom ≫ eqToHom hG.symm).toNatTrans := by
  subst h₀ h₁ h₂ h₃ hG
  have hθ' := hθ i₀ i₁ i₂ i₃ iG HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  let _ : MonoidalCategory A₀ := mA₀
  let _ : MonoidalCategory A₁ := mA₁
  let _ : MonoidalCategory B₁ := mB₁
  let _ : MonoidalCategory B₂ := mB₂
  let _ : MonoidalCategory Z := mZ
  let _ : BraidedCategory A₀ := bA₀
  let _ : BraidedCategory A₁ := bA₁
  let _ : BraidedCategory B₁ := bB₁
  let _ : BraidedCategory B₂ := bB₂
  let _ : BraidedCategory Z := bZ
  let _ : F₀.Braided := i₀
  let _ : F₁.Braided := i₁
  let _ : F₂.Braided := i₂
  let _ : F₃.Braided := i₃
  let _ : G.Braided := iG
  let _ : (F₀ ⋙ F₁).Braided := inferInstance
  let _ : ((F₀ ⋙ F₁) ⋙ F₂).Braided := inferInstance
  let _ : (((F₀ ⋙ F₁) ⋙ F₂) ⋙ F₃).Braided := inferInstance
  have hunit := hθ'.unit
  have htensor := hθ'.tensor
  show @NatTrans.IsMonoidal _ _ mA₀ _ _ mZ (((F₀ ⋙ F₁) ⋙ F₂) ⋙ F₃) G
    (eqToHom hF ≫ (Cat.Hom.isoMk θ).hom ≫ eqToHom rfl).toNatTrans _ _
  constructor
  · change Functor.LaxMonoidal.ε (((F₀ ⋙ F₁) ⋙ F₂) ⋙ F₃) ≫
        (eqToHom hF ≫ (Cat.Hom.isoMk θ).hom ≫ eqToHom rfl).toNatTrans.app (𝟙_ A₀) =
      Functor.LaxMonoidal.ε G
    simpa [Functor.LaxMonoidal.comp_ε, Functor.map_comp, Category.assoc] using hunit
  · intro X Y
    change Functor.LaxMonoidal.μ (((F₀ ⋙ F₁) ⋙ F₂) ⋙ F₃) X Y ≫
        (eqToHom hF ≫ (Cat.Hom.isoMk θ).hom ≫ eqToHom rfl).toNatTrans.app (X ⊗ Y) =
      ((eqToHom hF ≫ (Cat.Hom.isoMk θ).hom ≫ eqToHom rfl).toNatTrans.app X ⊗ₘ
        (eqToHom hF ≫ (Cat.Hom.isoMk θ).hom ≫ eqToHom rfl).toNatTrans.app Y) ≫
        Functor.LaxMonoidal.μ G X Y
    simpa [Functor.LaxMonoidal.comp_μ, Functor.map_comp, Category.assoc] using htensor X Y

/-- A natural transformation `θ : 𝟭 A ⋙ H ⟶ G` that is monoidal when read as a transformation
`H ⟶ G` is monoidal for the composite lax monoidal structure on `𝟭 A ⋙ H` built from the
canonical one on `𝟭 A`. -/
theorem isMonoidal_id_comp {A Z : Type*} [Category A] [Category Z]
    {mA : MonoidalCategory A} {mZ : MonoidalCategory Z} {H G : A ⥤ Z} {lH : H.LaxMonoidal}
    {lG : G.LaxMonoidal} (θ : 𝟭 A ⋙ H ⟶ G)
    (hθ : @NatTrans.IsMonoidal A _ mA Z _ mZ H G θ lH lG) :
    letI := mA; letI := mZ; letI := lH; letI := lG
    NatTrans.IsMonoidal θ := by
  letI := mA; letI := mZ; letI := lH; letI := lG
  constructor
  · have h := hθ.unit
    simp only [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε, Functor.map_id,
      Category.comp_id]
    exact h
  · intro X Y
    have h := hθ.tensor X Y
    simp only [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ, Functor.map_id,
      Category.comp_id]
    exact h

/-- A left-associated composite `((a₀ ≫ a₁) ≫ a₂) ≫ a₃` of arrows of `Cat` with `a₀` an identity
and `a₁, a₂, a₃` identified with functors is the arrow of the composite functor. -/
theorem cat_comp_four_eq {A B₁ B₂ Z : Cat.{v', u'}} {a₀ : A ⟶ A} {a₁ : A ⟶ B₁}
    {a₂ : B₁ ⟶ B₂} {a₃ : B₂ ⟶ Z} {F₁ : A ⥤ B₁} {F₂ : B₁ ⥤ B₂} {F₃ : B₂ ⥤ Z}
    (h₀ : a₀ = 𝟙 A) (h₁ : a₁ = F₁.toCatHom) (h₂ : a₂ = F₂.toCatHom) (h₃ : a₃ = F₃.toCatHom) :
    ((a₀ ≫ a₁) ≫ a₂) ≫ a₃ = (F₁ ⋙ F₂ ⋙ F₃).toCatHom := by
  subst h₀ h₁ h₂ h₃
  rfl

/-- A left-associated composite of three arrows of functors in `Cat` is the arrow of the
composite functor. -/
theorem cat_comp_three_eq {A B₁ B₂ Z : Type u'} [Category.{v'} A] [Category.{v'} B₁]
    [Category.{v'} B₂] [Category.{v'} Z] (F₁ : A ⥤ B₁) (F₂ : B₁ ⥤ B₂) (F₃ : B₂ ⥤ Z) :
    (F₁.toCatHom ≫ F₂.toCatHom) ≫ F₃.toCatHom = (F₁ ⋙ F₂ ⋙ F₃).toCatHom :=
  rfl

namespace PicardStackMorphism

variable {B : Type u} [Category.{v} B]
variable {P₀ P₁ P₂ P₃ P₄ : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}}
  {M₀ : ∀ X, MonoidalCategory (P₀.obj X)}
  {M₁ : ∀ X, MonoidalCategory (P₁.obj X)}
  {M₂ : ∀ X, MonoidalCategory (P₂.obj X)}
  {M₃ : ∀ X, MonoidalCategory (P₃.obj X)}
  {M₄ : ∀ X, MonoidalCategory (P₄.obj X)}
  {S₀ : ∀ X, letI := M₀ X; SymmetricCategory (P₀.obj X)}
  {S₁ : ∀ X, letI := M₁ X; SymmetricCategory (P₁.obj X)}
  {S₂ : ∀ X, letI := M₂ X; SymmetricCategory (P₂.obj X)}
  {S₃ : ∀ X, letI := M₃ X; SymmetricCategory (P₃.obj X)}
  {S₄ : ∀ X, letI := M₄ X; SymmetricCategory (P₄.obj X)}
  {R₀ : ∀ {X Y} (f : X ⟶ Y), letI := M₀ X; letI := M₀ Y; (P₀.map f).toFunctor.Monoidal}
  {R₁ : ∀ {X Y} (f : X ⟶ Y), letI := M₁ X; letI := M₁ Y; (P₁.map f).toFunctor.Monoidal}
  {R₂ : ∀ {X Y} (f : X ⟶ Y), letI := M₂ X; letI := M₂ Y; (P₂.map f).toFunctor.Monoidal}
  {R₃ : ∀ {X Y} (f : X ⟶ Y), letI := M₃ X; letI := M₃ Y; (P₃.map f).toFunctor.Monoidal}
  {R₄ : ∀ {X Y} (f : X ⟶ Y), letI := M₄ X; letI := M₄ Y; (P₄.map f).toFunctor.Monoidal}

/-- The component of a composite additive morphism is the composite of the components. -/
theorem comp_toStrongTrans_app (a : PicardStackMorphism P₀ P₁ M₀ M₁ S₀ S₁ R₀ R₁)
    (b : PicardStackMorphism P₁ P₂ M₁ M₂ S₁ S₂ R₁ R₂) (X : LocallyDiscrete B) :
    (a.comp b).toStrongTrans.app X = a.toStrongTrans.app X ≫ b.toStrongTrans.app X :=
  rfl

/-- The component of a reindexed additive morphism is the component at the image object. -/
theorem reindex_toStrongTrans_app {B' : Type*} [Category* B'] (k : B' ⥤ B)
    (a : PicardStackMorphism P₀ P₁ M₀ M₁ S₀ S₁ R₀ R₁) (X : LocallyDiscrete B') :
    (a.reindex k).toStrongTrans.app X = a.toStrongTrans.app (k.toPseudofunctor.obj X) :=
  rfl

/-- The component at `X` of a comparison between a left-associated four-fold composite of
additive morphisms and a fifth additive morphism, written as `θ : F₀ ⋙ F₁ ⋙ F₂ ⋙ F₃ ≅ G`
conjugated by the identifications of the components with functors, is monoidal (for the
composite's and the fifth morphism's own braided structures), provided `θ` is monoidal for all
braided structures on the five functors heterogeneously equal to the morphisms' own. -/
theorem isMonoidal_comp_four_conj
    (α₀ : PicardStackMorphism P₀ P₁ M₀ M₁ S₀ S₁ R₀ R₁)
    (α₁ : PicardStackMorphism P₁ P₂ M₁ M₂ S₁ S₂ R₁ R₂)
    (α₂ : PicardStackMorphism P₂ P₃ M₂ M₃ S₂ S₃ R₂ R₃)
    (α₃ : PicardStackMorphism P₃ P₄ M₃ M₄ S₃ S₄ R₃ R₄)
    (β : PicardStackMorphism P₀ P₄ M₀ M₄ S₀ S₄ R₀ R₄) (X : LocallyDiscrete B)
    (F₀ : P₀.obj X ⥤ P₁.obj X) (F₁ : P₁.obj X ⥤ P₂.obj X) (F₂ : P₂.obj X ⥤ P₃.obj X)
    (F₃ : P₃.obj X ⥤ P₄.obj X) (G : P₀.obj X ⥤ P₄.obj X)
    (h₀ : α₀.toStrongTrans.app X = F₀.toCatHom) (h₁ : α₁.toStrongTrans.app X = F₁.toCatHom)
    (h₂ : α₂.toStrongTrans.app X = F₂.toCatHom) (h₃ : α₃.toStrongTrans.app X = F₃.toCatHom)
    (hG : β.toStrongTrans.app X = G.toCatHom)
    (hF : (((α₀.comp α₁).comp α₂).comp α₃).toStrongTrans.app X =
      (F₀ ⋙ F₁ ⋙ F₂ ⋙ F₃).toCatHom)
    (θ : F₀ ⋙ F₁ ⋙ F₂ ⋙ F₃ ≅ G)
    (hθ : letI := M₀ X; letI := M₁ X; letI := M₂ X; letI := M₃ X; letI := M₄ X
      letI := S₀ X; letI := S₁ X; letI := S₂ X; letI := S₃ X; letI := S₄ X
      ∀ (j₀ : F₀.Braided) (j₁ : F₁.Braided) (j₂ : F₂.Braided) (j₃ : F₃.Braided)
        (jG : G.Braided), HEq (α₀.braided X) j₀ → HEq (α₁.braided X) j₁ →
        HEq (α₂.braided X) j₂ → HEq (α₃.braided X) j₃ → HEq (β.braided X) jG →
        letI : F₀.LaxMonoidal := j₀.toMonoidal.toLaxMonoidal
        letI : F₁.LaxMonoidal := j₁.toMonoidal.toLaxMonoidal
        letI : F₂.LaxMonoidal := j₂.toMonoidal.toLaxMonoidal
        letI : F₃.LaxMonoidal := j₃.toMonoidal.toLaxMonoidal
        letI : G.LaxMonoidal := jG.toMonoidal.toLaxMonoidal
        NatTrans.IsMonoidal θ.hom) :
    letI := M₀ X; letI := M₄ X; letI := S₀ X; letI := S₄ X
    letI := (((α₀.comp α₁).comp α₂).comp α₃).braided X; letI := β.braided X
    NatTrans.IsMonoidal (eqToHom hF ≫ (Cat.Hom.isoMk θ).hom ≫ eqToHom hG.symm).toNatTrans :=
  isMonoidal_conj_comp_four (mA₁ := M₁ X) (mB₁ := M₂ X) (mB₂ := M₃ X)
    (bA₁ := (S₁ X).toBraidedCategory) (bB₁ := (S₂ X).toBraidedCategory)
    (bB₂ := (S₃ X).toBraidedCategory)
    h₀ h₁ h₂ h₃ hG hF (α₀.braided X) (α₁.braided X) (α₂.braided X) (α₃.braided X)
    (β.braided X) θ hθ

/-- The component at `X` of a comparison between two composites of pairs of additive morphisms
with the same ends, written as `θ : G₁ ⋙ G₂ ≅ F₁ ⋙ F₂` and conjugated by the identifications of
the components with functors, is monoidal for the composites' own braided structures, provided
`θ.inv` is monoidal for all braided structures on the four functors heterogeneously equal to the
morphisms' own. The hypothesis on `θ` may be read with any monoidal and symmetric structures on
the two fibres of the second pair equal to the given ones. -/
theorem isMonoidal_comp_two_two_conj
    (α₁ : PicardStackMorphism P₀ P₁ M₀ M₁ S₀ S₁ R₀ R₁)
    (α₂ : PicardStackMorphism P₁ P₃ M₁ M₃ S₁ S₃ R₁ R₃)
    (β₁ : PicardStackMorphism P₀ P₂ M₀ M₂ S₀ S₂ R₀ R₂)
    (β₂ : PicardStackMorphism P₂ P₃ M₂ M₃ S₂ S₃ R₂ R₃) (X : LocallyDiscrete B)
    (F₁ : P₀.obj X ⥤ P₁.obj X) (F₂ : P₁.obj X ⥤ P₃.obj X)
    (G₁ : P₀.obj X ⥤ P₂.obj X) (G₂ : P₂.obj X ⥤ P₃.obj X)
    (h₁ : α₁.toStrongTrans.app X = F₁.toCatHom) (h₂ : α₂.toStrongTrans.app X = F₂.toCatHom)
    (h₃ : β₁.toStrongTrans.app X = G₁.toCatHom) (h₄ : β₂.toStrongTrans.app X = G₂.toCatHom)
    (hF : (α₁.comp α₂).toStrongTrans.app X = (F₁ ⋙ F₂).toCatHom)
    (hG : (β₁.comp β₂).toStrongTrans.app X = (G₁ ⋙ G₂).toCatHom)
    (θ : G₁ ⋙ G₂ ≅ F₁ ⋙ F₂)
    (m₂ : MonoidalCategory (P₂.obj X)) (m₃ : MonoidalCategory (P₃.obj X))
    (s₂ : letI := m₂; SymmetricCategory (P₂.obj X))
    (s₃ : letI := m₃; SymmetricCategory (P₃.obj X))
    (e₂ : m₂ = M₂ X) (e₃ : m₃ = M₃ X) (es₂ : HEq s₂ (S₂ X)) (es₃ : HEq s₃ (S₃ X))
    (hθ : letI := M₀ X; letI := M₁ X; letI := m₂; letI := m₃
      letI := S₀ X; letI := S₁ X; letI := s₂; letI := s₃
      ∀ (j₁ : F₁.Braided) (j₂ : F₂.Braided) (j₃ : G₁.Braided) (j₄ : G₂.Braided),
        HEq (α₁.braided X) j₁ → HEq (α₂.braided X) j₂ → HEq (β₁.braided X) j₃ →
        HEq (β₂.braided X) j₄ →
        letI : F₁.LaxMonoidal := j₁.toMonoidal.toLaxMonoidal
        letI : F₂.LaxMonoidal := j₂.toMonoidal.toLaxMonoidal
        letI : G₁.LaxMonoidal := j₃.toMonoidal.toLaxMonoidal
        letI : G₂.LaxMonoidal := j₄.toMonoidal.toLaxMonoidal
        NatTrans.IsMonoidal θ.inv) :
    letI := M₀ X; letI := M₃ X; letI := S₀ X; letI := S₃ X
    letI := (α₁.comp α₂).braided X; letI := (β₁.comp β₂).braided X
    NatTrans.IsMonoidal (eqToHom hF ≫ (Cat.Hom.isoMk θ.symm).hom ≫ eqToHom hG.symm).toNatTrans := by
  subst e₂ e₃
  obtain rfl := eq_of_heq es₂
  obtain rfl := eq_of_heq es₃
  exact isMonoidal_conj_four (mB₁ := M₁ X) (mB₂ := M₂ X)
    (bB₁ := (S₁ X).toBraidedCategory) (bB₂ := (S₂ X).toBraidedCategory)
    h₁ h₂ h₃ h₄ (α₁.braided X) (α₂.braided X) (β₁.braided X) (β₂.braided X) θ hθ

end PicardStackMorphism

end HodgeAtoms.Stack
