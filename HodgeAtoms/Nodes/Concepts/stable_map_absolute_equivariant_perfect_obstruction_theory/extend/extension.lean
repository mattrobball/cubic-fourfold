module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.Equivalence
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.Universal
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.IsStack
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section
open CategoryTheory Limits Opposite Bicategory Pseudofunctor Pseudofunctor.StrongTrans
open TauCeti.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Transport an extension through an invertible comparison of the
two ambient objects in a bicategory. -/
theorem exists_extension_of_equivalence_square {B : Type*} [Bicategory B]
    {F G F' G' H : B} (φ : F ⟶ G) (ψ : F ⟶ H) (s : F ⟶ F') (t : G ⟶ G')
    (e : Bicategory.Equivalence F' G') (g : F' ⟶ H)
    (i : φ ≫ t ≅ s ≫ e.hom) (h : s ≫ g ≅ ψ) :
    ∃ Ψ : G ⟶ H, Nonempty (φ ≫ Ψ ≅ ψ) := by
  let j : φ ≫ (t ≫ e.inv) ≅ s :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso i _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso s e.unit.symm ≪≫ ρ_ s
  exact ⟨(t ≫ e.inv) ≫ g, ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso j g ≪≫ h⟩⟩

/-- Extend a family over a fully faithful inclusion whose image covers
locally. The extension comes with the isomorphism on the original tests. -/
theorem extendAlongLocallyFullEmbedding
    {C : Type 1} [Category.{0} C] [HasPullbacks C]
    (J : GrothendieckTopology C)
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0,1}}
    [F.IsPrestack J] [G.IsPrestack J] [H.IsStack J]
    (hJ : ∀ ⦃U : C⦄, ∀ R ∈ J U, ∃ (ι : Type) (X : ι → C) (f : ∀ i, X i ⟶ U),
      Sieve.ofArrows X f ∈ J U ∧ Sieve.ofArrows X f ≤ R)
    (φ : F ⟶ G) (hφ : ∀ U : C, (φ.app (.mk (op U))).toFunctor.FullyFaithful)
    [φ.IsLocallyEssSurj J] (ψ : F ⟶ H) :
    ∃ Ψ : G ⟶ H, Nonempty (φ ≫ Ψ ≅ ψ) := by
  have : (stackification.{0} J F).IsStack J := isStack_stackification J F hJ
  let f := stackificationMap.{0} J φ
  have hf : ∀ a, (f.app a).toFunctor.IsEquivalence :=
    fun a => isEquivalence_stackificationMap_app.{0} J φ hφ a.as.unop
  let e := f.equivalenceOfIsEquivalence
  let g := stackificationLift.{0,0,1} J ψ
  let t := toStackification.{0,0,1} J G
  let s := toStackification.{0,0,1} J F
  exact exists_extension_of_equivalence_square φ ψ s t e g
    (toStackificationCompStackificationMapIso.{0,0,1} J φ).symm
    (toStackificationCompStackificationLiftIso.{0,0,1} J ψ)

end HodgeAtoms
