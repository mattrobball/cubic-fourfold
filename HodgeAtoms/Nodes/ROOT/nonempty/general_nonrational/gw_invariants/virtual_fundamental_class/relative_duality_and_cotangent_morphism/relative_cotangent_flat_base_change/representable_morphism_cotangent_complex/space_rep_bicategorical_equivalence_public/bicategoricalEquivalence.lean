module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A space representation assembles into an equivalence of pseudofunctors.
Coherence follows from uniqueness of arrows in the equivalent discrete fibres. -/
@[blueprint "space_rep_bicategorical_equivalence"]
def SpaceRep.bicategoricalEquivalence {F G : SchPseudofunctor.{u}}
    {f : F ⟶ G} {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor ⟶ G}
    (R : SpaceRep f t) :
    Bicategory.Equivalence (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t) := by
  let A := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space
  let B := TauCeti.Stack.twoFiberProduct.{u + 1, u} f t
  let E (b : LocallyDiscrete Scheme.{u}ᵒᵖ) : CategoryTheory.Equivalence (A.obj b) (B.obj b) := by
    letI := R.isEquivalence b.as
    exact (R.equiv b.as).asEquivalence
  have thinA (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj b) (k l : x ⟶ y) : k = l := by
    let x' : ULift.{u + 1} (Discrete (R.space.obj b.as)) := x
    let y' : ULift.{u + 1} (Discrete (R.space.obj b.as)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
  have thin (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x y : B.obj b) (k l : x ⟶ y) : k = l :=
    (E b).inverse.map_injective (thinA b _ _ _ _)
  let v : A ⟶ B := {
    app b := (E b).functor.toCatHom
    naturality u := Cat.Hom.isoMk (R.naturality u.as)
    naturality_naturality _ := by ext x; exact thin _ _ _ _ _
    naturality_id _ := by ext x; exact thin _ _ _ _ _
    naturality_comp _ _ := by ext x; exact thin _ _ _ _ _ }
  let w : B ⟶ A := {
    app b := (E b).inverse.toCatHom
    naturality {b b'} u := Cat.Hom.isoMk (by
      let a := (A.map u).toFunctor
      let c := (B.map u).toFunctor
      calc
        c ⋙ (E b').inverse ≅ ((E b).inverse ⋙ (E b).functor) ⋙ (c ⋙ (E b').inverse) :=
          (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (E b).counitIso.symm _
        _ ≅ (E b).inverse ⋙ (((E b).functor ⋙ c) ⋙ (E b').inverse) :=
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm
        _ ≅ (E b).inverse ⋙ ((a ⋙ (E b').functor) ⋙ (E b').inverse) :=
          Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (R.naturality u.as).symm _)
        _ ≅ (E b).inverse ⋙ a :=
          Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft _ (E b').unitIso.symm ≪≫ Functor.rightUnitor _))
    naturality_naturality _ := by ext x; exact thinA _ _ _ _ _
    naturality_id _ := by ext x; exact thinA _ _ _ _ _
    naturality_comp _ _ := by ext x; exact thinA _ _ _ _ _ }
  let η : 𝟙 A ≅ v ≫ w :=
    Pseudofunctor.StrongTrans.isoMk (fun b => Cat.Hom.isoMk (E b).unitIso)
      (by intros; ext x; exact thinA _ _ _ _ _)
  let ε : w ≫ v ≅ 𝟙 B :=
    Pseudofunctor.StrongTrans.isoMk (fun b => Cat.Hom.isoMk (E b).counitIso)
      (by intros; ext x; exact thin _ _ _ _ _)
  exact Bicategory.Equivalence.mkOfAdjointifyCounit η ε


end HodgeAtoms.Stack
