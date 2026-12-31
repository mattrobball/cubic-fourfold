module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.ambient_equivalence

/-!
# An equivalence of stacks from equivalences of total categories on two sites

Let the total category of a stack `W` over `X` be the one of a pseudofunctor `Q` on the points of
`X`, and that of a stack `E` over `M` the one of a pseudofunctor `P` on another category `Z`. An
equivalence of total categories from `Q` to a pseudofunctor equivalent to `P`, over a map from `X`
to `M`, gives an equivalence from `W` to `E` over it.
-/

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Let `ε` identify the total category of `W` over `X` with the one of `Q`, let `model` identify
that of `E` over `M` with the one of `P`, let `Φ` be an equivalence of total categories from `Q` to
`Q'` over the functor from `X` to `Z` given by `g : X ⟶ M` and a fully faithful functor from the
points of `M` to `Z`, and `κ` an equivalence from `Q'` to `P`. Then there is an equivalence from `W`
to `E` which corresponds to `Φ` followed by `κ`, with a two-cell over `M` and the base components
of the correspondence. -/
theorem exists_ambient_equivalence_of_total {W X Ecal M : StackInGroupoids.{0}}
    (pW : StackInGroupoids.Hom W X) (g : StackInGroupoids.Hom X M) (p : StackInGroupoids.Hom Ecal M)
    {Z : Type*} [Category* Z] {bc : M.toSchPseudofunctor.CoGrothendieck ⥤ Z} (hbc : bc.FullyFaithful)
    {Q : LocallyDiscrete X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ᵖ Cat}
    {Q' P : LocallyDiscrete Zᵒᵖ ⥤ᵖ Cat}
    (ε : W.toSchPseudofunctor.CoGrothendieck ≌ Q.CoGrothendieck)
    (hε : ε.functor ⋙ Pseudofunctor.CoGrothendieck.forget Q ≅ map pW)
    (Φ : Q.CoGrothendieck ⥤ Q'.CoGrothendieck) (hΦ : Φ.IsEquivalence)
    (β : Φ ⋙ Pseudofunctor.CoGrothendieck.forget Q' ≅
      Pseudofunctor.CoGrothendieck.forget Q ⋙ map g ⋙ bc)
    (κ : Bicategory.Equivalence Q' P)
    (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌ P.CoGrothendieck)
    (hModel : model.functor ⋙ Pseudofunctor.CoGrothendieck.forget P ≅ map p ⋙ bc) :
    ∃ (w : Bicategory.Equivalence W.toSchPseudofunctor Ecal.toSchPseudofunctor)
      (cell : w.hom ≫ p ≅ pW ≫ g)
      (τ : map w.hom ⋙ model.functor ≅ ε.functor ⋙ Φ ⋙ map κ.hom),
      ∀ a, (τ.hom.app a).base ≫ β.hom.app (ε.functor.obj a) ≫ (map g ⋙ bc).map (hε.hom.app a) =
        hModel.hom.app ((map w.hom).obj a) ≫ bc.map (totalModificationComponent cell a).hom := by
  have hκ : (map κ.hom).IsEquivalence :=
    coGrothendieckMap_isEquivalence κ.hom fun a => κ.isEquivalence_hom_app a
  let Ψ : W.toSchPseudofunctor.CoGrothendieck ≌ P.CoGrothendieck :=
    ε.trans (Φ.asEquivalence.trans (map κ.hom).asEquivalence)
  let hΨ : Ψ.functor ⋙ Pseudofunctor.CoGrothendieck.forget P ≅ map pW ⋙ map g ⋙ bc :=
    (Functor.isoWhiskerLeft ε.functor β :
        Ψ.functor ⋙ Pseudofunctor.CoGrothendieck.forget P ≅
          ε.functor ⋙ Pseudofunctor.CoGrothendieck.forget Q ⋙ map g ⋙ bc) ≪≫
      (Functor.isoWhiskerRight hε (map g ⋙ bc) :
        ε.functor ⋙ Pseudofunctor.CoGrothendieck.forget Q ⋙ map g ⋙ bc ≅
          map pW ⋙ map g ⋙ bc)
  obtain ⟨w, τ, cell, h⟩ := exists_ambient_equivalence pW g p
    (Pseudofunctor.CoGrothendieck.forget P) bc hbc Ψ model hModel hΨ
  exact ⟨w, cell, τ, h⟩

end HodgeAtoms.Stack
