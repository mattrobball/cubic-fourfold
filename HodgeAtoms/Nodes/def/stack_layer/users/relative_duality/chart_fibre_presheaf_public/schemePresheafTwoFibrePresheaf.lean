module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.categoricalPullbackULift_eq_of_hom

/-!
# The fibre product presheaf of two charts of a pseudofunctor

For charts `(V₁, v₁)`, `(V₂, v₂)` of a pseudofunctor `X` on schemes, the presheaf of sets
`T ↦ CategoricalPullback (v₁ at T) (v₂ at T)`, with restriction that of the
2-fibre product of `v₁` and `v₂`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}

variable {U₁ U₂ : AlgebraicSpaceEtaleObject X P}



/-- The fibre-product presheaf of two scheme presheaves over a common pseudofunctor, with
restrictions induced by the 2-fibre product of their associated discrete pseudofunctors. -/
@[blueprint "def.stack_layer.scheme_presheaf_two_fibre_presheaf"]
def schemePresheafTwoFibrePresheaf {S : SchPseudofunctor.{u}}
    (F G : SchemePresheaf.{u})
    (q : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).StrongTrans S)
    (g : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} G).StrongTrans S) :
    SchemePresheaf.{u} where
  obj T := CategoricalPullback
    (CategoryTheory.ULift.upFunctor ⋙ (q.app ⟨T⟩).toFunctor)
    (CategoryTheory.ULift.upFunctor ⋙ (g.app ⟨T⟩).toFunctor)
  map {T T'} u := TypeCat.ofHom fun p =>
    (fun c : CategoricalPullback (q.app ⟨T'⟩).toFunctor (g.app ⟨T'⟩).toFunctor =>
      (⟨c.fst.down, c.snd.down, c.iso⟩ :
        CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (q.app ⟨T'⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (g.app ⟨T'⟩).toFunctor)))
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q g u).obj
        (⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩ :
          CategoricalPullback (q.app ⟨T⟩).toFunctor (g.app ⟨T⟩).toFunctor))
  map_id T := by
    ext p
    exact congrArg
      (fun c : CategoricalPullback (q.app ⟨T⟩).toFunctor (g.app ⟨T⟩).toFunctor =>
        (⟨c.fst.down, c.snd.down, c.iso⟩ :
          CategoricalPullback
            (CategoryTheory.ULift.upFunctor ⋙ (q.app ⟨T⟩).toFunctor)
            (CategoryTheory.ULift.upFunctor ⋙ (g.app ⟨T⟩).toFunctor)))
      (categoricalPullbackULift_eq_of_hom ((twoFibreProductMapId.{u, u + 1} q g T).hom.app
        (⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩ :
          CategoricalPullback (q.app ⟨T⟩).toFunctor (g.app ⟨T⟩).toFunctor)))
  map_comp {T T' T''} u w := by
    ext p
    exact congrArg
      (fun c : CategoricalPullback (q.app ⟨T''⟩).toFunctor (g.app ⟨T''⟩).toFunctor =>
        (⟨c.fst.down, c.snd.down, c.iso⟩ :
          CategoricalPullback
            (CategoryTheory.ULift.upFunctor ⋙ (q.app ⟨T''⟩).toFunctor)
            (CategoryTheory.ULift.upFunctor ⋙ (g.app ⟨T''⟩).toFunctor)))
      (categoricalPullbackULift_eq_of_hom ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} q g u w (u ≫ w) rfl).hom.app
        (⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩ :
          CategoricalPullback (q.app ⟨T⟩).toFunctor (g.app ⟨T⟩).toFunctor)))


end HodgeAtoms.Stack
