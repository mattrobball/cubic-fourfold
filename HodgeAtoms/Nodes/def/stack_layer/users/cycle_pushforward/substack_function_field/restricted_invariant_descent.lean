module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.stack_etale_descent_to_alg_space
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Restricted invariant descent: a morphism `u : h_D ⟶ A` to an algebraic space which is
invariant under pairs of maps into `D` whose composites into `W` through `p` are isomorphic
descends along the first projection `H = Y ×_W h_D ⟶ Y` (assumed representably etale and
surjective) to a morphism `k : Y ⟶ A` with `fst ≫ k = snd ≫ u`. No surjectivity of `p` or
of `g` is assumed. -/
@[blueprint "restricted_invariant_descent"]
theorem restrictedInvariantDescent {Y W : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y W) (D : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack D) W)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g p))
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g p))
    (A : AlgSpace.{u}) (uHom : StackInGroupoids.Hom (schemeStack D) (ofAlgSpace A))
    (hinv : ∀ (T : Scheme.{u}) (a b : T ⟶ D),
      Nonempty ((p.app ⟨op T⟩).toFunctor.obj
          (⟨⟨a⟩⟩ : (schemeStack D).toSchPseudofunctor.obj ⟨op T⟩) ≅
        (p.app ⟨op T⟩).toFunctor.obj
          (⟨⟨b⟩⟩ : (schemeStack D).toSchPseudofunctor.obj ⟨op T⟩)) →
      pt A.obj ((uHom.app ⟨op T⟩).toFunctor.obj
          (⟨⟨a⟩⟩ : (schemeStack D).toSchPseudofunctor.obj ⟨op T⟩)) =
        pt A.obj ((uHom.app ⟨op T⟩).toFunctor.obj
          (⟨⟨b⟩⟩ : (schemeStack D).toSchPseudofunctor.obj ⟨op T⟩))) :
    ∃ k : StackInGroupoids.Hom Y (ofAlgSpace A),
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g p).vcomp k =
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g p).vcomp uHom := by
  let fstH : StackInGroupoids.Hom (twoFibreProductStack g p) Y :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g p
  let sndH : StackInGroupoids.Hom (twoFibreProductStack g p) (schemeStack D) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g p
  have hOverlap :
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fstH fstH).vcomp (sndH.vcomp uHom) =
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fstH fstH).vcomp (sndH.vcomp uHom) := by
    apply strongTrans_eq_of_pt
    intro T ω
    rcases ω with ⟨h1, h2, iω⟩
    rcases h1 with ⟨y1, d1, c1⟩
    rcases h2 with ⟨y2, d2, c2⟩
    rcases d1 with ⟨⟨a⟩⟩
    rcases d2 with ⟨⟨b⟩⟩
    have iy : y1 ≅ y2 := iω
    exact hinv T a b ⟨c1.symm ≪≫ (g.app ⟨op T⟩).toFunctor.mapIso iy ≪≫ c2⟩
  obtain ⟨k, hk, -⟩ := stackEtaleDescent_toAlgSpace fstH hEt hSurj A
    (sndH.vcomp uHom) hOverlap
  exact ⟨k, hk⟩

end HodgeAtoms.Stack
