module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso

/-! # Pulling modules on BT back to a mixed space -/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Point" => Over.mk (𝟙 S)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) Point

/-- A module on `BT`, pulled back to a mixed space through the classifying map of the pair, is
its pullback through the projection to the stack `Q`. -/
theorem EdidinGrahamStablePair.exists_mixed_pullback_carrierIso {t : ℕ} {v d : ℤ}
    {Q : StackOver S} (a : EdidinGrahamStablePair (K := K) t v d) (q : StackOver.Hom Q (BT t))
    {P : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Q.X P)
    (p : StackInGroupoids.Hom P (BT t).X)
    (τ : @Iso _ Pseudofunctor.StrongTrans.homCategory (f.vcomp p)
      (q.left : StackInGroupoids.Hom Q.X (BT t).X)) :
    ∃ (m : StackInGroupoids.Hom (a.mixed q).X (schemeStack a.pair.quotient.left))
      (c : StackInGroupoids.Hom (schemeStack a.pair.quotient.left) (BT t).X),
      ∀ E : StackFiniteLocallyFreeModule (BT t).X,
        Nonempty ((stackFiniteLocallyFree_pullback m
            (stackFiniteLocallyFree_pullback c E)).carrier ≅
          (stackFiniteLocallyFree_pullback ((a.toQuotient q).left.vcomp f)
            (stackFiniteLocallyFree_pullback p E)).carrier) := by
  let m : StackInGroupoids.Hom (a.mixed q).X (schemeStack a.pair.quotient.left) :=
    (StackOver.twoFibreProductSnd q a.classifying).left
  let c : StackInGroupoids.Hom (schemeStack a.pair.quotient.left) (BT t).X := a.classifying.left
  let fst : StackInGroupoids.Hom (a.mixed q).X Q.X := (a.toQuotient q).left
  let w : StackInGroupoids.Hom (a.mixed q).X (BT t).X := m.vcomp c
  have square : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (fst.vcomp (q.left : StackInGroupoids.Hom Q.X (BT t).X)) w :=
    TauCeti.Stack.twoFiberProduct.iso _ _
  let fst' : (a.mixed q).X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor := fst
  let f' : Q.X.toSchPseudofunctor ⟶ P.toSchPseudofunctor := f
  let p' : P.toSchPseudofunctor ⟶ (BT t).X.toSchPseudofunctor := p
  let q' : Q.X.toSchPseudofunctor ⟶ (BT t).X.toSchPseudofunctor := q.left
  let w' : (a.mixed q).X.toSchPseudofunctor ⟶ (BT t).X.toSchPseudofunctor := w
  have τ' : f' ≫ p' ≅ q' := τ
  have square' : fst' ≫ q' ≅ w' := square
  have σ : (fst' ≫ f') ≫ p' ≅ w' :=
    Bicategory.associator fst' f' p' ≪≫ Bicategory.whiskerLeftIso fst' τ' ≪≫ square'
  refine ⟨m, c, fun E => ?_⟩
  obtain ⟨x⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso (fst.vcomp f) p
    w σ E
  obtain ⟨y⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso m c
    w (Iso.refl _) E
  exact ⟨y ≪≫ x.symm⟩

end HodgeAtoms.Stack
