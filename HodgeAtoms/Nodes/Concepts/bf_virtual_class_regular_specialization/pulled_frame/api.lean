module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frame
import all HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frame

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

theorem isPulledConormalFrame_iff (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (e : g ≫ p ≅ p' ≫ i)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (A : RelativeDmCotangentPresentation p) (A' : RelativeDmCotangentPresentation p')
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS)
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.neg.dual)
    (W' : RelativeConeEmbeddingChart p') {n : ℕ}
    (w : letI := W'.isClosedImmersion; Fin n → Γ(W'.i.conormal.obj, ⊤))
    (s : Fin n → (stackFiniteLocallyFree_pullback g N).carrier.val.obj (op W'.point)) :
    IsPulledConormalFrame g i e hX hX' hS hS' A A' P m N dualIso W' w s ↔
    IsConormalFrame hX' hS' A' ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).map P.differential)
      ((pullbackPresentationIso g hX hX' P).hom ≫ (dmStackDerivedPullback g hX hX').map m ≫
        (RelativeDmCotangentDescent hX hX' hS hS' p p' g i e A A').val)
      (stackFiniteLocallyFree_pullback g N) (dualTermIso hX hX' g N P.neg P.neg_locallyFree dualIso) W' w s := Iff.rfl

end HodgeAtoms.Stack
