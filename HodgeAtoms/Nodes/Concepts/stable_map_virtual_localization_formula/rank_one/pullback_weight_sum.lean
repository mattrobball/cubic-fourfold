module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.pullback_dual_twist
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.pullback_dual_sum
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false
attribute [local instance high] TauCeti.Ring.IsNagata.toIsNoetherian

variable {k : Type} [Field k]
local notation "G" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Act" X:max => trivialCoherentAction (yonedaGrp.obj G) (X).val
local notation "lineOf" χ:max => torusCharacterLine
  (splitTorusOverSpecIso k (ULift.{0} (Fin 1))).symm
  (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) χ)

/-- A presentation by the list of character twists presents the moving weight bundle. -/
theorem movingWeightBundle_eq_map (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OnBase F))
    (p : StackInGroupoids.Hom (stackActionQuotient G F (Act F)).toOver.left (OnBase F).toOver.left)
    (l : List (Fin 1 →₀ ℤ))
    (B : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).toOver.left)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G F (Act F)).toOver.left)
    (h : Nonempty (N.carrier ≅
      ((l.map fun χ => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p (B χ))
        (stackFiniteLocallyFree_pullback (stackActionQuotientForget G F (Act F)).left
          (lineOf (-χ)))).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)).carrier)) :
    Nonempty (N.carrier ≅
      (movingWeightBundle (trivialEquivariantDMStack F hF 1) p l (fun χ => B χ.val)).carrier) := by
  let W := fun χ => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p (B χ))
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget G F (Act F)).left (lineOf (-χ)))
  rw [movingWeightBundle_eq]
  rw [← List.attach_map_val (l := l) (f := W)] at h
  exact h

/-- If the dual bundle splits as a sum of character twists on a trivial quotient,
the pulled-back bundle is the moving weight bundle of the restricted dual coefficients. -/
theorem pullback_dual_weight_sum
    (F L : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OnBase F)) (hL : IsSeparatedDMFiniteType (OnBase L))
    (f : (Act F).action ⟶ (Act L).action)
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F (Act F) (𝟙 _) d)
    {u : _} (hu : IsTorsorQuotientCoconeEvaluation (𝟙 G) L L (Act L) (𝟙 _) u)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G L (Act L)).toOver.left)
    (B : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase L).X)
    (l : List (Fin 1 →₀ ℤ)) :
    ((stackFiniteLocallyFree_dual N).carrier ≅
      ((l.map (fun χ => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection G L u hu).left (B χ)) (stackFiniteLocallyFree_pullback (stackActionQuotientForget G L (Act L)).left (lineOf χ)))).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)).carrier) →
    Nonempty ((stackFiniteLocallyFree_pullback (stackActionQuotientMap G F L (Act F) (Act L) f).left N).carrier ≅
      (movingWeightBundle (trivialEquivariantDMStack F hF 1) (trivialActionQuotientProjection G F d hd).left l
        fun χ => stackFiniteLocallyFree_pullback (coherentActionUnderlyingMap G F (Act F) L (Act L) f).left (stackFiniteLocallyFree_dual (B χ.val))).carrier) := by
  intro e
  exact movingWeightBundle_eq_map F hF (trivialActionQuotientProjection G F d hd).left l
    (fun χ => stackFiniteLocallyFree_pullback (coherentActionUnderlyingMap G F (Act F) L (Act L) f).left (stackFiniteLocallyFree_dual (B χ)))
    (stackFiniteLocallyFree_pullback (stackActionQuotientMap G F L (Act F) (Act L) f).left N)
    (pullback_dual_foldr_carrierIso (stackActionQuotientMap G F L (Act F) (Act L) f).left N (fun χ => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection G L u hu).left (B χ)) (stackFiniteLocallyFree_pullback (stackActionQuotientForget G L (Act L)).left (lineOf χ)))
      (fun χ => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection G F d hd).left
        (stackFiniteLocallyFree_pullback (coherentActionUnderlyingMap G F (Act F) L (Act L) f).left (stackFiniteLocallyFree_dual (B χ))))
        (stackFiniteLocallyFree_pullback (stackActionQuotientForget G F (Act F)).left (lineOf (-χ))))
      (fun χ => pullback_dual_weight_twist F L hL.1 hL.2.1 f hd hu (B χ) χ) l e)

end HodgeAtoms
