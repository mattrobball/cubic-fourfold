module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.CategoryTheory.MorphismProperty.Descent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Formal unramifiedness from étale geometric fibres

Step 4 of assessment 336 for `dm_from_finite_stabilizers`: a scheme morphism
locally of finite type whose fibre over every algebraically closed field-valued
point of the target is étale is formally unramified. The fibre over an arbitrary
field-valued point is handled by faithfully flat descent along the algebraic
closure, after pullback pasting identifies the two-step fibre with the
geometric fibre.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `f : X ⟶ T` be a morphism of schemes in universe `u`, locally of finite
type. Suppose that for every algebraically closed field `K` in universe `u` and
every morphism `s : Spec K ⟶ T`, the geometric fibre `pullback.snd f s` is
étale. Then `f` is formally unramified. No quasi-compactness or noetherian
hypothesis is assumed. -/
@[blueprint "def.stack_layer.users.dm_realization.formally_unramified_of_etale_geometric_fibres"]
theorem formallyUnramified_of_etale_geometricFibres {X T : Scheme.{u}} (f : X ⟶ T)
    [LocallyOfFiniteType f]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T),
      Etale (pullback.snd f s)) :
    FormallyUnramified f := by
  refine f.formallyUnramified_of_formallyUnramified_baseChange_field fun K _ s => ?_
  -- Descend formal unramifiedness of `pullback.snd f s` along the faithfully
  -- flat field extension `K ⟶ AlgebraicClosure K`.
  refine CategoryTheory.MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @FormallyUnramified.{u})
    (Q := @Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u})
    (f := pullback.snd f s)
    (g := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ ?_
  -- Pullback pasting: the two-step fibre is the geometric fibre over the
  -- composite point `Spec (AlgebraicClosure K) ⟶ T`, which is étale by `h`.
  have hsbar : Etale (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ s)) :=
    h (AlgebraicClosure K) _
  have heta : Etale ((pullbackLeftPullbackSndIso f s
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).hom ≫
      pullback.snd f
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ s)) := by
    haveI : Etale (pullbackLeftPullbackSndIso f s
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).hom :=
      inferInstance
    haveI := hsbar
    infer_instance
  rw [pullbackLeftPullbackSndIso_hom_snd] at heta
  exact @AlgebraicGeometry.Etale.instFormallyUnramified _ _ _ heta

end HodgeAtoms.Stack
