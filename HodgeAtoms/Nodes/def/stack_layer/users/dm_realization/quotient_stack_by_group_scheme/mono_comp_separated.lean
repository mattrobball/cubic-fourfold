module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Separatedness after composing with a monomorphism

If `p : G ⟶ h_T` is separated and `m : F ⟶ G` is a monomorphism of presheaves of sets on
schemes, then `m ≫ p` is separated: its diagonal is the base change of the diagonal of `p`
along the map of fibre products induced by `m`, because that square of diagonals is a pullback
by cancellation of `m`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- If `m : F ⟶ G` is a monomorphism of presheaves of sets on schemes and `p : G ⟶ h_T`
is separated, then the composite `m ≫ p` is separated. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.mono_comp_separated"]
theorem isSeparatedHom_comp_of_mono {F G : SchemePresheaf.{u}} {T : Scheme.{u}}
    (m : F ⟶ G) [Mono m] (p : G ⟶ yoneda.obj T) (hp : IsSeparatedHom p) :
    IsSeparatedHom (m ≫ p) := by
  refine (isSeparatedHom_iff (m ≫ p)).mpr ?_
  have hp' : MorphismProperty.presheaf @IsClosedImmersion.{u} (pullback.diagonal p) :=
    (isSeparatedHom_iff p).mp hp
  have : (MorphismProperty.presheaf @IsClosedImmersion.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
      (P := @IsClosedImmersion.{u})
  let φ : pullback (m ≫ p) (m ≫ p) ⟶ pullback p p :=
    pullback.lift (pullback.fst (m ≫ p) (m ≫ p) ≫ m) (pullback.snd (m ≫ p) (m ≫ p) ≫ m) (by
      simp only [Category.assoc]
      exact pullback.condition)
  have hcomm : m ≫ pullback.diagonal p = pullback.diagonal (m ≫ p) ≫ φ := by
    apply pullback.hom_ext <;> simp [φ]
  have hpb : IsPullback m (pullback.diagonal (m ≫ p)) (pullback.diagonal p) φ := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm
      (fun s => s.snd ≫ pullback.fst (m ≫ p) (m ≫ p)) (fun s => ?_) (fun s => ?_)
      (fun s l _ hl => ?_))
    · have h := congrArg (· ≫ pullback.fst p p) s.condition
      simpa [φ, Category.assoc] using h.symm
    · have hf : (s.snd ≫ pullback.fst (m ≫ p) (m ≫ p)) ≫ m = s.fst := by
        have h := congrArg (· ≫ pullback.fst p p) s.condition
        simpa [φ, Category.assoc] using h.symm
      have hs : (s.snd ≫ pullback.snd (m ≫ p) (m ≫ p)) ≫ m = s.fst := by
        have h := congrArg (· ≫ pullback.snd p p) s.condition
        simpa [φ, Category.assoc] using h.symm
      have key : s.snd ≫ pullback.fst (m ≫ p) (m ≫ p) =
          s.snd ≫ pullback.snd (m ≫ p) (m ≫ p) :=
        (cancel_mono m).1 (by rw [hf, hs])
      apply pullback.hom_ext
      · simp
      · simpa using key
    · have h := congrArg (· ≫ pullback.fst (m ≫ p) (m ≫ p)) hl
      simpa [Category.assoc] using h
  exact MorphismProperty.of_isPullback hpb hp'

end HodgeAtoms.Stack
