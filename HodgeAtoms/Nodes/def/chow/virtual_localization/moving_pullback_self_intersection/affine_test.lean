module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.test_lift

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Affine generating arrows for the pullback of a surjective étale chart. -/
theorem exists_affine_chart_tests {X : StackInGroupoids.{u}} {A S : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack A) X)
    (he : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (x : X.toSchPseudofunctor.obj ⟨op S⟩) :
    ∃ R : Presieve S, Sieve.generate R ∈ Scheme.fppfTopology S ∧
      ∀ ⦃Q : Scheme.{u}⦄ (f : Q ⟶ S), R f →
        IsAffine Q ∧ ∃ v : Q ⟶ A, Nonempty
          ((a.app ⟨op Q⟩).toFunctor.obj (schemePt v) ≅
            (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) := by
  obtain ⟨U, p, he', hs', h⟩ := exists_etale_test_lift a he hs x
  let C := U.affineCover
  refine ⟨Presieve.ofArrows C.X (fun i => C.f i ≫ p), ?_, ?_⟩
  · apply Precoverage.generate_mem_toGrothendieck
    apply (Scheme.ofArrows_mem_precoverage_iff (@Flat ⊓ @LocallyOfFinitePresentation)).mpr
    refine ⟨?_, fun i => ⟨inferInstance, inferInstance⟩⟩
    intro s
    obtain ⟨u, rfl⟩ := hs'.surj s
    obtain ⟨v, hv⟩ := C.covers u
    exact ⟨C.idx u, v, (Scheme.Hom.comp_apply ..).trans (congrArg p hv)⟩
  · rintro Q f ⟨i⟩
    exact ⟨inferInstance, h (C.f i)⟩

end HodgeAtoms.Stack
