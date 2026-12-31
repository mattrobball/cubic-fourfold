module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_summand
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_summand

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The arrow that makes a theory a summand of itself is an isomorphism. -/
theorem TheorySummand.isIso_refl_arrow {X A : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {hA : IsAlgebraicStack A}
    {i : X.toSchPseudofunctor ⟶ A.toSchPseudofunctor}
    (E : RelativePerfectObstructionTheory i hX hA) :
    IsIso (TheorySummand.refl E).arrow :=
  inferInstanceAs (IsIso ((dmDerivedPullbackIdentityIso X hX).hom.app (Q.obj E.resolution)))

/-- The arrow of a composite of summands: the comparison of the two pullbacks, the pullback
of the first arrow, then the second arrow. -/
theorem TheorySummand.comp_arrow {X A Y D P D' : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {hA : IsAlgebraicStack A}
    {hY : IsDeligneMumford Y} {hD : IsAlgebraicStack D}
    {hP : IsDeligneMumford P} {hD' : IsAlgebraicStack D'}
    {i : X.toSchPseudofunctor ⟶ A.toSchPseudofunctor}
    {k : Y.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {k' : P.toSchPseudofunctor ⟶ D'.toSchPseudofunctor}
    {E : RelativePerfectObstructionTheory i hX hA}
    {G : RelativePerfectObstructionTheory k hY hD}
    {G' : RelativePerfectObstructionTheory k' hP hD'}
    {π : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {x : P.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (S : TheorySummand E G π) (T : TheorySummand G G' x) :
    (S.comp T).arrow =
      ((dmDerivedPullbackCompIso π x hX hY hP).app (Q.obj E.resolution)).hom ≫
        (dmStackDerivedPullback x hY hP).map S.arrow ≫ T.arrow := by
  rfl

/-- Moving a summand along an equality of the maps changes its arrow by an isomorphism of
its source. -/
theorem TheorySummand.cast_arrow {S : Scheme.{0}} {P X : StackOver S}
    {A D : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X.X} {hA : IsAlgebraicStack A}
    {hP : IsDeligneMumford P.X} {hD : IsAlgebraicStack D}
    {i : X.X.toSchPseudofunctor ⟶ A.toSchPseudofunctor}
    {k : P.X.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {E : RelativePerfectObstructionTheory i hX hA}
    {G : RelativePerfectObstructionTheory k hP hD}
    {y y' : StackOver.Hom P X} (h : y' = y) (T : TheorySummand E G y.left) :
    ∃ c : (dmStackDerivedPullback y'.left hX hP).obj (Q.obj E.resolution) ≅
        (dmStackDerivedPullback y.left hX hP).obj (Q.obj E.resolution),
      (cast (congrArg (fun z : StackOver.Hom P X => TheorySummand E G z.left) h.symm) T).arrow =
        c.hom ≫ T.arrow := by
  subst h
  exact ⟨Iso.refl _, (Category.id_comp _).symm⟩

end HodgeAtoms.Stack
