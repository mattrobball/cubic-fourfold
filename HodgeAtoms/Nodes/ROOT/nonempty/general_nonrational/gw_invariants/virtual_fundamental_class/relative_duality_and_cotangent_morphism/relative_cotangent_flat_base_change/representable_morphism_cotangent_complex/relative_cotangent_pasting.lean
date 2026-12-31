module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SmallRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pasting invertibly 2-commuting squares composes the descended cotangent
comparisons, using the composition isomorphism of derived pullbacks. -/
@[blueprint "relative_cotangent_pasting"]
theorem relativeCotangentPasting
    {X S X' S' X'' S'' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hf' : IsRepresentableWith (fun _ _ _ => True) f')
    (hf'' : IsRepresentableWith (fun _ _ _ => True) f'')
    (g : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (gX : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (k : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (kX : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
    (eg : gX ≫ f ≅ f' ≫ g) (ek : kX ≫ f' ≅ f'' ≫ k)
    (a : SmoothAtlas S.toSchPseudofunctor) (a' : SmoothAtlas S'.toSchPseudofunctor)
    (a'' : SmoothAtlas S''.toSchPseudofunctor)
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [locX' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X')))]
    [locX'' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X'')))] :
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f') hX' hS' a'
    let A'' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f'') hX'' hS'' a''
    let ekg : (kX ≫ gX) ≫ f ≅ f'' ≫ (k ≫ g) :=
      associator kX gX f ≪≫ whiskerLeftIso kX eg ≪≫
      (associator kX f' g).symm ≪≫ whiskerRightIso ek g ≪≫ associator f'' k g
    let cg := RelativeDmCotangentDescent hX hX' hS hS' f f' gX g eg A A'
    let ck := RelativeDmCotangentDescent hX' hX'' hS' hS'' f' f'' kX k ek A' A''
    let ckg := RelativeDmCotangentDescent hX hX'' hS hS'' f f'' (kX ≫ gX) (k ≫ g) ekg A A''
    ckg.val = (dmDerivedPullbackCompIso gX kX hX hX' hX'').hom.app (A.cotangentObject hX hS) ≫
      (dmStackDerivedPullback kX hX' hX'').map cg.val ≫ ck.val :=
  (relativeDmCotangent_pasting hX hX' hX'' hS hS' hS'' gX g kX k eg ek
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a)
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := f') hX' hS' a')
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := f'') hX'' hS'' a'')).2.1

end HodgeAtoms.Stack
