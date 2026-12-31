module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.single_pullback_neg

public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

/-- Pulling back a finite locally free sheaf in degree minus one along an
identification of its ordinary pullback gives an isomorphism. -/
theorem shiftedLinePullback_isIso_of_finiteLocallyFree
    {C D : Type u} [SmallCategory.{u} C] [SmallCategory.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}} {S : Sheaf K CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S))]
    (g : Sheaf.RingedToposMorphism R S)
    (M : SheafOfModules.{u} (ringCatSheaf R))
    (N : SheafOfModules.{u} (ringCatSheaf S))
    (β : (Sheaf.modulePullback R S g).obj M ≅ N)
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M) :
    IsIso (shiftedLinePullback g M N β.hom) := by
  have := Stack.ringedToposSinglePullbackNegIsIsoOfFiniteLocallyFree R S g M hM
  unfold shiftedLinePullback
  infer_instance

end HodgeAtoms
