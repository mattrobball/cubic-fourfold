module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_normal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_bundle_pullback
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open HodgeAtoms.Stack

set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
open scoped MonoidalCategory ZeroObject



open CategoryTheory.Sheaf
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

local notation "PB" => stackFiniteLocallyFree_pullback

/-- Compare nested and composite pullback of the same Cartesian bundle
on the small étale site. -/
theorem bigJFixed_series_pull {U X T : StackInGroupoids.{0}}
    (hU : IsDeligneMumford U) (hX : IsDeligneMumford X) (hT : IsDeligneMumford T)
    (p : StackInGroupoids.Hom U X) (r : StackInGroupoids.Hom X T)
    (M : StackFiniteLocallyFreeModule T) :
    Nonempty (EtaleOf (PB p (PB r M)) ≅ EtaleOf (PB (p.vcomp r) M)) := by
  obtain ⟨a⟩ := bigJFixed_etale_bundle_pullback p hX hU (PB r M)
  obtain ⟨b⟩ := bigJFixed_etale_bundle_pullback r hT hX M
  obtain ⟨c⟩ := bigJFixed_etale_bundle_pullback (p.vcomp r) hT hU M
  exact ⟨a.symm ≪≫ (dmModulePullback p hX hU).mapIso b.symm ≪≫
    (dmModulePullbackComp p r hU hX hT).app _ ≪≫ c⟩

end HodgeAtoms.Stack
