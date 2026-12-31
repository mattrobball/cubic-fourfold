module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_normal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_bundle_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_joint
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pullback_id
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

/-- Transport the evaluation bundle along the given identification of the
central moduli stack, before pulling back to the test stack. -/
theorem bigJFixed_series_identify {S : Scheme.{0}} {C D : StackOver S}
    (e : C = D) {U X T : StackInGroupoids.{0}}
    (hU : IsDeligneMumford U) (hX : IsDeligneMumford X)
    (hC : IsDeligneMumford C.X) (hT : IsDeligneMumford T)
    (p : StackInGroupoids.Hom U X) (r : StackInGroupoids.Hom X D.X)
    (q : StackInGroupoids.Hom C.X T)
    (M : StackFiniteLocallyFreeModule D.X) (E : StackFiniteLocallyFreeModule T)
    (h : PB (eqToHom (congrArg StackOver.toOver e)).left M = PB q E) :
    Nonempty (EtaleOf (PB p (PB r M)) ≅
      EtaleOf (PB (((p.vcomp r).vcomp (eqToHom (congrArg StackOver.toOver e.symm)).left).vcomp q) E)) := by
  have hm : M = PB (eqToHom (congrArg StackOver.toOver e.symm)).left (PB q E) := by
    subst D
    change PB (𝟙 C.X.toSchPseudofunctor) M = PB q E at h
    change M = PB (𝟙 C.X.toSchPseudofunctor) (PB q E)
    rw [stackFiniteLocallyFree_pullback_id_eq] at h ⊢
    exact h
  rw [hm]
  have hD : IsDeligneMumford D.X := e ▸ hC
  let t := (eqToHom (congrArg StackOver.toOver e.symm)).left
  exact ⟨(bigJFixed_series_pull hU hX hD p r _).some ≪≫
    (bigJFixed_series_pull hU hD hC (p.vcomp r) t _).some ≪≫
    (bigJFixed_series_pull hU hC hT ((p.vcomp r).vcomp t) q E).some⟩

end HodgeAtoms.Stack
