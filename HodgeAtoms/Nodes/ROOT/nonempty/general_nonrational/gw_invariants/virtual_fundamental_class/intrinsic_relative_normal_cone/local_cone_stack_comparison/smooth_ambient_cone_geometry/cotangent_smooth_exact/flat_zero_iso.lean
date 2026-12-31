module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.chart_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_m_iso.flat_comparison_is_iso
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" X:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
local notation "DM" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Along a flat map of schemes, an isomorphism from the derived pullback of an object to an object
isomorphic to the target, all with quasi-coherent cohomology in degree zero, has an isomorphism of
module models as its degree-zero map. -/
theorem exists_iso_isFlatDegreeZeroMap {X Y : Scheme.{u}} (r : Y ⟶ X) (hr : Flat r)
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [locY : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
    (L M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (hK : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X)) ((H₀).obj K))
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing Y)) ((H₀).obj M))
    (ν : (dmStackDerivedPullback (schemeStackMap r) (DM X) (DM Y)).obj K ⟶ M) (hν : IsIso ν)
    (d : L ≅ M) :
    ∃ e : (Scheme.Modules.pullback r).obj A ≅ B,
      IsFlatDegreeZeroMap r hr K L A B a b (ν ≫ d.inv) e.hom := by
  have hL := (SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing Y))).prop_of_iso
    ((H₀).mapIso d).symm hM
  have hμ : IsIso (ν ≫ d.inv) := IsIso.comp_isIso' hν (Iso.isIso_inv d)
  have hm := @flatSchemeDegreeZeroComparisonIsIso X Y r hr locX locY K L A B a b hK hL
    (ν ≫ d.inv) hμ
  exact ⟨@asIso _ _ _ _ _ hm, ⟨rfl⟩⟩

end HodgeAtoms.Stack
