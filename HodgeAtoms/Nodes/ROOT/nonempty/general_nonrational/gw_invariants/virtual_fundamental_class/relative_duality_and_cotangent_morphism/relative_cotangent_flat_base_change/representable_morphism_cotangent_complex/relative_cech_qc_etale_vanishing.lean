module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.OlssonLaszloSituation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_qcoherent_locality
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_h1_vanish
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.ModuleCohomologyOverObjectVanishing

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Abelian Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

local notation "SmallRing" X:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- Higher module cohomology of a quasi-coherent module over an affine étale object
of the small étale site vanishes. -/
theorem etale_vanishing {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    [HasSheafify (etaleTopology X.toSchPseudofunctor) AddCommGrpCat.{u + 1}]
    [(etaleTopology X.toSchPseudofunctor).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [EnoughInjectives (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hW : IsAffineEtaleObject W)
    (p : ℕ) (hp : 0 < p)
    (F : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
    (hF : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X)) F) :
    Limits.IsZero (Stacks.Cohomology.moduleCohomology (ringCatSheaf (SmallRing X)) W p F) := by
  obtain ⟨A, hA, ⟨eSpace⟩⟩ :=
    (isAffineEtaleObject_iff (X := X.toSchPseudofunctor) W).mp hW
  let O := structureSheaf X.toSchPseudofunctor
  let R := ringCatSheaf (SmallRing X)
  let eRing : O ≅ R := (structureSheafComparison X).symm
  let M : SheafOfModules.{u + 1} O := (SheafOfModules.restrictScalars eRing.hom).obj F
  have hM : M.IsQuasicoherent := isQuasicoherent_restrictScalars_of_iso eRing hF
  have hOver : (M.over W).IsQuasicoherent := (etaleQCLocality X hX M).mp hM W
  have hSlice :=
    affineEtaleH1Vanish X.toSchPseudofunctor W M A hA eSpace hOver p hp
  let Jw := (etaleTopology X.toSchPseudofunctor).over W
  haveI : HasExt (Sheaf Jw AddCommGrpCat.{u + 1}) := HasExt.standard _
  let G := ((SheafOfModules.toSheaf R).obj F).over W
  have hEq : (SheafOfModules.toSheaf (O.over W)).obj (M.over W) = G := rfl
  refine Stacks.Cohomology.isZero_moduleCohomology_of_subsingleton_sheafH_over R W p F ?_
  have hBig : Subsingleton (G.H p) := by
    rw [← hEq]
    exact hSlice
  exact (Ext.chgUniv).subsingleton_congr.mp hBig

end HodgeAtoms.Stack
