module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_direct_image_comparison
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.mate_isomorphism_under_equivalence_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_mate_square_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] _root_.Child1

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

/-- For a proper flat finitely presented morphism between quasi-compact quasi-separated schemes, the derived direct-image change-of-topology mate is invertible at every unbounded complex with quasi-coherent cohomology on the Zariski site of the source. -/
@[blueprint "scheme_etale_zariski_derived_mate_iso"]
theorem schemeEtaleZariskiDerivedMate_isIso {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace X] [CompactSpace S] [QuasiSeparatedSpace X] [QuasiSeparatedSpace S]
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let _fZ := zariskiLiftedRingedToposMorphism.{u,u + 1} f
    let _fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let _εX := etaleZariskiRingedToposMorphism X
    let _εS := etaleZariskiRingedToposMorphism S
    let Z := fun T : Scheme.{u} => (zariskiLiftedCommRingSheaf.{u,u + 1} T).1
    let E := fun T : Scheme.{u} => structureSheafCommRing (schemeStack T).toSchPseudofunctor
    let QZ := fun (T : Scheme.{u}) (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (Z T)))) =>
      ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Z T))
        ((DerivedCategory.homologyFunctor _ i).obj K)
    let _QE := fun (T : Scheme.{u}) (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (E T)))) =>
      ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (E T))
        ((DerivedCategory.homologyFunctor _ i).obj K)
    ∀ A, QZ X A → IsIso ((schemeEtaleZariskiDerivedDirectImageComparison f).app A) := by
  intro hX hS _fZ _fE _εX _εS Z E QZ _QE A hA
  rcases schemeEtaleZariskiQcMateSquareData f with
    ⟨HS, HX, adjS, adjX, hSu, hSε, hXu, hXε, θ, _hRestriction, hTransfer⟩
  exact hTransfer A hA
    (mate_isIso_of_equivalence_square _ _ adjS adjX hSu hSε hXu hXε θ ⟨A, hA⟩)

end HodgeAtoms.SchemeEtaleZariski
