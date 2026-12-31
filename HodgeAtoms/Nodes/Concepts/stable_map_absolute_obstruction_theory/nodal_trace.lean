module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.nodal_unit
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.unit_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.etale_trace_unfold.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
import Oka.Algebra.Category.ModuleCat.Sheaf.Free
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public section

open CategoryTheory.MonoidalCategory
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
/-- The normalized trace of a genus-zero nodal family is invertible. -/
theorem nodalTrace_isIso_genusZero {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hc : hasAffineNodalSchemeCharts π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (tr : SchemeNodalTraceFamily.{0}) (htr : IsNormalizedSchemeTraceFamily tr)
    (system : NodalTraceDescentSystem tr) :
    IsIso (system.descent π.left hC hM hc).data.trace := by
  obtain ⟨hp, hf⟩ := nodalSchemeCharts_proper_flat_fp π.left hC hM hc
  have hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) π.left := by
    refine ⟨hf.1, hf.2.1, fun T t => ?_⟩
    obtain ⟨r, p, h⟩ := hf.2.2 T t
    exact ⟨r, p, h.1⟩
  have hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) π.left := by
    refine ⟨hf.1, hf.2.1, fun T t => ?_⟩
    obtain ⟨r, p, h⟩ := hf.2.2 T t
    exact ⟨r, p, h.2⟩
  have hfree (X : StackInGroupoids.{0}) (hX : IsDeligneMumford X) :
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ring[X]))
        (SheafOfModules.unit (ringCatSheaf (Ring[X]))) := by
    have := etaleSite_hasBinaryProducts X hX
    exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ring[X]))).prop_of_iso
      SheafOfModules.freePUnitIso
        ⟨inferInstanceAs (SheafOfModules.free (R := ringCatSheaf (Ring[X])) PUnit.{2}).IsLocallyFree,
          TauCeti.SheafOfModules.isFinitePresentation_free PUnit.{2}⟩
  let φ := inducedEtaleRingedToposMorphism π.left hM hC
  let adj := (derivedPullbackDirectImageAdjunction (Ring[M.X]) (Ring[C.X]) φ).derivedAdj
  let L := ringedToposTotalLeftPullback (Ring[M.X]) (Ring[C.X]) φ
  let : L.Braided := pullback_symmetric_monoidal (Ring[M.X]) (Ring[C.X]) φ
  let := derivedSheafMonoidalClosedData (Ring[C.X])
  let := derivedSheafMonoidalClosedData (Ring[M.X])
  have hu := (NatTrans.isIso_app_iff_of_iso adj.unit (etaleDerivedTensorUnitIso M.X)).mpr
    (isIso_nodalUnit_single π hC hM hc hFibre _ (hfree M.X hM) 0)
  have hd := nodalSingleTrace_isIso_of_affineCharts π.left M.toBase hC hM hp hflat hfp hc
    tr htr system _ (hfree C.X hC)
  let D := (system.descent π.left hC hM hc).data
  let H := (DerivedCategory.singleFunctor (Mod[C.X]) (-1)).obj D.line
  refine isIso_trace_of_unit_duality adj _ H _ (etaleDerivedTensorUnitIso C.X).symm D.trace hu ?_
  exact (congrArg IsIso (etaleNodalTraceDuality_eq_traceDualityMorphism π.left hC hM
    ((DerivedCategory.singleFunctor (Mod[C.X]) 0).obj (SheafOfModules.unit (ringCatSheaf (Ring[C.X])))) H D.trace)).mp hd

end HodgeAtoms.Stack
