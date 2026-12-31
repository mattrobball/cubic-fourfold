module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.CategoryTheory.Monoidal.Closed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_restriction_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_total_left_pullback_monoidal_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_restriction_dual_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Sites.Pullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Monoidal

set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- Restriction to a slice preserves the derived internal dual comparison. -/
@[blueprint "derived_slice_dual_comparison_is_iso"]
theorem derivedSliceDualComparison_isIso
    {D : Type u} [SmallCategory D]
    {K : GrothendieckTopology D} (V : D)
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{u}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf (T.over V)))]
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (eFl : rFl.geometric.L ≅ K.overPullback (Type u) V)
    (hStructFl :
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
        (sheafCompose (K.over V) (forget CommRingCat.{u})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose K (forget CommRingCat.{u})).obj T)) :
    let A := SheafOfModules.{u} (ringCatSheaf T)
    let B := SheafOfModules.{u} (ringCatSheaf (T.over V))
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := derived_symmetric_monoidal_tensor T
    letI := derived_symmetric_monoidal_tensor (T.over V)
    letI := derivedSheafMonoidalClosedData T
    letI := derivedSheafMonoidalClosedData (T.over V)
    let resFl := Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl
    letI : resFl.Braided := Sheaf.pullback_symmetric_monoidal T (T.over V) rFl
    ∀ P : DerivedCategory A, IsIso (monoidalInternalDualComparison resFl P) := by
  intro A B resFl P
  letI := derived_monoidal_structure T
  letI := derived_monoidal_structure (T.over V)
  letI := derived_symmetric_monoidal_tensor T
  letI := derived_symmetric_monoidal_tensor (T.over V)
  letI := derivedSheafMonoidalClosedData T
  letI := derivedSheafMonoidalClosedData (T.over V)
  letI : resFl.Braided := Sheaf.pullback_symmetric_monoidal T (T.over V) rFl
  letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
  letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
  letI : HasDerivedCategory.{u} (SheafOfModules.{u} ((ringCatSheaf T).over V)) :=
    inferInstanceAs (HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf (T.over V))))
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf T).over V))) :=
    derived_monoidal_structure (T.over V)
  letI : SymmetricCategory (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf T).over V))) :=
    derived_symmetric_monoidal_tensor (T.over V)
  letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf T).over V))) :=
    derivedSheafMonoidalClosedData (T.over V)
  obtain ⟨b₀, hb₀, m, a, ha, hagree⟩ :=
    derivedSliceTotalLeftPullback_monoidalIso V T rFl eFl hStructFl
  letI := m
  haveI := ha
  haveI : IsIso (monoidalInternalDualComparison
      (SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategory P) :=
    derivedSliceRestriction_dualIsIso V T rFl b₀ hb₀ m a ha hagree P
  have hcoh := (monoidalInternalDualCoherence resFl
    (SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategory (𝟭 (DerivedCategory B))
    P P (𝟙 P) a).2.2.2
  haveI : IsIso (a.hom.app P) := inferInstance
  haveI : IsIso (MonoidalClosed.pre (a.hom.app P)) :=
    ⟨⟨MonoidalClosed.pre (inv (a.hom.app P)),
      by rw [← MonoidalClosed.pre_map, IsIso.inv_hom_id, MonoidalClosed.pre_id],
      by rw [← MonoidalClosed.pre_map, IsIso.hom_inv_id, MonoidalClosed.pre_id]⟩⟩
  haveI : IsIso (a.hom.app (P ⟶[DerivedCategory A] 𝟙_ (DerivedCategory A))) := inferInstance
  rw [← hcoh]
  infer_instance

end HodgeAtoms
