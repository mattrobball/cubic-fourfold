module

public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.Embedding.TruncGE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Coalgebra.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

section SingleSite

variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]




set_option backward.isDefEq.respectTransparency false in
/-- On a fixed site, a morphism of base ring sheaves `a : A ⟶ A'` factoring `φ = a ≫ φ'`
induces the canonical comparison map on polynomial-resolution cotangent complexes. -/
def ringedCotangentBaseRingMap {A A' C : Sheaf J CommRingCat.{w}}
    (φ : A ⟶ C) (φ' : A' ⟶ C) (a : A ⟶ A') (h : φ = a ≫ φ')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))] :
    DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} φ) ⟶
      DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} φ') := by
  let hId := Sheaf.modulePullback_preserves_kflat_and_quasi_iso C C
    (Sheaf.RingedToposMorphism.id C)
  letI := hId.choose
  letI := hId.choose_spec.2
  let invId := Sheaf.RingedToposMorphism.inverseImageIdentityComparison J
  let aId : (Sheaf.ringedInverseImage (Sheaf.RingedToposMorphism.id C).geometric).obj A ⟶ A' :=
    invId.hom.app A ≫ a
  have hComm : (Sheaf.ringedInverseImage (Sheaf.RingedToposMorphism.id C).geometric).map φ ≫
      (Sheaf.RingedToposMorphism.id C).structureMap = aId ≫ φ' :=
    (invId.hom.naturality φ).trans
      (by dsimp only [aId]; rw [Category.assoc, ← h]; rfl)
  let idIso : Sheaf.ringedToposTotalLeftPullback C C (Sheaf.RingedToposMorphism.id C) ≅ 𝟭 _ :=
    Sheaf.totalPullbackIdentityComparison.{w} C
  let Lφ := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} φ)
  exact idIso.inv.app Lφ ≫
    ringedToposCotangentMap.{w} φ φ' (Sheaf.RingedToposMorphism.id C) aId hComm

end SingleSite

section ChartModel






end ChartModel

end HodgeAtoms.Stack
