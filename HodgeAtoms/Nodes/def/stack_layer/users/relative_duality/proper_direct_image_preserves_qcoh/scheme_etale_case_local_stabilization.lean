module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorExact
import StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZero
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_local_vanishing

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image (unboundedTotalDirectImage)

namespace HodgeAtoms.Stack

universe u

/-- **Local stabilization step for
`def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case`:**
for a quasi-compact quasi-separated morphism of schemes `g : Y ⟶ T`, every object `M` of the
derived category of `O_Y`-modules on the small étale site with quasi-coherent cohomology, every
integer `q` and every affine étale object `U` of `h_T`, some lower truncation `τ≥a M` (with `a`
depending on `M`, `q` and `U`) induces an isomorphism, after restriction to `U`, on the degree-`q`
cohomology of the unbounded total direct image. This is the local finite cohomological bound step
in the proof of Stacks Project, Derived Categories of Spaces, Lemma 75.6.1 (Tag 08FA)(1). -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_local_stabilization"]
theorem schemeEtaleDirectImagePreservesQcLocalStabilization {Y T : Scheme.{u}} (g : Y ⟶ T)
    [QuasiCompact g] [QuasiSeparated g] :
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).Additive := _root_.Child1 _
    ∀ (M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))),
      DerivedCategory.homologyIn (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) M →
      ∀ (q : ℤ) (U : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor),
        IsAffineEtaleObject U →
        ∃ a : ℤ, Nonempty
          (((DerivedCategory.homologyFunctor _
              q).obj ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj M)).over U ≅
            ((DerivedCategory.homologyFunctor _
              q).obj ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj
                ((DerivedCategory.TStructure.t.truncGE a).obj M))).over U) := by
  intro M hM q U hU
  letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) := HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) := HasDerivedCategory.standard _
  letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).Additive := _root_.Child1 _
  obtain ⟨a, hvanq, hvanq₁⟩ := schemeEtaleDirectImagePreservesQcLocalVanishing g M hM q U hU
  obtain ⟨hAdd', hDerived, hTri⟩ := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage_isTriangulated
    (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))
  letI := hAdd'
  letI := hDerived
  letI : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).CommShift ℤ :=
    Functor.IsRightDerivedFunctor.commShift
      (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerived DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) (ComplexShape.up ℤ)))
      (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) (ComplexShape.up ℤ)))
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) (ComplexShape.up ℤ)) ℤ
  haveI : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).IsTriangulated :=
    ⟨fun T hT => hTri.map_distinguished T hT⟩
  refine ⟨a, ⟨?_⟩⟩
  let tri := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).mapTriangle.obj
    ((DerivedCategory.TStructure.t.triangleLTGE a).obj M)
  have hT : tri ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).map_distinguished _
      (DerivedCategory.TStructure.t.triangleLTGE_distinguished a M)
  haveI : Limits.HasBinaryProducts (AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts (schemeStack T) (schemeStack_isDeligneMumford T)
  haveI : (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) U).PreservesHomology :=
    Stacks.SheafOfModules.overFunctor_preservesHomology.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) U
  have hex2 := (DerivedCategory.HomologySequence.exact₂ tri hT q).map
    (SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) U)
  have hf0 : ((ShortComplex.mk ((DerivedCategory.homologyFunctor _ q).map tri.mor₁)
      ((DerivedCategory.homologyFunctor _ q).map tri.mor₂)
      (by simp only [← Functor.map_comp, CategoryTheory.Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT,
        Functor.map_zero])).map
      (SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) U)).f = 0 :=
    hvanq.eq_zero_of_src _
  haveI : Mono ((SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) U).map
      ((DerivedCategory.homologyFunctor _ q).map tri.mor₂)) :=
    hex2.mono_g hf0
  have hex3 := (DerivedCategory.HomologySequence.exact₃ tri hT q (q + 1) rfl).map
    (SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) U)
  have hg0 : ((ShortComplex.mk ((DerivedCategory.homologyFunctor _ q).map tri.mor₂)
      (DerivedCategory.HomologySequence.δ tri q (q + 1) rfl)
      (DerivedCategory.HomologySequence.comp_δ tri hT q (q + 1) rfl)).map
      (SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) U)).g = 0 :=
    hvanq₁.eq_zero_of_tgt _
  haveI : Epi ((SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) U).map
      ((DerivedCategory.homologyFunctor _ q).map tri.mor₂)) :=
    hex3.epi_f hg0
  haveI : IsIso ((SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) U).map
      ((DerivedCategory.homologyFunctor _ q).map tri.mor₂)) :=
    CategoryTheory.isIso_of_mono_of_epi _
  exact asIso ((SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) U).map
    ((DerivedCategory.homologyFunctor _ q).map tri.mor₂))

end HodgeAtoms.Stack
