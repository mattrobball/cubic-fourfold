module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.degree_zero
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.flat_projection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.iso_from_heart
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.tensor_coproduct_homology
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection_single
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.derived_direct_image_bound_from_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import TauCeti.Algebra.Homology.DerivedCategory.Coproduct
import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution

/-!
# The projection formula at the unit, from the case of modules placed in one degree
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans ZeroObject

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- If an object `R` is isomorphic to the image of a coproduct of copies of `O` under a functor
that preserves this coproduct, and the image of `O` is the unit, then `R` is a coproduct of copies
of the unit. -/
private theorem exists_cofan_of_units {A C I : Type*} [Category* A] [Category* C]
    (s : A ⥤ C) {O G : A} (κ : I → (O ⟶ G)) (h : IsColimit (Cofan.mk G κ))
    [PreservesColimit (Discrete.functor fun _ : I => O) s]
    {U R : C} (u : U ≅ s.obj O) (e : R ≅ s.obj G) :
    ∃ q : I → (U ⟶ R), Nonempty (IsColimit (Cofan.mk R q)) :=
  ⟨fun i => u.hom ≫ s.map (κ i) ≫ e.inv, nonempty_isColimit_cofan_of_iso _
    (isColimitCofanMkObjOfIsColimit s _ _ h) (fun _ => u) e.symm _ fun _ => rfl⟩

attribute [local irreducible] CategoryTheory.Sheaf.moduleDirectImage
  CategoryTheory.Sheaf.modulePullback inducedEtaleRingedToposMorphism

/-- Let `φ` be a morphism of small étale ringed topoi of stacks with exact module pullback. Suppose
the derived direct image of the unit is a coproduct of copies of the unit, pullback keeps modules
quasi-coherent, the derived direct image does not raise the cohomological degree of complexes with
quasi-coherent cohomology, and the derived projection morphism at the unit is an isomorphism at every
quasi-coherent module placed in any degree. Then it is an isomorphism at every complex with
quasi-coherent cohomology. -/
theorem isIso_canonicalProjection_of_single_degrees {X Z : StackInGroupoids.{u}}
    (φ : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Z.toSchPseudofunctor))
    [PreservesFiniteLimits (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Z.toSchPseudofunctor) φ)]
    [PreservesFiniteColimits (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Z.toSchPseudofunctor) φ)]
    {I : Type (u + 1)} (G : DifferentialStackModules X)
    (κ : I → (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⟶ G))
    (hG : IsColimit (Cofan.mk G κ))
    (e : (unboundedTotalDirectImage φ).obj
        (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules Z))) ≅
      (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj G)
    (hpull : ∀ M : DifferentialStackModules X, M.IsQuasicoherent →
      ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Z.toSchPseudofunctor) φ).obj M).IsQuasicoherent)
    (hbound : ∀ (E : DerivedCategory.{u + 1} (DifferentialStackModules Z)) (n : ℤ),
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))
        ((DerivedCategory.homologyFunctor (DifferentialStackModules Z) j).obj E)) →
      E.IsLE n → ((unboundedTotalDirectImage φ).obj E).IsLE n)
    (hsingle : ∀ (M : DifferentialStackModules X), M.IsQuasicoherent → ∀ n : ℤ,
      IsIso ((Sheaf.canonicalProjectionMorphism (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing Z.toSchPseudofunctor) φ).1
        (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules Z)))
        ((DerivedCategory.singleFunctor (DifferentialStackModules X) n).obj M)))
    (K : DerivedCategory.{u + 1} (DifferentialStackModules X))
    (hKq : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      ((DerivedCategory.homologyFunctor (DifferentialStackModules X) j).obj K)) :
    IsIso ((Sheaf.canonicalProjectionMorphism (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Z.toSchPseudofunctor) φ).1
      (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules Z))) K) := by
  let RM := structureSheafCommRing X.toSchPseudofunctor
  let RU := structureSheafCommRing Z.toSchPseudofunctor
  let Ld := Sheaf.ringedToposTotalLeftPullback RM RU φ
  let : Ld.Braided := Sheaf.pullback_symmetric_monoidal RM RU φ
  let Rd := unboundedTotalDirectImage φ
  let gam := Sheaf.canonicalProjectionMorphism RM RU φ
  let U := 𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules Z))
  -- the projection morphism as a natural transformation `R𝟙 ⊗ - ⟶ R Lp^*`
  let α : tensorLeft (Rd.obj U) ⟶ Ld ⋙ Rd :=
    { app := fun K => gam.1 U K ≫ Rd.map (λ_ (Ld.obj K)).hom
      naturality := fun K K' g => by
        have h := gam.2.2.2 U g
        rw [id_tensorHom, id_tensorHom] at h
        change (Rd.obj U ◁ g) ≫ gam.1 U K' ≫ Rd.map (λ_ (Ld.obj K')).hom =
          (gam.1 U K ≫ Rd.map (λ_ (Ld.obj K)).hom) ≫ Rd.map (Ld.map g)
        rw [← Category.assoc, ← h, Category.assoc, Category.assoc, ← Rd.map_comp,
          ← Rd.map_comp, leftUnitor_naturality] }
  suffices h : IsIso (α.app K) by
    exact IsIso.of_isIso_comp_right (gam.1 U K) (Rd.map (λ_ (Ld.obj K)).hom)
  -- shifts and triangles
  obtain ⟨⟨hLshift, hLtri⟩, hLle, -⟩ := Sheaf.ringedToposTotalLeftPullback_structures RM RU φ
  let : Ld.CommShift ℤ := hLshift
  have : Ld.IsTriangulated := hLtri
  obtain ⟨hAdd, hDer, -⟩ := unboundedTotalDirectImage_isTriangulated φ
  let := hDer
  let : Rd.CommShift ℤ := Functor.IsRightDerivedFunctor.commShift
    (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).totalRightDerived DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)))
    (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)))
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) ℤ
  have : Rd.IsTriangulated := unboundedTotalDirectImage_isTriangulatedAux φ
  -- cohomology of the derived pullback
  have hadd : (Sheaf.modulePullback RM RU φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RM RU φ).choose
  have hsA : PreservesColimitsOfShape
      (Discrete I)
      (DerivedCategory.singleFunctor (DifferentialStackModules X) 0) :=
    preservesColimitsOfShape_of_natIso
      (DerivedCategory.singleFunctorIsoCompQ (DifferentialStackModules X) 0).symm
  obtain ⟨q, ⟨hq⟩⟩ := exists_cofan_of_units
    (DerivedCategory.singleFunctor (DifferentialStackModules X) 0) κ hG
    (etaleDerivedTensorUnitIso X) e
  -- the cohomology condition
  let Pq : ObjectProperty (DifferentialStackModules X) :=
    SheafOfModules.isQuasicoherent (ringCatSheaf RM)
  have h0 : SheafOfModules.isQuasicoherent (ringCatSheaf RM)
      (0 : SheafOfModules.{u + 1} (ringCatSheaf RM)) :=
    HodgeAtoms.Stack.isQuasicoherent_of_zero_object (R := ringCatSheaf RM) _ (isZero_zero _)
  have : Pq.ContainsZero := ⟨⟨(0 : SheafOfModules.{u + 1} (ringCatSheaf RM)), isZero_zero _, h0⟩⟩
  refine isIso_app_of_isIso_app_single (tensorLeft (Rd.obj U)) (Ld ⋙ Rd) α Pq
    ?_ ?_ ?_ ?_ K hKq
  · intro A A' g n hg
    have := preservesColimitsOfSize_derived_tensorRight RM A
      I
    have := preservesColimitsOfSize_derived_tensorRight RM A'
      I
    exact isIso_map_whiskerLeft_of_coproduct_units
      (DerivedCategory.homologyFunctor (DifferentialStackModules X) n) q hq g hg
  · intro L m hL
    have h1 : (Ld.obj L).IsGE m := by
      rw [DerivedCategory.isGE_iff]
      intro i hi
      obtain ⟨c⟩ := nonempty_homology_totalLeftPullback_iso φ L i
      exact ((Sheaf.modulePullback RM RU φ).map_isZero
        ((DerivedCategory.isGE_iff L m).1 hL i hi)).of_iso c
    exact isGE_unboundedTotalDirectImage_obj φ (Ld.obj L) m
  · intro L m hq hL
    refine hbound (Ld.obj L) m (fun j => ?_) (hLle m L hL)
    obtain ⟨c⟩ := nonempty_homology_totalLeftPullback_iso φ L j
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf RU)).prop_of_iso c.symm (hpull _ (hq j))
  · intro M hM n
    have := hsingle M hM n
    change IsIso (gam.1 U ((DerivedCategory.singleFunctor _ n).obj M) ≫
      Rd.map (λ_ (Ld.obj ((DerivedCategory.singleFunctor _ n).obj M))).hom)
    exact IsIso.comp_isIso' this inferInstance

end HodgeAtoms
