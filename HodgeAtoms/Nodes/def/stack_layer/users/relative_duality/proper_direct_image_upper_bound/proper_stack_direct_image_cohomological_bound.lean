module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_proper_direct_image_sections_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.finite_affine_chart_cover
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.space_rep_proper_affine_compact
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_qcoherent_locality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_chart_equivalence
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_direct_image_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.right_derived_functor_universal_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.space_scheme.proper_yoneda
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.ProperFibreDimensionVanishing
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Bounded
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen
import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.SingleObject
import StacksFrontier.AlgebraicGeometry.Simplicial.ComponentRingedTopos.HypercoveringOlssonLaszlo
import StacksFrontier.CategoryTheory.Sites.Modules.LocallyBijectiveCovering
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.VanishingFromSectionsFormula
import StacksFrontier.AlgebraicGeometry.Spaces.NoetherianCoherator.LerayAcyclicity
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_cohomological_bound_homology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.chart_module_cohomology_vanishing
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_direct_image_epi_over_affine
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import StacksFrontier.AlgebraicGeometry.DerivedQCoh.CoheratorEquivalence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Properness and the finite type stack hypotheses give a uniform cohomological bound for
quasi-coherent modules placed in degree zero. -/
@[blueprint "stack_proper_direct_image_qcoh_cohomological_bound"]
theorem properStackDirectImageQcohCohomologicalBound
    {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (_hXqc : ∃ A : SmoothAtlas X.toSchPseudofunctor, CompactSpace A.U)
    (_hSqc : ∃ A : SmoothAtlas S.toSchPseudofunctor, CompactSpace A.U)
    (_hXqs : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (_hSqs : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (f : StackInGroupoids.Hom X S)
    (_hproper : IsRepresentableWith IsProperHom f)
    (_hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
    (_hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (_hScheme : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor),
      ∃ (R : SpaceRep f t) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U)) :
    letI : HasDerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).Additive :=
      _root_.Child1 (inducedEtaleRingedToposMorphism f hS hX)
    ∃ d : ℤ, 0 ≤ d ∧
      ∀ (M : SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))),
        SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M →
        ∀ i : ℤ, d < i → Limits.IsZero
          ((HomologicalComplexUpToQuasiIso.homologyFunctor
            (C := SheafOfModules.{u + 1}
              (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
            (c := ComplexShape.up ℤ) i).obj
            ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage
              (inducedEtaleRingedToposMorphism f hS hX)).obj
              ((DerivedCategory.singleFunctor
                (SheafOfModules.{u + 1}
                  (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) 0).obj M))) := by
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) :=
    HasDerivedCategory.standard _
  letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).Additive :=
    _root_.Child1 (inducedEtaleRingedToposMorphism f hS hX)
  obtain ⟨ι, hιfin, U, hUcov, hUaff⟩ := dmStack_finiteAffineEtaleCoversTop hS _hSqc
  haveI := hιfin
  -- Chart obtained from an affine étale object by precomposition is étale.
  have hchartEtale : ∀ (W : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
      (T : Scheme.{u}) (_ : IsAffine T)
      (eV : W.V ≅ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T),
      IsRepresentableWith (HoldsViaSome @Etale)
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom eV.inv.hom) W.v) := by
    intro W T _ eV
    haveI : IsIso eV.inv.hom := ⟨⟨eV.hom.hom, by
      have h := congrArg
        (fun m : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶
          TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T => m.hom)
        (Iso.inv_hom_id eV)
      exact h, by
      have h := congrArg
        (fun m : W.V ⟶ W.V => m.hom) (Iso.hom_inv_id eV)
      exact h⟩⟩
    have h1 : IsRepresentableWith (HoldsViaSome @Etale)
        (ofPresheafHom eV.inv.hom) :=
      isRepresentableEtale_of_presheaf eV.inv.hom
        (Stacks.CategoryTheory.MorphismProperty.presheaf_of_isIso _ eV.inv.hom)
    exact compositionRepresentableEtale _ W.v h1 W.isEtale
  -- The scheme morphism representing a base change of the proper `f` is proper.
  have hproperRep : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
      (R : SpaceRep f t) (Y : Scheme.{u}) (eY : R.space ≅ yoneda.obj Y),
      IsProper (yoneda.preimage (eY.inv ≫ R.toBase)) := by
    intro T t R Y eY
    obtain ⟨R₀, hR₀⟩ :=
      ((isRepresentableWith_iff (P := IsProperHom) f).mp _hproper).2.2 T t
    obtain ⟨φ, hφ⟩ := spaceRep_space_iso R R₀
    have hR : IsProperHom R.toBase := (isProperHom_iff_of_iso φ hφ).mpr hR₀
    have hprop : IsProperHom
        (yoneda.map (yoneda.preimage (eY.inv ≫ R.toBase))) := by
      rw [yoneda.map_preimage]
      exact (isProperHom_iff_of_iso eY (by
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp])).mp hR
    exact normalizationGenericFibre_space_scheme_proper_yoneda _ hprop
  -- Per chart of the finite affine cover of `S`: a proper scheme morphism
  -- representing the base change, with bounded fibre dimension.
  have hex : ∀ i : ι, ∃ (dᵢ : ℕ) (T : Scheme.{u}) (_ : IsAffine T)
      (eV : (U i).V ≅ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T)
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) t)
      (htdef : t =
        Pseudofunctor.StrongTrans.vcomp (ofPresheafHom eV.inv.hom) (U i).v)
      (R : SpaceRep f t) (Y : Scheme.{u}) (eY : R.space ≅ yoneda.obj Y)
      (g : Y ⟶ T), IsProper g ∧
      (∀ s : T, topologicalKrullDim (g.fiber s) ≤ dᵢ) ∧
      g = yoneda.preimage (eY.inv ≫ R.toBase) := by
    intro i
    obtain ⟨T, hT, ⟨eV⟩⟩ := (isAffineEtaleObject_iff (U i)).mp (hUaff i)
    haveI := hT
    let t : (schemeStack T).toSchPseudofunctor.StrongTrans
        S.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.vcomp (ofPresheafHom eV.inv.hom) (U i).v
    have ht : IsRepresentableWith (HoldsViaSome @Etale) t :=
      hchartEtale (U i) T hT eV
    obtain ⟨R, Y, ⟨eY⟩⟩ := _hScheme T t
    let g : Y ⟶ T := yoneda.preimage (eY.inv ≫ R.toBase)
    have hg : IsProper g := hproperRep T t R Y eY
    haveI := hg
    obtain ⟨dᵢ, hdᵢ⟩ := Stacks.AlgebraicGeometry.exists_topologicalKrullDim_fiber_le g
    exact ⟨dᵢ, T, hT, eV, t, ht, rfl, R, Y, eY, g, hg, hdᵢ, rfl⟩
  choose di Ti hTi eUi ti hti htidef Ri Yi eYi gi hgi hfib hgidef using hex
  refine ⟨((∑ i, di i : ℕ) : ℤ), Int.natCast_nonneg _, ?_⟩
  intro M hM i hi
  have hd0 : (0 : ℤ) ≤ i := le_trans (Int.natCast_nonneg _) hi.le
  have hn : (∑ j, di j) < i.toNat := by omega
  have hhom : ∀ n : ℕ, Nonempty (
      (HomologicalComplexUpToQuasiIso.homologyFunctor
        (C := SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
        (c := ComplexShape.up ℤ) (n : ℤ)).obj
          ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage
            (inducedEtaleRingedToposMorphism f hS hX)).obj
            ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
        ((Sheaf.moduleDirectImage
          (inducedEtaleRingedToposMorphism f hS hX)).rightDerived n).obj M) :=
    fun n => homologyUnboundedTotalDirectImageSingle
      (inducedEtaleRingedToposMorphism f hS hX) M n
  have hmain : Limits.IsZero
      (((Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism f hS hX)).rightDerived i.toNat).obj M) := by
    haveI : HasSheafify (etaleTopology X.toSchPseudofunctor) AddCommGrpCat.{u + 1} :=
      inferInstance
    haveI : (etaleTopology X.toSchPseudofunctor).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} := inferInstance
    haveI : EnoughInjectives (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) := inferInstance
    haveI : (Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism f hS hX)).IsRightAdjoint :=
      ⟨⟨_, ⟨Sheaf.modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism f hS hX)⟩⟩⟩
    haveI : (etaleTopology S.toSchPseudofunctor).HasSheafCompose
        (CategoryTheory.forget AddCommGrpCat.{u + 1}) := inferInstance
    let B' : AlgebraicSpaceEtaleObject S.toSchPseudofunctor → Prop :=
      fun W => IsAffineEtaleObject W ∧ ∃ i, Nonempty (W ⟶ U i)
    have hgenFactor : ∀ (Z : AlgebraicSpaceEtaleObject S.toSchPseudofunctor) (i : ι)
        (c : Z ⟶ U i),
        Sieve.generate (fun (A : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
          (_ : A ⟶ Z) => B' A) ∈ etaleTopology S.toSchPseudofunctor Z := by
      intro Z i c
      refine etaleTopology_sieve_mem_of_pointSurj
        (S := Sieve.generate (fun (A : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
          (_ : A ⟶ Z) => B' A))
        (fun {W} f _ => etaleSiteHom_isEtale S hS f) ?_
      intro x
      obtain ⟨Wsch, a, ha⟩ := Z.V.property.exists_etaleAtlas
      obtain ⟨w0, hw0⟩ := etaleAtlas_points_surjective a ha x
      obtain ⟨s, ⟨V, hVaff, rfl⟩, hw0V, -⟩ :=
        Wsch.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w0) isOpen_univ
      haveI : IsAffineOpen V := hVaff
      let Vsch : Scheme.{u} := AlgebraicGeometry.Scheme.Opens.toScheme V
      let Vι : Vsch ⟶ Wsch := AlgebraicGeometry.Scheme.Opens.ι V
      haveI : IsAffine Vsch := hVaff
      let Achart : (schemeStack Vsch).toSchPseudofunctor.StrongTrans
          S.toSchPseudofunctor :=
        Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (yoneda.map Vι ≫ a)) Z.v
      have htA : IsRepresentableWith (HoldsViaSome @Etale) Achart := by
        haveI : (MorphismProperty.presheaf @Etale).IsStableUnderComposition :=
          CategoryTheory.MorphismProperty.relative_isStableUnderComposition @Etale
        have hpre : MorphismProperty.presheaf @Etale (yoneda.map Vι ≫ a) :=
          CategoryTheory.MorphismProperty.IsStableUnderComposition.comp_mem
            (yoneda.map Vι) a
            (MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance)
            ha.etale
        have h1 : IsRepresentableWith (HoldsViaSome @Etale)
            (ofPresheafHom (yoneda.map Vι ≫ a)) :=
          isRepresentableEtale_of_presheaf _ hpre
        exact compositionRepresentableEtale _ Z.v h1 Z.isEtale
      let A : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
        ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj Vsch, Achart, htA⟩
      have hAaff : IsAffineEtaleObject A :=
        (isAffineEtaleObject_iff A).mpr ⟨Vsch, inferInstance, ⟨Iso.refl _⟩⟩
      let fA : A ⟶ Z := ⟨ObjectProperty.homMk (yoneda.map Vι ≫ a), Iso.refl _⟩
      refine ⟨A, fA, ?_, ⟨schemePoint Vsch ⟨w0, hw0V⟩, ?_⟩⟩
      · exact ⟨A, 𝟙 A, fA, ⟨hAaff, i, ⟨fA ≫ c⟩⟩, Category.id_comp _⟩
      · show Points.map (yoneda.map Vι ≫ a) (schemePoint Vsch ⟨w0, hw0V⟩) = x
        rw [pointsMap_comp, schemePoint_map Vι ⟨w0, hw0V⟩]
        exact hw0
    have hB' : ∀ (W : AlgebraicSpaceEtaleObject S.toSchPseudofunctor) (T : Sieve W),
        (∀ ⦃V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor⦄ (f : V ⟶ W), B' V → T f) →
        T ∈ etaleTopology S.toSchPseudofunctor W := by
      intro W T hT
      refine (etaleTopology S.toSchPseudofunctor).transitive (hUcov W) T ?_
      intro Y f hf
      obtain ⟨i, ⟨c⟩⟩ := (Sieve.mem_ofObjects_iff U f).mp hf
      refine (etaleTopology S.toSchPseudofunctor).superset_covering ?_ (hgenFactor Y i c)
      intro X g hg
      obtain ⟨B, k, a, hB, rfl⟩ := hg
      show T ((k ≫ a) ≫ f)
      rw [Category.assoc]
      exact T.downward_closed (hT (a ≫ f) hB) k
    have hInit : ∀ (W : AlgebraicSpaceEtaleObject S.toSchPseudofunctor) (hW : B' W)
        (U' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (s : (sectionPairPresheaf f W hS hX).obj (op U'))
        (hcart : ∀ W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          Function.Bijective (fun a : W' ⟶ U' =>
            (sectionPairPresheaf f W hS hX).map a.op s))
        (m : ℕ), (∑ j, di j) < m →
        Limits.IsZero (Stacks.Cohomology.moduleCohomology (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U' m M) := by
      intro W hW U' s hcart m hm
      obtain ⟨hWaff, i, ⟨c⟩⟩ := hW
      obtain ⟨Tw, hTw, ⟨eV⟩⟩ := (isAffineEtaleObject_iff W).mp hWaff
      obtain ⟨R, YW, ⟨eY⟩⟩ := _hScheme Tw
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom eV.inv.hom) W.v)
      have hgW : IsProper (yoneda.preimage (eY.inv ≫ R.toBase)) :=
        hproperRep Tw _ R YW eY
      have hm' : di i < m :=
        lt_of_le_of_lt
          (Finset.single_le_sum (fun j _ => Nat.zero_le (di j)) (Finset.mem_univ i)) hm
      exact chartModuleCohomologyVanishing hX hS f hTw eV (ti i) (hti i) (eUi i) (htidef i) c
        (Ri i) (eYi i) (gi i) (hgidef i) (hgi i) (hfib i)
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom eV.inv.hom) W.v) rfl
        R YW eY (yoneda.preimage (eY.inv ≫ R.toBase)) rfl hgW M hM U' s hcart m hm'
    have key : ∀ (d : ℕ) (Y : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))),
        (∀ (W : AlgebraicSpaceEtaleObject S.toSchPseudofunctor) (hW : B' W)
          (U' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
          (s : (sectionPairPresheaf f W hS hX).obj (op U'))
          (hcart : ∀ W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
            Function.Bijective (fun a : W' ⟶ U' =>
              (sectionPairPresheaf f W hS hX).map a.op s))
          (m : ℕ), d < m →
          Limits.IsZero (Stacks.Cohomology.moduleCohomology (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U' m Y)) →
        ∀ n : ℕ, d < n → Limits.IsZero (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).rightDerived n).obj Y) := by
      intro d
      induction d with
      | zero =>
        intro Y hY n hn
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        refine Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_succ_of_effaceable (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX))
          (fun Y => ∀ (W : AlgebraicSpaceEtaleObject S.toSchPseudofunctor) (hW : B' W)
            (U' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
            (s : (sectionPairPresheaf f W hS hX).obj (op U'))
            (hcart : ∀ W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
              Function.Bijective (fun a : W' ⟶ U' =>
                (sectionPairPresheaf f W hS hX).map a.op s))
            (m : ℕ), 0 < m →
            Limits.IsZero (Stacks.Cohomology.moduleCohomology (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U' m Y))
          ?_ k Y hY
        intro Y hY
        let S₀ := ShortComplex.mk (Injective.ι Y) (Limits.cokernel.π (Injective.ι Y))
          (Limits.cokernel.condition _)
        have hS₀ : S₀.ShortExact := { exact := ShortComplex.exact_cokernel _ }
        haveI : Injective S₀.X₂ :=
          inferInstanceAs (Injective (Injective.under Y))
        have key' := fun (W : AlgebraicSpaceEtaleObject S.toSchPseudofunctor) (hW : B' W)
            (U' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
            (s : (sectionPairPresheaf f W hS hX).obj (op U'))
            (hcart : ∀ W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
              Function.Bijective (fun a : W' ⟶ U' =>
                (sectionPairPresheaf f W hS hX).map a.op s)) =>
          Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_cokernel_and_epi
            (SheafOfModules.evaluation (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (op U')) hS₀ (hY W hW U' s hcart)
        refine ⟨S₀, hS₀, inferInstance, ⟨Iso.refl _⟩,
          fun W hW U' s hcart m hm => (key' W hW U' s hcart).1 m hm, ?_⟩
        refine Stacks.SheafOfModules.epi_of_surjective_on_covering_objects B' hB' _
          (fun W hW => ?_)
        obtain ⟨hWaff, i, ⟨c⟩⟩ := hW
        exact properDirectImageMapSurjectiveOverAffine hX hS f _hScheme W hWaff S₀ hS₀
          (fun U' s hcart m hm => hY W ⟨hWaff, i, ⟨c⟩⟩ U' s hcart m hm)
      | succ d ih =>
        intro Y hY n hn
        let S₀ := ShortComplex.mk (Injective.ι Y) (Limits.cokernel.π (Injective.ι Y))
          (Limits.cokernel.condition _)
        have hS₀ : S₀.ShortExact := { exact := ShortComplex.exact_cokernel _ }
        haveI : Injective S₀.X₂ :=
          inferInstanceAs (Injective (Injective.under Y))
        have hX' : ∀ (W : AlgebraicSpaceEtaleObject S.toSchPseudofunctor) (hW : B' W)
            (U' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
            (s : (sectionPairPresheaf f W hS hX).obj (op U'))
            (hcart : ∀ W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
              Function.Bijective (fun a : W' ⟶ U' =>
                (sectionPairPresheaf f W hS hX).map a.op s))
            (m : ℕ), d < m →
            Limits.IsZero (Stacks.Cohomology.moduleCohomology (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U' m S₀.X₃) := by
          intro W hW U' s hcart m hm
          have hinj1 : Limits.IsZero
              (Stacks.Cohomology.moduleCohomology (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U' m S₀.X₂) := by
            obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
            exact (SheafOfModules.evaluation (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (op U')).isZero_rightDerived_obj_injective_succ k _
          have hinj2 : Limits.IsZero
              (((SheafOfModules.evaluation (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (op U')).rightDerived (m + 1)).obj S₀.X₂) := by
            exact (SheafOfModules.evaluation (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (op U')).isZero_rightDerived_obj_injective_succ m _
          have hiff := Stacks.CategoryTheory.Functor.isZero_rightDerived_succ_iff_of_shortExact
            (SheafOfModules.evaluation (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (op U')) hS₀ m hinj1 hinj2
          exact hiff.mp (hY W hW U' s hcart (m + 1) (by omega))
        have hinj1 : Limits.IsZero (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).rightDerived (n - 1)).obj S₀.X₂) := by
          obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 1 := ⟨n - 2, by omega⟩
          rw [hk]
          exact (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).isZero_rightDerived_obj_injective_succ k _
        have hinj2 : Limits.IsZero (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).rightDerived (n - 1 + 1)).obj S₀.X₂) := by
          obtain ⟨k, hk⟩ : ∃ k, n - 1 + 1 = k + 1 := ⟨n - 1, by omega⟩
          rw [hk]
          exact (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).isZero_rightDerived_obj_injective_succ k _
        have hiffΦ := Stacks.CategoryTheory.Functor.isZero_rightDerived_succ_iff_of_shortExact
          (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)) hS₀ (n - 1) hinj1 hinj2
        have hn' : n - 1 + 1 = n := by omega
        rw [hn'] at hiffΦ
        exact hiffΦ.mpr (ih S₀.X₃ hX' (n - 1) (by omega))
    exact key (∑ j, di j) M hInit i.toNat hn
  have hi' : ((i.toNat : ℤ)) = i := Int.toNat_of_nonneg hd0
  rw [← hi']
  obtain ⟨e⟩ := hhom i.toNat
  exact Limits.IsZero.of_iso hmain e

end HodgeAtoms.Stack
