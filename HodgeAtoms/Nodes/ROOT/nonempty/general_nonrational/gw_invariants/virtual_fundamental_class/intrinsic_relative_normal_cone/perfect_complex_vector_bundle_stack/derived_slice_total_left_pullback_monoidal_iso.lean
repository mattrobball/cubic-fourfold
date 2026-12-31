module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_projection_module_pullback_monoidal_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
public section

open CategoryTheory MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- For the ringed localization at `V`, pullback is monoidally isomorphic to
restriction. The ordinary comparison respects the canonical tensor and unit
maps and induces the derived comparison on every cochain complex. -/
@[blueprint "derived_slice_total_left_pullback_monoidal_iso"]
theorem derivedSliceTotalLeftPullback_monoidalIso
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
    letI : HasDerivedCategory.{u} (SheafOfModules.{u} ((ringCatSheaf T).over V)) :=
      inferInstanceAs (HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf (T.over V))))
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf T).over V))) :=
      derived_monoidal_structure (T.over V)
    letI : SymmetricCategory (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf T).over V))) :=
      derived_symmetric_monoidal_tensor (T.over V)
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    letI : MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf T).over V)) :=
      TauCeti.SheafOfModules.monoidalCategory (T.over V)
    letI : (SheafOfModules.overFunctor (ringCatSheaf T) V).Additive := { map_add := by intros; rfl }
    letI : (Sheaf.modulePullback T (T.over V) rFl).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso T (T.over V) rFl).choose
    let resFl := Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl
    let G := (SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategory
    letI : resFl.Braided := Sheaf.pullback_symmetric_monoidal T (T.over V) rFl
    ∃ (b₀ : Sheaf.modulePullback T (T.over V) rFl ≅
        SheafOfModules.overFunctor (ringCatSheaf T) V)
      (hb₀ : @NatTrans.IsMonoidal _ _ _ _ _ _
        (Sheaf.modulePullback T (T.over V) rFl)
        (SheafOfModules.overFunctor (ringCatSheaf T) V) b₀.hom
        (Sheaf.modulePullbackMonoidal T (T.over V) rFl).toLaxMonoidal
        (inferInstance : (SheafOfModules.overFunctor (ringCatSheaf T) V).Monoidal).toLaxMonoidal),
      ∃ m : G.Monoidal, ∃ a : resFl ≅ G,
        @NatTrans.IsMonoidal _ _ _ _ _ _ resFl G a.hom _ m.toLaxMonoidal ∧
        ∀ X : CochainComplex A ℤ,
          a.hom.app (DerivedCategory.Q.obj X) ≫
            ((SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategoryFactors
              (C₂ := SheafOfModules.{u} ((ringCatSheaf T).over V))).hom.app X =
          (Sheaf.ringedToposPullbackCochainComparison T (T.over V) rFl).app X ≫
            (DerivedCategory.Q
              (C := SheafOfModules.{u} ((ringCatSheaf T).over V))).map
              ((@NatIso.mapHomologicalComplex _ _ _ _ _ _ _ _ _
                (CategoryTheory.Functor.preservesZeroMorphisms_of_additive
                  (Sheaf.modulePullback T (T.over V) rFl))
                (CategoryTheory.Functor.preservesZeroMorphisms_of_additive
                  (SheafOfModules.overFunctor (ringCatSheaf T) V))
                b₀ (ComplexShape.up ℤ)).hom.app X) := by
  obtain ⟨b₀, hb₀⟩ :=
    HodgeAtoms.Stack.sliceProjectionModulePullback_monoidalIso T V rFl eFl hStructFl
  letI := derived_monoidal_structure T
  letI := derived_monoidal_structure (T.over V)
  letI := derived_symmetric_monoidal_tensor T
  letI := derived_symmetric_monoidal_tensor (T.over V)
  letI : HasDerivedCategory.{u} (SheafOfModules.{u} ((ringCatSheaf T).over V)) :=
    inferInstanceAs (HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf (T.over V))))
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf T).over V))) :=
    derived_monoidal_structure (T.over V)
  letI : SymmetricCategory (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf T).over V))) :=
    derived_symmetric_monoidal_tensor (T.over V)
  letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
  letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
  letI : MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf T).over V)) :=
    TauCeti.SheafOfModules.monoidalCategory (T.over V)
  letI : (SheafOfModules.overFunctor (ringCatSheaf T) V).Additive := { map_add := by intros; rfl }
  letI : (Sheaf.modulePullback T (T.over V) rFl).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso T (T.over V) rFl).choose
  letI : (Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl).Braided :=
    Sheaf.pullback_symmetric_monoidal T (T.over V) rFl
  letI : (Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl).Monoidal :=
    Functor.Braided.toMonoidal
  -- The cochain-level comparison: derived pullback, then `b₀`, then the inverse
  -- factorization of derived restriction.
  let α : DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf T)) ⋙
        Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl ⟶
      DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf T)) ⋙
        (SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategory :=
    (Sheaf.ringedToposPullbackCochainComparison T (T.over V) rFl) ≫
      Functor.whiskerRight
        ((@NatIso.mapHomologicalComplex _ _ _ _ _ _ _ _ _
          (CategoryTheory.Functor.preservesZeroMorphisms_of_additive
            (Sheaf.modulePullback T (T.over V) rFl))
          (CategoryTheory.Functor.preservesZeroMorphisms_of_additive
            (SheafOfModules.overFunctor (ringCatSheaf T) V))
          b₀ (ComplexShape.up ℤ)).hom)
        (DerivedCategory.Q (C := SheafOfModules.{u} ((ringCatSheaf T).over V))) ≫
      ((SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategoryFactors
        (C₂ := SheafOfModules.{u} ((ringCatSheaf T).over V))).inv
  have hαapp : ∀ X : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ,
      α.app X =
        (Sheaf.ringedToposPullbackCochainComparison T (T.over V) rFl).app X ≫
          (DerivedCategory.Q
            (C := SheafOfModules.{u} ((ringCatSheaf T).over V))).map
            ((@NatIso.mapHomologicalComplex _ _ _ _ _ _ _ _ _
              (CategoryTheory.Functor.preservesZeroMorphisms_of_additive
                (Sheaf.modulePullback T (T.over V) rFl))
              (CategoryTheory.Functor.preservesZeroMorphisms_of_additive
                (SheafOfModules.overFunctor (ringCatSheaf T) V))
              b₀ (ComplexShape.up ℤ)).hom.app X) ≫
          ((SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategoryFactors
            (C₂ := SheafOfModules.{u} ((ringCatSheaf T).over V))).inv.app X :=
    fun X => rfl
  -- `α` is an isomorphism at every cochain complex: true on a flat K-flat
  -- resolution, and naturality along `res.toK` transports this to `X`.
  have hαiso : ∀ X : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ,
      IsIso (α.app X) := by
    intro X
    obtain ⟨res⟩ := (FlatKResolution.exists T).1 X
    haveI hP : IsIso (α.app res.P) := by
      rw [hαapp]
      have hcI : IsIso ((Sheaf.ringedToposPullbackCochainComparison T (T.over V) rFl).app
          res.P) :=
        Sheaf.cochainComparison_isIso_of_flat_kflat T (T.over V) rFl res.P
          res.flat_terms res.kFlat
      haveI hbI : IsIso ((@NatIso.mapHomologicalComplex _ _ _ _ _ _ _ _ _
          (CategoryTheory.Functor.preservesZeroMorphisms_of_additive
            (Sheaf.modulePullback T (T.over V) rFl))
          (CategoryTheory.Functor.preservesZeroMorphisms_of_additive
            (SheafOfModules.overFunctor (ringCatSheaf T) V))
          b₀ (ComplexShape.up ℤ)).hom.app res.P) := NatIso.hom_app_isIso _ _
      have hqI : IsIso ((DerivedCategory.Q
            (C := SheafOfModules.{u} ((ringCatSheaf T).over V))).map
          ((@NatIso.mapHomologicalComplex _ _ _ _ _ _ _ _ _
            (CategoryTheory.Functor.preservesZeroMorphisms_of_additive
              (Sheaf.modulePullback T (T.over V) rFl))
            (CategoryTheory.Functor.preservesZeroMorphisms_of_additive
              (SheafOfModules.overFunctor (ringCatSheaf T) V))
            b₀ (ComplexShape.up ℤ)).hom.app res.P)) :=
        @Functor.map_isIso _ _ _ _ _ _ _ _ hbI
      have hiI : IsIso (((SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategoryFactors
            (C₂ := SheafOfModules.{u} ((ringCatSheaf T).over V))).inv.app res.P) :=
        inferInstance
      exact IsIso.comp_isIso' hcI (IsIso.comp_isIso' hqI hiI)
    haveI : IsIso ((DerivedCategory.Q
        (C := SheafOfModules.{u} (ringCatSheaf T))).map res.toK) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ res.toK).mpr res.quasi_iso
    have hnat := α.naturality res.toK
    simp only [Functor.comp_map] at hnat
    have hxeq : α.app X =
        inv ((Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl).map
          ((DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf T))).map res.toK)) ≫
        α.app res.P ≫
        ((SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategory).map
          ((DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf T))).map res.toK) := by
      apply (cancel_epi ((Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl).map
        ((DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf T))).map res.toK))).1
      rw [hnat]
      simp only [Functor.comp_map, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
      rfl
    rw [hxeq]
    haveI hu : IsIso ((Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl).map
        ((DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf T))).map res.toK)) :=
      Functor.map_isIso _ _
    haveI hv : IsIso (((SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategory).map
        ((DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf T))).map res.toK)) :=
      Functor.map_isIso _ _
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' hP hv)
  haveI : IsIso α := (NatTrans.isIso_iff_isIso_app α).mpr hαiso
  let αIso : DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf T)) ⋙
        Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl ≅
      DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf T)) ⋙
        (SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategory :=
    asIso α
  let hFF := Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf T)))
    (HomologicalComplex.quasiIso (SheafOfModules.{u} (ringCatSheaf T)) (ComplexShape.up ℤ))
    (DerivedCategory (SheafOfModules.{u} (ringCatSheaf (T.over V))))
  let a : Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl ≅
      (SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategory :=
    hFF.preimageIso αIso
  have happ : ∀ X : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ,
      a.hom.app ((DerivedCategory.Q
        (C := SheafOfModules.{u} (ringCatSheaf T))).obj X) = α.app X := by
    intro X
    have hmap : ((CategoryTheory.Functor.whiskeringLeft _ _ _).obj
        (DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf T)))).map a.hom = α := by
      have h1 := hFF.map_preimage αIso.hom
      rw [show a.hom = hFF.preimage αIso.hom from rfl, h1]
      rfl
    exact NatTrans.congr_app hmap X
  let m : ((SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategory).Monoidal :=
    @Functor.Monoidal.transport _ _ (derived_monoidal_structure T) _ _
      (derived_monoidal_structure (T.over V)) _ _ Functor.Braided.toMonoidal a
  refine ⟨b₀, hb₀, m, a, ?_, ?_⟩
  · exact Functor.Monoidal.natTransIsMonoidal_of_transport a
  intro X
  have hgen : ∀ {C : Type (u + 1)} [Category.{u, u + 1} C] {A B D E : C} (a : A ⟶ B) (b : B ⟶ D)
      (e : E ≅ D), (a ≫ b ≫ e.inv) ≫ e.hom = a ≫ b := by
    intro C _ A B D E a b e
    simp [Category.assoc]
  rw [happ X, hαapp X]
  exact hgen ((Sheaf.ringedToposPullbackCochainComparison T (T.over V) rFl).app X)
    ((DerivedCategory.Q
      (C := SheafOfModules.{u} ((ringCatSheaf T).over V))).map
      ((@NatIso.mapHomologicalComplex _ _ _ _ _ _ _ _ _
        (CategoryTheory.Functor.preservesZeroMorphisms_of_additive
          (Sheaf.modulePullback T (T.over V) rFl))
        (CategoryTheory.Functor.preservesZeroMorphisms_of_additive
          (SheafOfModules.overFunctor (ringCatSheaf T) V))
        b₀ (ComplexShape.up ℤ)).hom.app X))
    (((SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategoryFactors
      (C₂ := SheafOfModules.{u} ((ringCatSheaf T).over V))).app X)

end HodgeAtoms
