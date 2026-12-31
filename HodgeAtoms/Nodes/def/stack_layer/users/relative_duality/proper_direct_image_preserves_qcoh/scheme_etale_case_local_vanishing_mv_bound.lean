module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_local_vanishing_mv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_h1_vanish
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.etale_restrictions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.ModuleCohomologyOverObjectVanishing
import StacksFrontier.CategoryTheory.Sites.GlobalSections.CohomologyOverAnObject
import StacksFrontier.AlgebraicGeometry.Cohomology.UniformVanishing.Basic
import StacksFrontier.AlgebraicGeometry.Cohomology.UniformVanishing.CoverInduction
import TauCeti.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_simultaneous_subproduct_refinement.etale_fibre_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import TauCeti.AlgebraicGeometry.Scheme.Opens

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

attribute [local instance] HasExt.standard

namespace HodgeAtoms.Stack

universe u

variable {Y P : Scheme.{u}} (π : P ⟶ Y) [Etale π]

/-- Affine vanishing: sheaf cohomology of a quasi-coherent module over an affine chart
object of `h_Y` vanishes in positive degrees. -/
theorem openEtaleH'_subsingleton_of_isAffineOpen {Q : Scheme.{u}} (π' : Q ⟶ Y) [Etale π']
    {V : Q.Opens} (hV : IsAffineOpen V)
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))
    (hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) M)
    (p : ℕ) (hp : 0 < p) :
    Subsingleton (((SheafOfModules.toSheaf _).obj M).H' p (openEtaleObj π' V)) := by
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : HasBinaryProducts (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts _ (schemeStack_isDeligneMumford _)
  haveI : M.IsQuasicoherent := hM
  have hMover : (M.over (openEtaleObj π' V)).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_over
      (R := ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
      M (openEtaleObj π' V)
  let e := structureSheafComparison_gen (schemeStack Y).toSchPseudofunctor
  let M' : SheafOfModules.{u + 1} (structureSheaf (schemeStack Y).toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars e.inv).obj M
  have hcM' : (M'.over (openEtaleObj π' V)).IsQuasicoherent := by
    have hrr : M'.over (openEtaleObj π' V) =
        (SheafOfModules.restrictScalars
          (((etaleTopology (schemeStack Y).toSchPseudofunctor).overPullback RingCat.{u + 1}
            (openEtaleObj π' V)).map e.inv)).obj (M.over (openEtaleObj π' V)) := rfl
    rw [hrr]
    exact isQuasicoherent_restrictScalars_of_iso
      (((etaleTopology (schemeStack Y).toSchPseudofunctor).overPullback RingCat.{u + 1}
        (openEtaleObj π' V)).mapIso e).symm hMover
  have hvan := affineEtaleH1Vanish (schemeStack Y).toSchPseudofunctor (openEtaleObj π' V) M'
    V.toScheme hV (Iso.refl _) hcM' p hp
  have htoSheaf : ((SheafOfModules.toSheaf _).obj (M'.over (openEtaleObj π' V))) =
      (((SheafOfModules.toSheaf _).obj M).over (openEtaleObj π' V)) := rfl
  rw [htoSheaf] at hvan
  haveI : Limits.PreservesFiniteColimits
      ((etaleTopology (schemeStack Y).toSchPseudofunctor).overPullback AddCommGrpCat.{u + 1}
        (openEtaleObj π' V)) :=
    Stacks.Cohomology.LocalizedSite.preservesFiniteColimits_overPullback.{u + 1, u + 1, u + 1}
      _ _
  haveI : ((etaleTopology (schemeStack Y).toSchPseudofunctor).overPullback
      AddCommGrpCat.{u + 1} (openEtaleObj π' V)).PreservesInjectiveObjects :=
    Stacks.Cohomology.LocalizedSite.preservesInjectiveObjects_overPullback.{u + 1, u + 1, u + 1}
      _ _
  exact (Stacks.Cohomology.OverObjectCohomology.subsingleton_H_over_iff_subsingleton_H'
    (etaleTopology (schemeStack Y).toSchPseudofunctor) (openEtaleObj π' V)
    (Functor.sheafAdjunctionContinuous (Over.forget _) _ _ _) _ p).1 hvan

/-- Uniform finite cohomological bound over a quasi-compact quasi-separated scheme `P`
over `Y`, stable under étale base change on `P` from an affine base change: for every
quasi-coherent module on `h_Y`, every scheme `Q` étale over `P` whose preimages of affine
opens of `P` are affine, the sheaf cohomology over the chart `Q ⟶ Y` vanishes above a
bound depending only on `π`. -/
theorem exists_openEtale_subsingleton_bound_uniform {S : Scheme.{u}} (γ : P ⟶ S)
    [QuasiCompact γ] [QuasiSeparated γ] [IsAffine S]
 :
    ∃ d : ℕ, ∀ (M : SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))),
      SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) M →
      ∀ (Q : Scheme.{u}) (a : Q ⟶ P) [Etale a],
      (∀ V : P.Opens, IsAffineOpen V → IsAffineOpen (a ⁻¹ᵁ V)) →
      ∀ p : ℕ, d ≤ p →
        Subsingleton (((SheafOfModules.toSheaf _).obj M).H' p (openEtaleObj (a ≫ π) ⊤)) := by
  classical
  have hbase : ∀ (U W : P.Opens), IsAffineOpen U → IsCompact (W : Set P) → W ≤ U →
      ∃ d : ℕ, ∀ (M : SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))),
        SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) M →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ P) [Etale a],
        (∀ V : P.Opens, IsAffineOpen V → IsAffineOpen (a ⁻¹ᵁ V)) →
        ∀ p : ℕ, d ≤ p →
          Subsingleton (((SheafOfModules.toSheaf _).obj M).H' p
            (openEtaleObj (a ≫ π) (a ⁻¹ᵁ W))) := by
    intro U W hU hW hWU
    obtain ⟨s, hsW⟩ := IsAffineOpen.exists_finset_sup_basicOpen_eq hU hW hWU
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨1, fun M hM Q a _ haff p hp => ?_⟩
      have hWbot : W = ⊥ := by
        rw [← hsW]
        simp
      subst hWbot
      have hbot : a ⁻¹ᵁ (⊥ : P.Opens) = ⊥ := by
        ext x
        simp
      rw [hbot]
      exact openEtaleH'_subsingleton_of_isAffineOpen (a ≫ π) (isAffineOpen_bot Q) M hM p
        (by omega)
    · refine ⟨s.card, fun M hM Q a _ haff p hp => ?_⟩
      have hpre_inf2 : ∀ (V W' : P.Opens), a ⁻¹ᵁ (V ⊓ W') = a ⁻¹ᵁ V ⊓ a ⁻¹ᵁ W' := by
        intro V W'
        ext x
        simp
      have hpre_sup2 : ∀ (V W' : P.Opens), a ⁻¹ᵁ (V ⊔ W') = a ⁻¹ᵁ V ⊔ a ⁻¹ᵁ W' := by
        intro V W'
        ext x
        simp
      have hpre_inf : ∀ (t : Finset {f : Γ(P, U) // P.basicOpen f ≤ W})
          (U' : {f : Γ(P, U) // P.basicOpen f ≤ W} → P.Opens),
          a ⁻¹ᵁ (t.inf U') = t.inf (fun i => a ⁻¹ᵁ U' i) := by
        intro t U'
        induction t using Finset.induction with
        | empty =>
          simp [show a ⁻¹ᵁ (⊤ : P.Opens) = ⊤ from by ext x; simp]
        | insert i t _ ih =>
          rw [Finset.inf_insert, hpre_inf2, ih, Finset.inf_insert]
      have hpre_sup : ∀ (t : Finset {f : Γ(P, U) // P.basicOpen f ≤ W})
          (U' : {f : Γ(P, U) // P.basicOpen f ≤ W} → P.Opens),
          a ⁻¹ᵁ (t.sup U') = t.sup (fun i => a ⁻¹ᵁ U' i) := by
        intro t U'
        induction t using Finset.induction with
        | empty =>
          simp [show a ⁻¹ᵁ (⊥ : P.Opens) = ⊥ from by ext x; simp]
        | insert i t _ ih =>
          rw [Finset.sup_insert, hpre_sup2, ih, Finset.sup_insert]
      have hgoal : a ⁻¹ᵁ W = s.sup (fun i => a ⁻¹ᵁ P.basicOpen i.val) := by
        have h1 : a ⁻¹ᵁ W = a ⁻¹ᵁ (s.sup fun i => P.basicOpen i.val) := by
          rw [hsW]
        rw [h1]
        exact hpre_sup s _
      rw [hgoal]
      show Subsingleton (((SheafOfModules.toSheaf _).obj M).H' p
        (openEtaleObj (a ≫ π) (s.sup fun i => a ⁻¹ᵁ P.basicOpen i.val)))
      refine openEtale_subsingleton_sup_finset (a ≫ π) _ _ (fun _ => 1) _ hne _ ?_ ?_ p hp
      · intro t _ htne p' hp'
        obtain ⟨f, hf⟩ : t.inf (fun i : {f : Γ(P, U) // P.basicOpen f ≤ W} =>
            P.basicOpen i.val) ∈ Set.range (fun f : Γ(P, U) => P.basicOpen f) := by
          rw [← Finset.inf'_eq_inf htne]
          exact Finset.inf'_mem _ Scheme.inf_mem_range_basicOpen _ htne _
            (fun i _ => ⟨i.val, rfl⟩)
        have hpre : t.inf (fun i => a ⁻¹ᵁ P.basicOpen i.val) = a ⁻¹ᵁ P.basicOpen f := by
          rw [← hpre_inf]
          exact congrArg (fun V => a ⁻¹ᵁ V) hf.symm
        rw [hpre]
        exact openEtaleH'_subsingleton_of_isAffineOpen (a ≫ π)
          (haff _ (hU.basicOpen f)) M hM p' (by omega)
      · intro t ht _
        have hcardt : t.card ≤ s.card := Finset.card_le_card ht
        omega
  have key : ∀ (W : P.Opens), IsCompact (W : Set P) → IsQuasiSeparated (W : Set P) →
      ∃ d : ℕ, ∀ (M : SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))),
        SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) M →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ P) [Etale a],
        (∀ V : P.Opens, IsAffineOpen V → IsAffineOpen (a ⁻¹ᵁ V)) →
        ∀ p : ℕ, d ≤ p →
          Subsingleton (((SheafOfModules.toSheaf _).obj M).H' p
            (openEtaleObj (a ≫ π) (a ⁻¹ᵁ W))) := by
    intro W hW
    refine compact_open_induction_on (P := fun W => IsQuasiSeparated (W : Set P) →
      ∃ d : ℕ, ∀ (M : SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))),
        SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) M →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ P) [Etale a],
        (∀ V : P.Opens, IsAffineOpen V → IsAffineOpen (a ⁻¹ᵁ V)) →
        ∀ p : ℕ, d ≤ p →
          Subsingleton (((SheafOfModules.toSheaf _).obj M).H' p
            (openEtaleObj (a ≫ π) (a ⁻¹ᵁ W)))) W hW ?_ ?_
    · intro _
      exact hbase ⊥ ⊥ (isAffineOpen_bot P) isCompact_empty le_rfl
    · intro S hS U ih hSU
      obtain ⟨d₁, hd₁⟩ := ih (hSU.of_subset Set.subset_union_left)
      obtain ⟨d₂, hd₂⟩ := hbase U.val (S ⊓ U.val) U.property
        (hSU _ _ Set.subset_union_left S.isOpen hS Set.subset_union_right U.val.isOpen
          U.property.isCompact) inf_le_right
      refine ⟨max d₁ (d₂ + 1), fun M hM Q a _ haff p hp => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
      have haU : IsAffineOpen (a ⁻¹ᵁ U.val) := haff _ U.property
      have hpre_sup2 : a ⁻¹ᵁ (S ⊔ U.val) = a ⁻¹ᵁ S ⊔ a ⁻¹ᵁ U.val := by
        ext x
        simp
      have hpre_inf2 : a ⁻¹ᵁ (S ⊓ U.val) = a ⁻¹ᵁ S ⊓ a ⁻¹ᵁ U.val := by
        ext x
        simp
      rw [hpre_sup2]
      refine openEtale_subsingleton_sup (a ≫ π) m _ ?_ ?_ ?_
      · rw [← hpre_inf2]
        exact hd₂ M hM Q a haff m (by omega)
      · exact hd₁ M hM Q a haff (m + 1) (by omega)
      · exact openEtaleH'_subsingleton_of_isAffineOpen (a ≫ π) haU M hM (m + 1) (by omega)
  haveI : CompactSpace S := inferInstance
  haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace γ
  haveI : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated γ
  obtain ⟨d, hd⟩ := key ⊤ isCompact_univ (.of_quasiSeparatedSpace _)
  refine ⟨d, fun M hM Q a _ haff p hp => ?_⟩
  have htop : a ⁻¹ᵁ (⊤ : P.Opens) = ⊤ := by
    ext x
    simp
  rw [← htop]
  exact hd M hM Q a haff p hp

end HodgeAtoms.Stack
