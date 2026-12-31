module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_locally_surjective_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.Concepts.EtaleNilpotentThickeningLift
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_cover_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_category_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.f_u_representable_eval

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u







namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)



end RelativeDmCotangentPresentationMap

set_option quotPrecheck false in
local notation "EtaleRing" T:max =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)









section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)


variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]










end

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max => (schemeMapToEtaleRingedTopos i).structureMap

/-- A point of a scheme etale chart is hit by an affine pullback chart along a
square-zero thickening: step of `squareZeroEtaleQuotient_affineCover`. -/
private theorem squareZeroEtaleQuotient_affineCover_points {T T' : Scheme.{u}} (i : T ⟶ T')
    (hci : IsClosedImmersion i) (A0 : T.Etale) (Bfull : T'.Etale)
    (comp0 : A0.left ⟶ Bfull.left) (hcart0 : IsPullback comp0 A0.hom Bfull.hom i)
    (x : Points (((schemeEtaleComparisonFunctor T).obj A0).object.V.obj)) :
    let Bk : {W : Bfull.left.Opens // IsAffineOpen W} → T'.Etale :=
      fun k => Scheme.Etale.mk (Scheme.Opens.ι k.1 ≫ Bfull.hom)
    let Ak : {W : Bfull.left.Opens // IsAffineOpen W} → T.Etale :=
      fun k => Scheme.Etale.mk (Limits.pullback.snd (Bk k).hom i)
    let inclk : ∀ k, Ak k ⟶ A0 := fun k =>
      MorphismProperty.Over.homMk
        (hcart0.lift (Limits.pullback.fst (Bk k).hom i ≫ Scheme.Opens.ι k.1)
          (Limits.pullback.snd (Bk k).hom i) (by
          calc (Limits.pullback.fst (Bk k).hom i ≫ Scheme.Opens.ι k.1) ≫ Bfull.hom
              = Limits.pullback.fst (Bk k).hom i ≫ (Scheme.Opens.ι k.1 ≫ Bfull.hom) :=
                Category.assoc _ _ _
            _ = Limits.pullback.fst (Bk k).hom i ≫ (Bk k).hom := rfl
            _ = Limits.pullback.snd (Bk k).hom i ≫ i := Limits.pullback.condition))
        (hcart0.lift_snd _ _ _)
    ∃ (k : {W : Bfull.left.Opens // IsAffineOpen W})
      (y : Points (((schemeEtaleComparisonFunctor T).obj (Ak k)).object.V.obj)),
      Points.map (EtaleSiteHom.φ ((inducedFunctor
        (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor => Q.object)).map
          ((schemeEtaleComparisonFunctor T).map (inclk k)))).hom y = x := by
  intro Bk Ak inclk
  haveI : IsClosedImmersion i := hci
  obtain ⟨a, ha⟩ := Points.exists_rep x
  obtain ⟨K, hK, ⟨e⟩⟩ := a.isSpecOfField
  haveI : Nontrivial ↥K := ⟨hK.exists_pair_ne⟩
  haveI : Nonempty a.S := ⟨e.inv.base (Classical.arbitrary (PrimeSpectrum K))⟩
  haveI : Subsingleton (PrimeSpectrum K) := by
    refine ⟨fun p q => ?_⟩
    obtain ⟨I, hI⟩ := p
    obtain ⟨J, hJ⟩ := q
    have hIbot : I = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      rw [Ideal.mem_bot]
      by_contra hx0
      obtain ⟨y, hy⟩ := hK.mul_inv_cancel hx0
      exact hI.ne_top' (Ideal.eq_top_of_isUnit_mem _ hx
        ⟨⟨x, y, hy, (hK.mul_comm y x).trans hy⟩, rfl⟩)
    have hJbot : J = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      rw [Ideal.mem_bot]
      by_contra hx0
      obtain ⟨y, hy⟩ := hK.mul_inv_cancel hx0
      exact hJ.ne_top' (Ideal.eq_top_of_isUnit_mem _ hx
        ⟨⟨x, y, hy, (hK.mul_comm y x).trans hy⟩, rfl⟩)
    congr 1
    exact hIbot.trans hJbot.symm
  haveI : Subsingleton ↥(Spec K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  haveI : Subsingleton a.S := by
    refine ⟨fun s t => ?_⟩
    have hs : e.hom.base s = e.hom.base t := Subsingleton.elim _ _
    simpa using congrArg e.inv.base hs
  set tpt := a.x.base (Classical.arbitrary a.S) with htpt
  obtain ⟨_, ⟨W, hWaff, rfl⟩, hxW, -⟩ :=
    (Scheme.isBasis_affineOpens Bfull.left).exists_subset_of_mem_open
      (Set.mem_univ ((comp0).base tpt)) isOpen_univ
  refine ⟨⟨W, hWaff⟩, ?_⟩
  have hrange : Set.range (a.x ≫ comp0).base ⊆ Set.range (Scheme.Opens.ι W).base := by
      rintro y ⟨s, rfl⟩
      have hs : s = Classical.arbitrary a.S := Subsingleton.elim _ _
      refine ⟨⟨(a.x ≫ comp0).base s, ?_⟩, rfl⟩
      rw [hs]
      exact hxW
  have hι : AlgebraicGeometry.IsOpenImmersion (Scheme.Opens.ι W) :=
    inferInstanceAs (AlgebraicGeometry.IsOpenImmersion
      (Bfull.left.ofRestrict (TopologicalSpace.Opens.isOpenEmbedding W)))
  set aBk : a.S ⟶ (Bk ⟨W, hWaff⟩).left :=
    @AlgebraicGeometry.IsOpenImmersion.lift _ _ _ (Scheme.Opens.ι W) (a.x ≫ comp0) hι hrange with haBk
  set aAk : a.S ⟶ (Ak ⟨W, hWaff⟩).left :=
    Limits.pullback.lift aBk (a.x ≫ A0.hom)
      (show aBk ≫ (Scheme.Opens.ι W ≫ Bfull.hom) = (a.x ≫ A0.hom) ≫ i from
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ Bfull.hom)
            (@AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _ (Scheme.Opens.ι W)
              (a.x ≫ comp0) hι hrange))).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (a.x ≫ ·) hcart0.w).trans (Category.assoc _ _ _).symm))) with haAk
  refine ⟨Points.mk ⟨a.S, a.isSpecOfField, aAk⟩, ?_⟩
  rw [Points.map_mk]
  have hmapφ : EtaleSiteHom.φ ((inducedFunctor
      (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor => Q.object)).map
        ((schemeEtaleComparisonFunctor T).map (inclk ⟨W, hWaff⟩))) =
      AlgSpace.ofScheme.map (inclk ⟨W, hWaff⟩).left :=
    schemeEtaleComparisonFunctor_map_φ T (inclk ⟨W, hWaff⟩)
  rw [hmapφ]
  have hcomp : aAk ≫ (inclk ⟨W, hWaff⟩).left = a.x := by
    apply hcart0.hom_ext
    · calc (aAk ≫ (inclk ⟨W, hWaff⟩).left) ≫ comp0
          = aAk ≫ (Limits.pullback.fst (Bk ⟨W, hWaff⟩).hom i ≫ Scheme.Opens.ι W) :=
            (Category.assoc _ _ _).trans (congrArg (aAk ≫ ·) (hcart0.lift_fst _ _ _))
        _ = (aAk ≫ Limits.pullback.fst (Bk ⟨W, hWaff⟩).hom i) ≫ Scheme.Opens.ι W := (Category.assoc _ _ _).symm
        _ = aBk ≫ Scheme.Opens.ι W := by
            rw [haAk]
            exact congrArg (· ≫ Scheme.Opens.ι W) (Limits.pullback.lift_fst _ _ _)
        _ = a.x ≫ comp0 :=
          @AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _ (Scheme.Opens.ι W)
            (a.x ≫ comp0) hι hrange
        _ = a.x ≫ comp0 := rfl
    · calc (aAk ≫ (inclk ⟨W, hWaff⟩).left) ≫ A0.hom
          = aAk ≫ Limits.pullback.snd (Bk ⟨W, hWaff⟩).hom i :=
            (Category.assoc _ _ _).trans (congrArg (aAk ≫ ·) (hcart0.lift_snd _ _ _))
        _ = a.x ≫ A0.hom := by
            rw [haAk]
            exact Limits.pullback.lift_snd _ _ _
  have happeq : (AlgSpace.ofScheme.map (inclk ⟨W, hWaff⟩).left).hom.app (op a.S) aAk =
      a.x := by
    rw [TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom]
    exact hcomp
  rw [← ha]
  show Points.mk ⟨a.S, a.isSpecOfField,
      (AlgSpace.ofScheme.map (inclk ⟨W, hWaff⟩).left).hom.app (op a.S) aAk⟩ = Points.mk a
  rw [happeq]
  rfl


private theorem squareZeroEtaleQuotient_affineCover {T T' : Scheme.{u}} (i : T ⟶ T')
    (hci : IsClosedImmersion i) (A0 : T.Etale) (Bfull : T'.Etale)
    (comp0 : A0.left ⟶ Bfull.left) (hcart0 : IsPullback comp0 A0.hom Bfull.hom i) :
    let Gc : T.Etale ⥤ AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
      schemeEtaleComparisonFunctor T ⋙
        inducedFunctor (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor =>
          Q.object)
    let Bk : {W : Bfull.left.Opens // IsAffineOpen W} → T'.Etale :=
      fun k => Scheme.Etale.mk (Scheme.Opens.ι k.1 ≫ Bfull.hom)
    let Ak : {W : Bfull.left.Opens // IsAffineOpen W} → T.Etale :=
      fun k => Scheme.Etale.mk (Limits.pullback.snd (Bk k).hom i)
    let inclk : ∀ k, Ak k ⟶ A0 := fun k =>
      MorphismProperty.Over.homMk
        (hcart0.lift (Limits.pullback.fst (Bk k).hom i ≫ Scheme.Opens.ι k.1)
          (Limits.pullback.snd (Bk k).hom i) (by
          calc (Limits.pullback.fst (Bk k).hom i ≫ Scheme.Opens.ι k.1) ≫ Bfull.hom
              = Limits.pullback.fst (Bk k).hom i ≫ (Scheme.Opens.ι k.1 ≫ Bfull.hom) :=
                Category.assoc _ _ _
            _ = Limits.pullback.fst (Bk k).hom i ≫ (Bk k).hom := rfl
            _ = Limits.pullback.snd (Bk k).hom i ≫ i := Limits.pullback.condition))
        (hcart0.lift_snd _ _ _)
    Sieve.ofArrows (fun k => Gc.obj (Ak k)) (fun k => Gc.map (inclk k)) ∈
      etaleTopology (schemeStack T).toSchPseudofunctor (Gc.obj A0) := by
  intro Gc Bk Ak inclk
  let κ : Type u := {W : Bfull.left.Opens // IsAffineOpen W}
  haveI : Etale Bfull.hom := Bfull.prop
  let Ak_sch : κ → Scheme.{u} := fun k => Limits.pullback (Bk k).hom i
  let hT : IsDeligneMumford (schemeStack T) := SchemeDM T
  apply Precoverage.generate_mem_toGrothendieck
  constructor
  · intro W f _
    exact etaleSiteHom_isEtale (schemeStack T) hT f
  · intro x
    obtain ⟨k, y, hy⟩ := squareZeroEtaleQuotient_affineCover_points i hci A0 Bfull comp0 hcart0 x
    refine ⟨Gc.obj (Ak k), Gc.map (inclk k), ?_, y, ?_⟩
    · exact Presieve.ofArrows.mk k
    · exact hy
/-- In the algebraic-space étale site of the stack associated to `T`, every object `U`
along a square-zero thickening `i : T ⟶ T'` admits an `etaleTopology`-covering sieve whose
arrows factor through affine scheme étale charts (via `schemeEtaleComparisonFunctor`)
with affine Cartesian lifts over `i`: step of `squareZeroEtaleLocallySurjective` and
`squareZeroEtaleKernel`. -/
theorem squareZeroEtaleQuotient_coverAff_shared {T T' : Scheme.{u}} (i : T ⟶ T')
    (hci : IsClosedImmersion i) (hsq : Scheme.Hom.ker i ^ 2 = 0) :
     ∀ (U : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor),
      ∃ S ∈ etaleTopology (schemeStack T).toSchPseudofunctor U,
        ∀ ⦃W : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor⦄ (f : W ⟶ U),
          S.arrows f →
          ∃ (A : T.Etale) (hA : IsAffine A.left) (B : T'.Etale) (hB : IsAffine B.left)
            (c : A.left ⟶ B.left), IsPullback c A.hom B.hom i ∧
            ∃ (g : ((schemeEtaleComparisonFunctor T).obj A).object ⟶ U)
              (h : W ⟶ ((schemeEtaleComparisonFunctor T).obj A).object), f = h ≫ g := by
    haveI : IsClosedImmersion i := hci
    obtain ⟨liftE, compE, hcartE, -⟩ := HodgeAtoms.exists_etale_nilpotent_thickening_lift.{u} i ⟨2, hsq⟩

    intro U
    let Gc : T.Etale ⥤ AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
      schemeEtaleComparisonFunctor T ⋙
        inducedFunctor (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor =>
          Q.object)
    have hGc : Sieve.coverByImage Gc U ∈ etaleTopology (schemeStack T).toSchPseudofunctor U := by
      haveI := schemeChart_coverDense (schemeStack T).toSchPseudofunctor
      apply (etaleTopology (schemeStack T).toSchPseudofunctor).superset_covering _
        (Functor.is_cover_of_isCoverDense (inducedFunctor (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor => Q.object)) (etaleTopology (schemeStack T).toSchPseudofunctor) U)
      intro W f hf
      obtain ⟨str⟩ := hf
      obtain ⟨A, ⟨iso⟩⟩ :=
        (schemeEtaleComparison_categoryEquivalence T).essSurj.mem_essImage str.obj
      refine ⟨A, str.lift ≫ ((inducedFunctor
        (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor => Q.object)).mapIso
          iso).inv, ((inducedFunctor
        (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor => Q.object)).mapIso
          iso).hom ≫ str.map, ?_⟩
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id, str.fac]
    let ι := Σ (A : T.Etale), Σ' (_ : IsAffine A.left), Σ (B : T'.Etale),
      Σ' (_ : IsAffine B.left), Σ (c : A.left ⟶ B.left), Σ' (_ : IsPullback c A.hom B.hom i),
      (Gc.obj A ⟶ U)
    let S : Sieve U := Sieve.ofArrows (fun idx : ι => Gc.obj idx.1)
      (fun idx => idx.2.2.2.2.2.2)
    refine ⟨S, ?_, ?_⟩
    · apply (etaleTopology (schemeStack T).toSchPseudofunctor).transitive hGc S
      intro Yy fY hfY
      obtain ⟨str⟩ := hfY
      set A0 := str.obj with hA0
      set Bfull := liftE.obj A0 with hBfull
      have hcart0 := hcartE A0
      let κ : Type u := {W : Bfull.left.Opens // IsAffineOpen W}
      haveI : Etale Bfull.hom := Bfull.prop
      let Bk : κ → T'.Etale := fun k => Scheme.Etale.mk (Scheme.Opens.ι k.1 ≫ Bfull.hom)
      let Ak_sch : κ → Scheme.{u} := fun k => Limits.pullback (Bk k).hom i
      let Ak : κ → T.Etale := fun k => Scheme.Etale.mk (Limits.pullback.snd (Bk k).hom i)
      let ck : ∀ k, (Ak k).left ⟶ (Bk k).left := fun k => Limits.pullback.fst (Bk k).hom i
      have hck : ∀ k, IsPullback (ck k) (Ak k).hom (Bk k).hom i :=
        fun k => ⟨⟨Limits.pullback.condition⟩, ⟨Limits.pullbackIsPullback (Bk k).hom i⟩⟩
      have hBaff : ∀ k, IsAffine (Bk k).left := fun k => k.2
      have hAaff : ∀ k, IsAffine (Ak k).left := by
        intro k
        have hclosed : IsClosedImmersion (Limits.pullback.fst (Bk k).hom i) := by
          show IsClosedImmersion (Limits.pullback.fst (Scheme.Opens.ι k.1 ≫ Bfull.hom) i)
          infer_instance
        exact (@IsClosedImmersion.isAffine_surjective_of_isAffine _ _ k.2 _ hclosed).1
      let inclk_sch : ∀ k, (Ak k).left ⟶ A0.left := fun k =>
        hcart0.lift (ck k ≫ Scheme.Opens.ι k.1) (Limits.pullback.snd (Bk k).hom i) (show (ck k ≫ Scheme.Opens.ι k.1) ≫ Bfull.hom = Limits.pullback.snd (Bk k).hom i ≫ i from
  ((Category.assoc _ _ _).trans ((congrArg (fun g => ck k ≫ g) (show Scheme.Opens.ι k.1 ≫ Bfull.hom = (Bk k).hom from rfl)).trans Limits.pullback.condition)))
      let inclk : ∀ k, Ak k ⟶ A0 := fun k =>
        MorphismProperty.Over.homMk (inclk_sch k) (hcart0.lift_snd _ _ _)
      have hT0 := squareZeroEtaleQuotient_affineCover i hci A0 Bfull (compE A0) (hcartE A0)
      apply (etaleTopology (schemeStack T).toSchPseudofunctor).superset_covering _
        ((etaleTopology (schemeStack T).toSchPseudofunctor).pullback_stable str.lift hT0)
      intro Z z hz
      have hz' : (Sieve.ofArrows (fun k => Gc.obj (Ak k)) (fun k => Gc.map (inclk k))).arrows
          (z ≫ str.lift) := hz
      rw [Sieve.mem_ofArrows_iff] at hz'
      obtain ⟨k, kz, hk⟩ := hz'
      show S.arrows (z ≫ fY)
      rw [Sieve.mem_ofArrows_iff]
      exact ⟨⟨Ak k, hAaff k, Bk k, hBaff k, ck k, hck k, Gc.map (inclk k) ≫ str.map⟩, kz,
        ((congrArg (z ≫ ·) str.fac).symm.trans (Category.assoc _ _ _).symm).trans
          ((congrArg (· ≫ str.map) hk).trans (Category.assoc _ _ _))⟩
    · intro W f hf
      rw [Sieve.mem_ofArrows_iff] at hf
      obtain ⟨idx, k, hk⟩ := hf
      exact ⟨idx.1, idx.2.1, idx.2.2.1, idx.2.2.2.1, idx.2.2.2.2.1, idx.2.2.2.2.2.1,
        idx.2.2.2.2.2.2, k, hk⟩


/-- For a square-zero immersion of schemes, the inverse-image structure map of the
induced étale ringed-topos morphism between their associated Deligne–Mumford stacks
is locally surjective. -/
@[blueprint "square_zero_etale_locally_surjective"]
theorem squareZeroEtaleLocallySurjective {T T' : Scheme.{u}} (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i) :
    let φ := EtaleStructureMap i
    Sheaf.IsLocallySurjective φ := by
  classical
  obtain ⟨hci, hsq⟩ := hi
  haveI : IsClosedImmersion i := hci
  have hnil : IsNilpotent (Scheme.Hom.ker i) := ⟨2, hsq⟩
  obtain ⟨liftE, compE, hcartE, -⟩ :=
    HodgeAtoms.exists_etale_nilpotent_thickening_lift.{u} i hnil
  let hT' : IsDeligneMumford (schemeStack T') := SchemeDM T'
  let hT : IsDeligneMumford (schemeStack T) := SchemeDM T
  let gs : StackInGroupoids.Hom (schemeStack T) (schemeStack T') := schemeStackMap i
  let geom : GeometricMorphism (etaleTopology (schemeStack T').toSchPseudofunctor)
      (etaleTopology (schemeStack T).toSchPseudofunctor) :=
    inducedEtaleGeometricMorphism gs hT' hT
  let φ : (Sheaf.ringedInverseImage geom).obj
        (structureSheafCommRing (schemeStack T').toSchPseudofunctor) ⟶
      structureSheafCommRing (schemeStack T).toSchPseudofunctor :=
    (inducedEtaleRingedToposMorphism gs hT' hT).structureMap
  letI : HasBinaryProducts (AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts (schemeStack T') hT'
  letI : HasPullbacks (AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor) :=
    etaleSite_hasPullbacks (schemeStack T').toSchPseudofunctor
  letI : PreservesLimitsOfShape (Discrete WalkingPair) (sectionPairFunctor gs hT' hT) :=
    sectionPairFunctor_preservesBinaryProducts gs hT' hT
  letI : PreservesLimitsOfShape WalkingCospan (sectionPairFunctor gs hT' hT) :=
    sectionPairFunctor_preservesPullbacks gs hT' hT
  letI : HasWeakSheafify (etaleTopology (schemeStack T).toSchPseudofunctor) (Type (u + 1)) :=
    (instHasSheafifyType (J := etaleTopology (schemeStack T).toSchPseudofunctor)).isRightAdjoint
  letI : HasColimitsOfSize.{u + 1, u + 1}
      (Sheaf (etaleTopology (schemeStack T).toSchPseudofunctor) (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  letI : Epi (Sigma.desc fun V : AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor =>
      terminal.from ((sectionPairFunctor gs hT' hT).obj V)) :=
    sectionPair_globalCoproductEpi gs hT' hT
  have hsieve : ∀ (c : AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor)
      (S : Sieve c), S ∈ etaleTopology (schemeStack T').toSchPseudofunctor c →
      Epi (Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor,
        {a : d ⟶ c // S.arrows a}) => (sectionPairFunctor gs hT' hT).map i.2.1) := by
    intro c S hS
    have h := sectionPair_coveringSieve_epi gs hT' hT c S hS
    let reindex := Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
      Sigma.ι (fun j : Σ d : AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor,
        {a : d ⟶ c // S.arrows a} => (sectionPairFunctor gs hT' hT).obj j.1)
        ⟨i.1.1, ⟨i.1.2, i.2⟩⟩)
    apply epi_of_epi_fac (f := reindex) (h := Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
        (sectionPairFunctor gs hT' hT).map i.1.2))
    apply Sigma.hom_ext
    intro i
    simp [reindex]
  let ηiso := fun V => inverse_image_sheafified_representable
    (etaleTopology (schemeStack T').toSchPseudofunctor)
    (etaleTopology (schemeStack T).toSchPseudofunctor) (sectionPairFunctor gs hT' hT) hsieve V
  have keyCalc : ∀ (V : AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
      (p : (geom.L.obj ((presheafToSheaf (etaleTopology (schemeStack T').toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U)) (s : globalFunctions V.V.obj),
      cotangentPulledBackRingSections geom φ p
        (((sheafificationAdjunction (etaleTopology (schemeStack T').toSchPseudofunctor)
          CommRingCat.{u + 1}).unit.app (structurePresheaf (schemeStack T').toSchPseudofunctor)).app
            (op V) s) =
        ((sheafificationAdjunction (etaleTopology (schemeStack T).toSchPseudofunctor)
          CommRingCat.{u + 1}).unit.app (structurePresheaf (schemeStack T).toSchPseudofunctor)).app
          (op U) (globalFunctionsMap ((ηiso V).hom.hom.app (op U) p).1.hom s) := by
    intro V U p s
    have hβ : ∀ s : globalFunctions V.V.obj,
        (structureSheafRingMap gs hT' hT).hom.app (op V)
          (((sheafificationAdjunction (etaleTopology (schemeStack T').toSchPseudofunctor)
            CommRingCat.{u + 1}).unit.app (structurePresheaf (schemeStack T').toSchPseudofunctor)).app
              (op V) s) =
          (sectionwiseValue gs hT' hT V s :
            ((Sheaf.ringedDirectImage geom).obj
              (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).obj.obj (op V)) := by
      intro s
      have hη : ∀ η : structurePresheaf (schemeStack T').toSchPseudofunctor ⟶
            ((Sheaf.ringedDirectImage geom).obj
              (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).obj,
          (((sheafificationAdjunction (etaleTopology (schemeStack T').toSchPseudofunctor)
            CommRingCat.{u + 1}).homEquiv (structurePresheaf (schemeStack T').toSchPseudofunctor) ((Sheaf.ringedDirectImage geom).obj (structureSheafCommRing (schemeStack T).toSchPseudofunctor))).symm η).hom.app (op V)
            (((sheafificationAdjunction (etaleTopology (schemeStack T').toSchPseudofunctor)
              CommRingCat.{u + 1}).unit.app (structurePresheaf (schemeStack T').toSchPseudofunctor)).app
                (op V) s) = η.app (op V) s := by
        intro η
        have h := Adjunction.homEquiv_unit (sheafificationAdjunction
          (etaleTopology (schemeStack T').toSchPseudofunctor) CommRingCat.{u + 1}) (structurePresheaf (schemeStack T').toSchPseudofunctor) ((Sheaf.ringedDirectImage geom).obj (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
          (((sheafificationAdjunction (etaleTopology (schemeStack T').toSchPseudofunctor)
            CommRingCat.{u + 1}).homEquiv (structurePresheaf (schemeStack T').toSchPseudofunctor) ((Sheaf.ringedDirectImage geom).obj (structureSheafCommRing (schemeStack T).toSchPseudofunctor))).symm η)
        rw [Equiv.apply_symm_apply] at h
        have h2 := congrArg (fun f => f.app (op V) s) h
        exact h2.symm
      simp only [structureSheafRingMap]
      exact hη _
    have htβ : (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv _ _ φ =
        structureSheafRingMap gs hT' hT := by
      have hφ : φ = ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv _ _).symm
          (structureSheafRingMap gs hT' hT) := rfl
      rw [hφ]
      exact Equiv.apply_symm_apply _ _
    have e := (cotangentPulledBackRingSections_exists geom φ p).choose_spec
      (((sheafificationAdjunction (etaleTopology (schemeStack T').toSchPseudofunctor)
        CommRingCat.{u + 1}).unit.app (structurePresheaf (schemeStack T').toSchPseudofunctor)).app
          (op V) s)
    have hf := (f_u_representable_eval (etaleTopology (schemeStack T').toSchPseudofunctor)
        (etaleTopology (schemeStack T).toSchPseudofunctor) (sectionPairFunctor gs hT' hT) hsieve).2
      ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
        (forget CommRingCat.{u + 1})).obj (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) V
      (sectionwiseValue gs hT' hT V s)
    have hτ : (geom.adj.homEquiv _ _).symm
          (((sheafificationAdjunction (etaleTopology (schemeStack T').toSchPseudofunctor)
            (Type (u + 1))).homEquiv _ _).symm
            (yonedaEquiv.symm (sectionwiseValue gs hT' hT V s :
              ((Sheaf.ringedDirectImage geom).obj
                (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).obj.obj (op V)))) =
        (ηiso V).hom ≫ sectionwiseValue gs hT' hT V s :=
      (Iso.inv_comp_eq (ηiso V)).mp hf
    exact e.trans (by
      rw [htβ, hβ s]
      simp only [evaluateDirectImageSection]
      rw [hτ]
      simp only [sectionwiseValue]
      rfl)
  have hrV : ∀ {A : Sheaf (etaleTopology (schemeStack T').toSchPseudofunctor) CommRingCat.{u + 1}}
      {A' : Sheaf (etaleTopology (schemeStack T).toSchPseudofunctor) CommRingCat.{u + 1}}
      (a : (Sheaf.ringedInverseImage geom).obj A ⟶ A')
      {V0 V : AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor} (k : V0 ⟶ V)
      {U : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor}
      (p : (geom.L.obj ((presheafToSheaf (etaleTopology (schemeStack T').toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj V0))).obj.obj (op U)) (x : A.obj.obj (op V)),
      cotangentPulledBackRingSections geom a
        (((geom.L.map ((presheafToSheaf (etaleTopology (schemeStack T').toSchPseudofunctor)
          (Type (u + 1))).map (yoneda.map k))).hom.app (op U)) p) x =
        cotangentPulledBackRingSections geom a p ((A.obj.map k.op).hom x) := by
    intro A A' a V0 V k U p x
    have e1 := (cotangentPulledBackRingSections_exists geom a
      (((geom.L.map ((presheafToSheaf (etaleTopology (schemeStack T').toSchPseudofunctor)
        (Type (u + 1))).map (yoneda.map k))).hom.app (op U)) p)).choose_spec x
    have e0 := (cotangentPulledBackRingSections_exists geom a p).choose_spec
      ((A.obj.map k.op).hom x)
    have ht : (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv _ _ a).hom.app
          (op V0)) ((A.obj.map k.op).hom x) =
        ((geom.R.obj ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
            (forget CommRingCat.{u + 1})).obj A')).obj.map k.op)
          ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv _ _ a).hom.app
            (op V)) x) :=
      NatTrans.naturality_apply _ k.op x
    have step : evaluateDirectImageSection geom
          (((geom.L.map ((presheafToSheaf (etaleTopology (schemeStack T').toSchPseudofunctor)
            (Type (u + 1))).map (yoneda.map k))).hom.app (op U)) p)
          ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv _ _ a).hom.app
            (op V)) x) =
        evaluateDirectImageSection geom p
          ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv _ _ a).hom.app
            (op V0)) ((A.obj.map k.op).hom x)) := by
      have hyon : ∀ y : (geom.R.obj
            ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
              (forget CommRingCat.{u + 1})).obj A')).obj.obj (op V),
          yonedaEquiv.symm (((geom.R.obj
              ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
                (forget CommRingCat.{u + 1})).obj A')).obj.map k.op) y) =
            yoneda.map k ≫ yonedaEquiv.symm y := by
        intro y
        have h := yonedaEquiv_naturality (yonedaEquiv.symm y) k
        simp at h
        have h2 := congrArg yonedaEquiv.symm h
        simp at h2
        exact h2
      letI : @BraidedCategory (Sheaf (etaleTopology (schemeStack T).toSchPseudofunctor) (Type (u + 1))) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
      have hτ : ∀ y : (geom.R.obj
            ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
              (forget CommRingCat.{u + 1})).obj A')).obj.obj (op V),
          (geom.adj.homEquiv _ ((Sheaf.sheafCommRingEquivCommRingObj (etaleTopology (schemeStack T).toSchPseudofunctor)).functor.obj A').X).symm
              (((sheafificationAdjunction (etaleTopology (schemeStack T').toSchPseudofunctor)
                (Type (u + 1))).homEquiv _ (geom.R.obj ((Sheaf.sheafCommRingEquivCommRingObj (etaleTopology (schemeStack T).toSchPseudofunctor)).functor.obj A').X)).symm
                (yonedaEquiv.symm (((geom.R.obj
                  ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
                    (forget CommRingCat.{u + 1})).obj A')).obj.map k.op) y))) =
            geom.L.map ((presheafToSheaf (etaleTopology (schemeStack T').toSchPseudofunctor)
                (Type (u + 1))).map (yoneda.map k)) ≫
              (geom.adj.homEquiv _ ((Sheaf.sheafCommRingEquivCommRingObj (etaleTopology (schemeStack T).toSchPseudofunctor)).functor.obj A').X).symm
                (((sheafificationAdjunction (etaleTopology (schemeStack T').toSchPseudofunctor)
                  (Type (u + 1))).homEquiv _ (geom.R.obj ((Sheaf.sheafCommRingEquivCommRingObj (etaleTopology (schemeStack T).toSchPseudofunctor)).functor.obj A').X)).symm (yonedaEquiv.symm y)) := by
        intro y
        apply (geom.adj.homEquiv _ _).injective
        simp only [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_left]
        apply ((sheafificationAdjunction (etaleTopology (schemeStack T').toSchPseudofunctor)
          (Type (u + 1))).homEquiv _ _).injective
        simp only [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_left]
        exact hyon y
      have step1 : evaluateDirectImageSection geom
              (((geom.L.map ((presheafToSheaf (etaleTopology (schemeStack T').toSchPseudofunctor)
                (Type (u + 1))).map (yoneda.map k))).hom.app (op U)) p)
              ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv _ _ a).hom.app
                (op V)) x) =
            ((geom.L.map ((presheafToSheaf (etaleTopology (schemeStack T').toSchPseudofunctor)
                  (Type (u + 1))).map (yoneda.map k)) ≫
                (geom.adj.homEquiv _ _).symm
                  (((sheafificationAdjunction (etaleTopology (schemeStack T').toSchPseudofunctor)
                    (Type (u + 1))).homEquiv _ _).symm
                    (yonedaEquiv.symm
                      ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv _ _ a).hom.app
                        (op V)) x)))).hom.app (op U)) p := by
        simp [evaluateDirectImageSection]
      rw [step1]
      have hstep2 : ((geom.L.map ((presheafToSheaf (etaleTopology (schemeStack T').toSchPseudofunctor)
                  (Type (u + 1))).map (yoneda.map k)) ≫
                (geom.adj.homEquiv _ ((Sheaf.sheafCommRingEquivCommRingObj (etaleTopology (schemeStack T).toSchPseudofunctor)).functor.obj A').X).symm
                  (((sheafificationAdjunction (etaleTopology (schemeStack T').toSchPseudofunctor)
                    (Type (u + 1))).homEquiv _ (geom.R.obj ((Sheaf.sheafCommRingEquivCommRingObj (etaleTopology (schemeStack T).toSchPseudofunctor)).functor.obj A').X)).symm
                    (yonedaEquiv.symm
                      ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv _ _ a).hom.app
                        (op V)) x)))).hom.app (op U)) p =
          (((geom.adj.homEquiv _ ((Sheaf.sheafCommRingEquivCommRingObj (etaleTopology (schemeStack T).toSchPseudofunctor)).functor.obj A').X).symm
                (((sheafificationAdjunction (etaleTopology (schemeStack T').toSchPseudofunctor)
                  (Type (u + 1))).homEquiv _ (geom.R.obj ((Sheaf.sheafCommRingEquivCommRingObj (etaleTopology (schemeStack T).toSchPseudofunctor)).functor.obj A').X)).symm
                  (yonedaEquiv.symm (((geom.R.obj
                    ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
                      (forget CommRingCat.{u + 1})).obj A')).obj.map k.op)
                    ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv _ _ a).hom.app
                      (op V)) x))))).hom.app (op U)) p := by
        rw [hτ (y := ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv _ _ a).hom.app
                      (op V)) x))]
      exact hstep2.trans (by rw [ht]; rfl)
    exact e1.trans (step.trans e0.symm)
  have hrU : ∀ {A : Sheaf (etaleTopology (schemeStack T').toSchPseudofunctor) CommRingCat.{u + 1}}
      {A' : Sheaf (etaleTopology (schemeStack T).toSchPseudofunctor) CommRingCat.{u + 1}}
      (a : (Sheaf.ringedInverseImage geom).obj A ⟶ A')
      {V : AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor}
      {W W' : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor} (h : W' ⟶ W)
      (p : (geom.L.obj ((presheafToSheaf (etaleTopology (schemeStack T').toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W)) (x : A.obj.obj (op V)),
      cotangentPulledBackRingSections geom a
        (((geom.L.obj ((presheafToSheaf (etaleTopology (schemeStack T').toSchPseudofunctor)
          (Type (u + 1))).obj (yoneda.obj V))).obj.map h.op) p) x =
        ((A'.obj.map h.op).hom) (cotangentPulledBackRingSections geom a p x) := by
    intro A A' a V W W' h p x
    have e1 := (cotangentPulledBackRingSections_exists geom a
      (((geom.L.obj ((presheafToSheaf (etaleTopology (schemeStack T').toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj V))).obj.map h.op) p)).choose_spec x
    have e2 := (cotangentPulledBackRingSections_exists geom a p).choose_spec x
    have step : evaluateDirectImageSection geom
            (((geom.L.obj ((presheafToSheaf (etaleTopology (schemeStack T').toSchPseudofunctor)
              (Type (u + 1))).obj (yoneda.obj V))).obj.map h.op) p)
            (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv _ _ a).hom.app
              (op V) x) =
          ((A'.obj.map h.op).hom) (evaluateDirectImageSection geom p
            (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction geom).homEquiv _ _ a).hom.app
              (op V) x)) := by
      simp only [evaluateDirectImageSection, NatTrans.naturality_apply]
      rfl
    exact e1.trans (step.trans (congrArg ((A'.obj.map h.op).hom) e2.symm))
  have mkPair : ∀ {A : T.Etale} {B : T'.Etale} (c : A.left ⟶ B.left),
      c ≫ B.hom = A.hom ≫ i →
      ∃ p : (geom.L.obj ((presheafToSheaf (etaleTopology (schemeStack T').toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj (((schemeEtaleComparisonFunctor T').obj B).object)))).obj.obj
          (op (((schemeEtaleComparisonFunctor T).obj A).object)),
        ((ηiso (((schemeEtaleComparisonFunctor T').obj B).object)).hom.hom.app
          (op (((schemeEtaleComparisonFunctor T).obj A).object)) p).1 =
          AlgSpace.ofScheme.map c := by
    intro A B c hc
    have hsub : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (schemeStack T').toSchPseudofunctor.obj ⟨C⟩),
        Subsingleton (M ⟶ N) :=
      fun _ M N => inferInstanceAs
        (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
    set Adm := ((schemeEtaleComparisonFunctor T).obj A).object with hAdm
    set Bdm := ((schemeEtaleComparisonFunctor T').obj B).object with hBdm
    have hvA : Adm.v = HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map A.hom).hom := by
      show ((schemeEtaleComparisonFunctor T).obj A).object.v =
        HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map A.hom).hom
      dsimp only [schemeEtaleComparisonFunctor]
      rfl
    have hvB : Bdm.v = HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map B.hom).hom := by
      show ((schemeEtaleComparisonFunctor T').obj B).object.v =
        HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map B.hom).hom
      dsimp only [schemeEtaleComparisonFunctor]
      rfl
    have hgs : gs = HodgeAtoms.Stack.ofPresheafHom (yoneda.map i) := rfl
    have hVA : Adm.V = AlgSpace.ofScheme.obj A.left := by
      show ((schemeEtaleComparisonFunctor T).obj A).object.V = AlgSpace.ofScheme.obj A.left
      exact schemeEtaleComparisonFunctor_obj_V T A
    have hVB : Bdm.V = AlgSpace.ofScheme.obj B.left := by
      show ((schemeEtaleComparisonFunctor T').obj B).object.V = AlgSpace.ofScheme.obj B.left
      exact schemeEtaleComparisonFunctor_obj_V T' B
    refine ⟨(ηiso Bdm).inv.hom.app (op Adm) ⟨AlgSpace.ofScheme.map c, ?_⟩, ?_⟩
    · simp only [hvA, hvB, hgs, hVA, hVB]
      exact Pseudofunctor.StrongTrans.isoMk
        (fun a => Cat.Hom.isoMk (NatIso.ofComponents
          fun (x : ULift (Discrete ((yoneda.obj A.left).obj (op a.as.unop)))) => eqToIso
            (congrArg (fun y => ULift.up (Discrete.mk y))
              (show (x.down.as ≫ c) ≫ B.hom = (x.down.as ≫ A.hom) ≫ i from
                (Category.assoc _ _ _).trans
                  ((congrArg (x.down.as ≫ ·) hc).trans (Category.assoc _ _ _).symm)))))
        (fun {a b} u => by
          ext x
          exact (hsub b.as _ _).elim _ _)
    · exact congrArg Sigma.fst ((⟨(ηiso ((schemeEtaleComparisonFunctor T').obj B).object).hom.hom,
          (ηiso ((schemeEtaleComparisonFunctor T').obj B).object).inv.hom,
          congrArg (fun f => f.hom) (ηiso ((schemeEtaleComparisonFunctor T').obj B).object).hom_inv_id,
          congrArg (fun f => f.hom) (ηiso ((schemeEtaleComparisonFunctor T').obj B).object).inv_hom_id⟩ :
          _ ≅ _).inv_hom_id_app_apply _ _)
  have haffineTop : ∀ {A B : Scheme.{u}} (hA : IsAffine A) (hB : IsAffine B)
      {a : A ⟶ T} {b : B ⟶ T'} {c : A ⟶ B}, IsPullback c a b i →
      Function.Surjective (c.appTop.hom) ∧
        ∀ x z : Γ(B, ⊤), c.appTop.hom x = 0 → c.appTop.hom z = 0 → x * z = 0 := by
    intro A B hA hB a b c hc
    haveI : IsAffine B := hB
    haveI : IsClosedImmersion c := by
      have h2 : IsClosedImmersion (hc.isoPullback.hom ≫ pullback.fst b i) := inferInstance
      rwa [hc.isoPullback_hom_fst] at h2
    refine ⟨(IsClosedImmersion.isAffine_surjective_of_isAffine c).2, ?_⟩
    intro x z hx hz
    have hker : c.ker = i.ker.comap b :=
      AlgebraicGeometry.Scheme.IdealSheafData.ker_eq_comap_of_isPullback i hc
    have hsqc : c.ker ^ 2 = 0 := by
      rw [hker, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, hsq]
      simp
    have hxmem : x ∈ c.ker.sections ⊤ :=
      (AlgebraicGeometry.Scheme.Hom.mem_ker_sections_iff c).2 hx
    have hzmem : z ∈ c.ker.sections ⊤ :=
      (AlgebraicGeometry.Scheme.Hom.mem_ker_sections_iff c).2 hz
    have hmem : x * z ∈ (c.ker * c.ker).sections ⊤ :=
      AlgebraicGeometry.Scheme.IdealSheafData.mul_mem_sections_mul hxmem hzmem
    rw [← pow_two, hsqc] at hmem
    simpa using hmem
  have hcoverAff := squareZeroEtaleQuotient_coverAff_shared i hci hsq
  have htrans : ∀ {A B : Scheme.{u}} (c : A ⟶ B) (t : globalFunctions (yoneda.obj B)),
      representedGlobalSectionsEvaluation A (globalFunctionsMap (yoneda.map c) t) =
        c.appTop.hom (representedGlobalSectionsEvaluation B t) := by
    intro A B c t
    have hs := t.2 (j := Functor.elementsMk (yoneda.obj B) (op B) (𝟙 B))
      (j' := Functor.elementsMk (yoneda.obj B) (op A) c)
      { hom := c.op, map_val := by simp }
    rw [representedGlobalSectionsEvaluation_apply, representedGlobalSectionsEvaluation_apply,
      globalFunctionsMap_apply_val]
    have hmap : (NatTrans.mapElements (yoneda.map c)).obj
        (Functor.elementsMk (yoneda.obj A) (op A) (𝟙 A)) =
        Functor.elementsMk (yoneda.obj B) (op A) c := by
      show (⟨(yoneda.map c).app (op A) (𝟙 A)⟩ : (yoneda.obj B).Elements) =
        Functor.elementsMk (yoneda.obj B) (op A) c
      simp
    have h2 : t.val ((NatTrans.mapElements (yoneda.map c)).obj
          (Functor.elementsMk (yoneda.obj A) (op A) (𝟙 A))) =
        t.val (Functor.elementsMk (yoneda.obj B) (op A) c) := by
      congr 1
    rw [h2]
    exact hs.symm
  apply ringedInverseImage_isLocallySurjective_of_pulledBackSections geom φ
  intro U y
  obtain ⟨S, hS, hSprop⟩ := hcoverAff U
  refine ⟨S, hS, ?_⟩
  intro W' f hf
  obtain ⟨A, hA, B, hB, c, hc, g, h, hfg⟩ := hSprop f hf
  have hshT : Presheaf.IsSheaf (etaleTopology (schemeStack T).toSchPseudofunctor)
      (structurePresheaf (schemeStack T).toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
      (structurePresheaf_isSheaf (schemeStack T))
  set yA := ((structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.map g.op).hom y with hyAdef
  set sA := ((CategoryTheory.isoSheafify (etaleTopology (schemeStack T).toSchPseudofunctor) hshT).inv.app (op ((schemeEtaleComparisonFunctor T).obj A).object)) yA with hsAdef
  have hyA : ((sheafificationAdjunction (etaleTopology (schemeStack T).toSchPseudofunctor)
        CommRingCat.{u + 1}).unit.app (structurePresheaf (schemeStack T).toSchPseudofunctor)).app
      (op ((schemeEtaleComparisonFunctor T).obj A).object) sA = yA :=
    (CategoryTheory.isoSheafify (etaleTopology (schemeStack T).toSchPseudofunctor) hshT).inv_hom_id_app_apply
      (op ((schemeEtaleComparisonFunctor T).obj A).object) yA
  obtain ⟨xB, hxB⟩ := (haffineTop hA hB hc).1 (representedGlobalSectionsEvaluation A.left sA)
  set sB : globalFunctions (yoneda.obj B.left) :=
    (representedGlobalSectionsEvaluation B.left).symm xB with hsBdef
  have hsBev : representedGlobalSectionsEvaluation B.left sB = xB :=
    Equiv.apply_symm_apply _ _
  have hpre : globalFunctionsMap (yoneda.map c) sB = sA := by
    apply (representedGlobalSectionsEvaluation A.left).injective
    rw [htrans c sB, hsBev, hxB]
  obtain ⟨p, hp⟩ := mkPair c hc.w
  have hp' : ((ηiso ((schemeEtaleComparisonFunctor T').obj B).object).hom.hom.app (op ((schemeEtaleComparisonFunctor T).obj A).object) p).1 = AlgSpace.ofScheme.map c := hp
  have hrp := keyCalc ((schemeEtaleComparisonFunctor T').obj B).object ((schemeEtaleComparisonFunctor T).obj A).object p sB
  rw [hp', TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom] at hrp
  have hrp2 : cotangentPulledBackRingSections geom φ p
      (((sheafificationAdjunction (etaleTopology (schemeStack T').toSchPseudofunctor)
        CommRingCat.{u + 1}).unit.app (structurePresheaf (schemeStack T').toSchPseudofunctor)).app
          (op ((schemeEtaleComparisonFunctor T').obj B).object) sB) = yA :=
    hrp.trans ((congrArg (fun x => ((sheafificationAdjunction
      (etaleTopology (schemeStack T).toSchPseudofunctor) CommRingCat.{u + 1}).unit.app
        (structurePresheaf (schemeStack T).toSchPseudofunctor)).app (op ((schemeEtaleComparisonFunctor T).obj A).object) x) hpre).trans hyA)
  refine ⟨((schemeEtaleComparisonFunctor T').obj B).object, ((geom.L.obj ((presheafToSheaf (etaleTopology (schemeStack T').toSchPseudofunctor)
      (Type (u + 1))).obj (yoneda.obj ((schemeEtaleComparisonFunctor T').obj B).object))).obj.map h.op) p,
    ((sheafificationAdjunction (etaleTopology (schemeStack T').toSchPseudofunctor)
      CommRingCat.{u + 1}).unit.app (structurePresheaf (schemeStack T').toSchPseudofunctor)).app
        (op ((schemeEtaleComparisonFunctor T').obj B).object) sB, ?_⟩
  exact (hrU φ h p _).trans (by rw [hrp2, hyAdef, hfg]; simp [Functor.map_comp])


section RingedIsoHelpers

universe w




end RingedIsoHelpers









section

universe w




end

section




end




section DerivedDifference




end DerivedDifference

section TopDegreePullback

universe w






end TopDegreePullback





section DmDiagonal







end DmDiagonal

section BaseChangedLiftingProblem
















end BaseChangedLiftingProblem

end HodgeAtoms.Stack
