module

public meta import HodgeAtoms.Blueprint.Attr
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

/-- The étale object of `h_Y` attached to an open `V` of `P`, via `V ⊆ P → Y`. -/
abbrev openEtaleObj (V : P.Opens) :
    AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor :=
  schemeEtaleObj Y (V.ι ≫ π)

/-- The inclusion morphism in the small étale category of `Y` attached to an inclusion
of opens of `P`. -/
noncomputable def openEtaleInclEtale {V V' : P.Opens} (h : V ≤ V') :
    Scheme.Etale.mk (V.ι ≫ π) ⟶ Scheme.Etale.mk (V'.ι ≫ π) :=
  CategoryTheory.Functor.preimage (Scheme.Etale.forget Y)
    (Over.homMk (P.homOfLE h) (by
      show P.homOfLE h ≫ (V'.ι ≫ π) = V.ι ≫ π
      rw [← Category.assoc, Scheme.homOfLE_ι]))

/-- The inclusion morphism of étale objects attached to an inclusion of opens of `P`. -/
abbrev openEtaleIncl {V V' : P.Opens} (h : V ≤ V') :
    openEtaleObj π V ⟶ openEtaleObj π V' :=
  (CategoryTheory.inducedFunctor
    (fun A : SchemeChartEtaleObjectData (schemeStack Y).toSchPseudofunctor => A.object)).map
    ((schemeEtaleComparisonFunctor Y).map (openEtaleInclEtale π h))

theorem openEtaleIncl_φ {V V' : P.Opens} (h : V ≤ V') :
    EtaleSiteHom.φ (openEtaleIncl π h) = Spaces.AlgSpace.ofScheme.map (P.homOfLE h) := by
  rw [schemeEtaleComparisonFunctor_map_φ]
  congr 1
  have key : (Scheme.Etale.forget Y).map (openEtaleInclEtale π h) =
      Over.homMk (P.homOfLE h) (by
        show P.homOfLE h ≫ (V'.ι ≫ π) = V.ι ≫ π
        rw [← Category.assoc, Scheme.homOfLE_ι]) :=
    CategoryTheory.Functor.map_preimage _ _
  exact congrArg (fun g => g.left) key

theorem openEtaleObj_isAffineEtaleObject {V : P.Opens} (hV : IsAffineOpen V) :
    IsAffineEtaleObject (openEtaleObj π V) := by
  refine (isAffineEtaleObject_iff _).mpr ⟨V.toScheme, hV, ⟨Iso.refl _⟩⟩

theorem openEtaleIncl_mono {V V' : P.Opens} (h : V ≤ V') : Mono (openEtaleIncl π h) := by
  haveI : Mono (P.homOfLE h) := by infer_instance
  haveI : Mono (yoneda.map (P.homOfLE h)) := by infer_instance
  have hmono : Mono (Spaces.AlgSpace.ofScheme.map (P.homOfLE h)) := by
    constructor
    intro Z a b hab
    have h2 : Spaces.AlgSpace.toPresheaf.map a ≫ yoneda.map (P.homOfLE h) =
        Spaces.AlgSpace.toPresheaf.map b ≫ yoneda.map (P.homOfLE h) := by
      have h3 := congrArg Spaces.AlgSpace.toPresheaf.map hab
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h3
      exact h3
    have h4 : Spaces.AlgSpace.toPresheaf.map a = Spaces.AlgSpace.toPresheaf.map b :=
      (cancel_mono (yoneda.map (P.homOfLE h))).mp h2
    exact (ObjectProperty.fullyFaithfulι _).map_injective h4
  constructor
  intro Z a b hab
  have hφ : a.φ ≫ (openEtaleIncl π h).φ = b.φ ≫ (openEtaleIncl π h).φ :=
    congrArg EtaleSiteHom.φ hab
  rw [openEtaleIncl_φ] at hφ
  haveI := hmono
  have hφab : a.φ = b.φ := (cancel_mono (Spaces.AlgSpace.ofScheme.map (P.homOfLE h))).mp hφ
  have hsub : ∀ {U : Scheme.{u}} {C : Scheme.{u}ᵒᵖ}
      (M N : (schemeStack U).toSchPseudofunctor.obj ⟨C⟩), Subsingleton (M ⟶ N) := by
    intro U C M N
    exact inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  refine EtaleSiteHom.ext_α hφab (fun T x => ?_)
  have happ : (a.φ).hom.app T x = (b.φ).hom.app T x := congrArg (fun φ => φ.hom.app T x) hφab
  have hobj : ((openEtaleObj π V).v.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((a.φ).hom.app T x))) =
      ((openEtaleObj π V).v.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((b.φ).hom.app T x))) := by
    rw [happ]
  have h38 : (a.α T x).hom ≫ eqToHom hobj = (b.α T x).hom := (hsub _ _).elim _ _
  exact (CategoryTheory.comp_eqToHom_heq (a.α T x).hom hobj).symm.trans (heq_of_eq h38)

/-- Mayer--Vietoris vanishing step over two opens of `P`, in the small étale site of `h_Y`. -/
theorem openEtale_subsingleton_sup {V₁ V₂ : P.Opens} (n : ℕ)
    (F : Sheaf (etaleTopology (schemeStack Y).toSchPseudofunctor) AddCommGrpCat.{u + 1})
    (h₁ : Subsingleton (F.H' n (openEtaleObj π (V₁ ⊓ V₂))))
    (h₂ : Subsingleton (F.H' (n + 1) (openEtaleObj π V₁)))
    (h₃ : Subsingleton (F.H' (n + 1) (openEtaleObj π V₂))) :
    Subsingleton (F.H' (n + 1) (openEtaleObj π (V₁ ⊔ V₂))) := by
  have hsub : ∀ {U : Scheme.{u}} {C : Scheme.{u}ᵒᵖ}
      (M N : (schemeStack U).toSchPseudofunctor.obj ⟨C⟩), Subsingleton (M ⟶ N) := by
    intro U C M N
    exact inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  haveI : Mono (openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂)) := openEtaleIncl_mono π _
  haveI : Mono (openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂)) := openEtaleIncl_mono π _
  -- commutation of the square
  have hφcomm : (openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫
        openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).φ =
      (openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂) ≫
        openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).φ := by
    apply (ObjectProperty.fullyFaithfulι _).map_injective
    show (openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).φ.hom ≫
        (openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).φ.hom =
      (openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂)).φ.hom ≫
        (openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).φ.hom
    rw [openEtaleIncl_φ, openEtaleIncl_φ, openEtaleIncl_φ, openEtaleIncl_φ,
      Spaces.AlgSpace.ofScheme_map_hom, Spaces.AlgSpace.ofScheme_map_hom,
      Spaces.AlgSpace.ofScheme_map_hom, Spaces.AlgSpace.ofScheme_map_hom]
    have hsch : P.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫
          P.homOfLE (le_sup_left : V₁ ≤ V₁ ⊔ V₂) =
        P.homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂) ≫
          P.homOfLE (le_sup_right : V₂ ≤ V₁ ⊔ V₂) := by
      rw [← cancel_mono (V₁ ⊔ V₂).ι]
      simp only [Category.assoc, Scheme.homOfLE_ι]
    calc yoneda.map (P.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁)) ≫
          yoneda.map (P.homOfLE (le_sup_left : V₁ ≤ V₁ ⊔ V₂))
        = yoneda.map (P.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫
            P.homOfLE (le_sup_left : V₁ ≤ V₁ ⊔ V₂)) :=
          (CategoryTheory.Functor.map_comp yoneda _ _).symm
      _ = yoneda.map (P.homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂) ≫
            P.homOfLE (le_sup_right : V₂ ≤ V₁ ⊔ V₂)) := by rw [hsch]
      _ = yoneda.map (P.homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂)) ≫
            yoneda.map (P.homOfLE (le_sup_right : V₂ ≤ V₁ ⊔ V₂)) :=
          CategoryTheory.Functor.map_comp yoneda _ _
  have hcomm : openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫
        openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂) =
      openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂) ≫
        openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂) := by
    refine EtaleSiteHom.ext_α hφcomm (fun T x => ?_)
    have happ : ((openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫
          openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).φ).hom.app T x =
        ((openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂) ≫
          openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).φ).hom.app T x :=
      congrArg (fun φ => φ.hom.app T x) hφcomm
    have hobj : ((openEtaleObj π (V₁ ⊔ V₂)).v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk
            (((openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫
              openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).φ).hom.app T x))) =
        ((openEtaleObj π (V₁ ⊔ V₂)).v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk
            (((openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂) ≫
              openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).φ).hom.app T x))) := by
      rw [happ]
    have h38 : ((openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫
          openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).α T x).hom ≫ eqToHom hobj =
        ((openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂) ≫
          openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).α T x).hom :=
      (hsub _ _).elim _ _
    exact (CategoryTheory.comp_eqToHom_heq _ hobj).symm.trans (heq_of_eq h38)
  -- the square
  let sq : Square (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) :=
    { X₁ := openEtaleObj π (V₁ ⊓ V₂)
      X₂ := openEtaleObj π V₁
      X₃ := openEtaleObj π V₂
      X₄ := openEtaleObj π (V₁ ⊔ V₂)
      f₁₂ := openEtaleIncl π inf_le_left
      f₁₃ := openEtaleIncl π inf_le_right
      f₂₄ := openEtaleIncl π le_sup_left
      f₃₄ := openEtaleIncl π le_sup_right
      fac := hcomm }
  have hsq12 : sq.f₁₂ = openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁) := rfl
  have hsq13 : sq.f₁₃ = openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂) := rfl
  have hsq24 : sq.f₂₄ = openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂) := rfl
  have hsq34 : sq.f₃₄ = openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂) := rfl
  -- presheaf pullback
  have hpbSch := AlgebraicGeometry.isPullback_opens_inf_le
    (X := P) (U := V₁) (V := V₂) (W := V₁ ⊔ V₂) le_sup_left le_sup_right
  have hpbPre := hpbSch.map yoneda
  -- compatibility of a cone
  have hcompat : ∀ s : PullbackCone sq.f₂₄ sq.f₃₄,
      s.fst.φ.hom ≫ yoneda.map (P.homOfLE (le_sup_left : V₁ ≤ V₁ ⊔ V₂)) =
        s.snd.φ.hom ≫ yoneda.map (P.homOfLE (le_sup_right : V₂ ≤ V₁ ⊔ V₂)) := by
    intro s
    have h := congrArg EtaleSiteHom.φ s.condition
    change (s.fst.φ ≫ (openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).φ) =
      (s.snd.φ ≫ (openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).φ) at h
    simp only [EtaleSiteHom.comp_φ, openEtaleIncl_φ, Spaces.AlgSpace.ofScheme_map_hom] at h
    have h2 := congrArg (fun φ => φ.hom) h
    exact h2
  -- the lift
  let liftHom : ∀ s : PullbackCone sq.f₂₄ sq.f₃₄, s.pt ⟶ sq.X₁ := fun s =>
    EtaleSiteHom.ofComponents
      (⟨hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)⟩ :
        s.pt.V ⟶ (openEtaleObj π (V₁ ⊓ V₂)).V)
      (fun T x =>
        s.fst.α T x ≪≫ eqToIso (by
          have h := congrFun (congrArg (fun η => η.app T)
            (hpbPre.lift_fst s.fst.φ.hom s.snd.φ.hom (hcompat s))) x
          show ULift.up (Discrete.mk ((s.fst.φ).hom.app T x ≫ (V₁.ι ≫ π))) =
            ULift.up (Discrete.mk ((hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫
              ((V₁ ⊓ V₂).ι ≫ π)))
          have h1 : (s.fst.φ).hom.app T x ≫ V₁.ι =
              (hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫ (V₁ ⊓ V₂).ι := by
            change (hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫
                P.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁) = (s.fst.φ).hom.app T x at h
            calc (s.fst.φ).hom.app T x ≫ V₁.ι
                = ((hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫
                    P.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁)) ≫ V₁.ι :=
                  congrArg (· ≫ V₁.ι) h.symm
              _ = (hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫
                    (P.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫ V₁.ι) :=
                  Category.assoc _ _ _
              _ = (hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫
                    (V₁ ⊓ V₂).ι := by
                    rw [Scheme.homOfLE_ι]
          exact congrArg (fun y => ULift.up (Discrete.mk y)) (by
            calc (s.fst.φ).hom.app T x ≫ (V₁.ι ≫ π)
                = ((s.fst.φ).hom.app T x ≫ V₁.ι) ≫ π := (Category.assoc _ _ _).symm
              _ = ((hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫
                    (V₁ ⊓ V₂).ι) ≫ π := congrArg (· ≫ π) h1
              _ = (hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫
                    ((V₁ ⊓ V₂).ι ≫ π) := Category.assoc _ _ _)))
      (fun _ _ => (hsub _ _).elim _ _)
  have hφlift : ∀ s : PullbackCone sq.f₂₄ sq.f₃₄, (liftHom s).φ =
      ⟨hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)⟩ := fun s => rfl
  have hpb : sq.IsPullback := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm (fun s => liftHom s) ?_ ?_ ?_)
    · -- fac_left
      intro s
      have hφ1 : (liftHom s ≫ sq.f₁₂).φ = s.fst.φ := by
        rw [hsq12, EtaleSiteHom.comp_φ, hφlift s]
        apply (ObjectProperty.fullyFaithfulι _).map_injective
        simp only [CategoryTheory.Functor.map_comp, ObjectProperty.ι_map, openEtaleIncl_φ,
          Spaces.AlgSpace.ofScheme_map_hom]
        exact hpbPre.lift_fst s.fst.φ.hom s.snd.φ.hom (hcompat s)
      refine EtaleSiteHom.ext_α hφ1 (fun T x => ?_)
      · -- α equality by subsingleton + transport
        have happ : ((liftHom s ≫ sq.f₁₂).φ).hom.app T x = (s.fst.φ).hom.app T x :=
          congrArg (fun φ => φ.hom.app T x) hφ1
        have hobj : ((openEtaleObj π V₁).v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk (((liftHom s ≫ sq.f₁₂).φ).hom.app T x))) =
            ((openEtaleObj π V₁).v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((s.fst.φ).hom.app T x))) := by
          rw [happ]
        have h38 : ((liftHom s ≫ sq.f₁₂).α T x).hom ≫ eqToHom hobj = (s.fst.α T x).hom :=
          (hsub _ _).elim _ _
        exact (CategoryTheory.comp_eqToHom_heq _ hobj).symm.trans (heq_of_eq h38)
    · -- fac_right, symmetric
      intro s
      have hφ1 : (liftHom s ≫ sq.f₁₃).φ = s.snd.φ := by
        rw [hsq13, EtaleSiteHom.comp_φ, hφlift s]
        apply (ObjectProperty.fullyFaithfulι _).map_injective
        simp only [CategoryTheory.Functor.map_comp, ObjectProperty.ι_map, openEtaleIncl_φ,
          Spaces.AlgSpace.ofScheme_map_hom]
        exact hpbPre.lift_snd s.fst.φ.hom s.snd.φ.hom (hcompat s)
      refine EtaleSiteHom.ext_α hφ1 (fun T x => ?_)
      · have happ : ((liftHom s ≫ sq.f₁₃).φ).hom.app T x = (s.snd.φ).hom.app T x :=
          congrArg (fun φ => φ.hom.app T x) hφ1
        have hobj : ((openEtaleObj π V₂).v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk (((liftHom s ≫ sq.f₁₃).φ).hom.app T x))) =
            ((openEtaleObj π V₂).v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((s.snd.φ).hom.app T x))) := by
          rw [happ]
        have h38 : ((liftHom s ≫ sq.f₁₃).α T x).hom ≫ eqToHom hobj = (s.snd.α T x).hom :=
          (hsub _ _).elim _ _
        exact (CategoryTheory.comp_eqToHom_heq _ hobj).symm.trans (heq_of_eq h38)
    · -- uniq
      intro s g hg1 hg2
      have hgφ1 : g.φ.hom ≫ yoneda.map (P.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁)) =
          s.fst.φ.hom := by
        have h := congrArg EtaleSiteHom.φ hg1
        change (g.φ ≫ (openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).φ) = s.fst.φ at h
        simp only [EtaleSiteHom.comp_φ, openEtaleIncl_φ, Spaces.AlgSpace.ofScheme_map_hom] at h
        exact congrArg (fun φ => φ.hom) h
      have hgφ2 : g.φ.hom ≫ yoneda.map (P.homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂)) =
          s.snd.φ.hom := by
        have h := congrArg EtaleSiteHom.φ hg2
        change (g.φ ≫ (openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂)).φ) = s.snd.φ at h
        simp only [EtaleSiteHom.comp_φ, openEtaleIncl_φ, Spaces.AlgSpace.ofScheme_map_hom] at h
        exact congrArg (fun φ => φ.hom) h
      have hφg : g.φ = (liftHom s).φ := by
        rw [hφlift s]
        apply (ObjectProperty.fullyFaithfulι _).map_injective
        simp only [ObjectProperty.ι_map]
        exact hpbPre.hom_ext
          (hgφ1.trans (hpbPre.lift_fst s.fst.φ.hom s.snd.φ.hom (hcompat s)).symm)
          (hgφ2.trans (hpbPre.lift_snd s.fst.φ.hom s.snd.φ.hom (hcompat s)).symm)
      refine EtaleSiteHom.ext_α hφg (fun T x => ?_)
      have happ : (g.φ).hom.app T x = ((liftHom s).φ).hom.app T x :=
        congrArg (fun φ => φ.hom.app T x) hφg
      have hobj : ((openEtaleObj π (V₁ ⊓ V₂)).v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((g.φ).hom.app T x))) =
          ((openEtaleObj π (V₁ ⊓ V₂)).v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (((liftHom s).φ).hom.app T x))) := by
        rw [happ]
      have h38 : (g.α T x).hom ≫ eqToHom hobj = ((liftHom s).α T x).hom := (hsub _ _).elim _ _
      exact (CategoryTheory.comp_eqToHom_heq _ hobj).symm.trans (heq_of_eq h38)
  -- covering sieve
  have hcov : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈
      etaleTopology (schemeStack Y).toSchPseudofunctor sq.X₄ := by
    refine Precoverage.generate_mem_toGrothendieck (J := etalePrecoverage _) (R :=
      Presieve.ofArrows (Y := pairFunction sq.X₂ sq.X₃)
        (fun k : WalkingPair => WalkingPair.casesOn k sq.f₂₄ sq.f₃₄)) ?_
    constructor
    · intro W f hf
      obtain ⟨k, hkobj, hk⟩ := Presieve.ofArrows_surj _ _ hf
      cases k with
      | left =>
        subst hkobj
        simp only [eqToHom_refl, Category.id_comp] at hk
        subst hk
        show IsEtaleSpaceHom (openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).φ
        rw [openEtaleIncl_φ]
        refine isEtaleSpaceHom_of_presheafEtale _ ?_
        rw [Spaces.AlgSpace.ofScheme_map_hom]
        exact MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance
      | right =>
        subst hkobj
        simp only [eqToHom_refl, Category.id_comp] at hk
        subst hk
        show IsEtaleSpaceHom (openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).φ
        rw [openEtaleIncl_φ]
        refine isEtaleSpaceHom_of_presheafEtale _ ?_
        rw [Spaces.AlgSpace.ofScheme_map_hom]
        exact MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance
    · intro x
      obtain ⟨a, rfl⟩ := Points.exists_rep x
      obtain ⟨S₀, hS₀, x₀⟩ := a
      have hSp := hS₀
      obtain ⟨K, hK, ⟨e⟩⟩ := hS₀
      obtain ⟨xk, yk, hxyk⟩ := hK.exists_pair_ne
      haveI : Nontrivial K := ⟨⟨xk, yk, hxyk⟩⟩
      let x₀' : S₀ ⟶ (V₁ ⊔ V₂).toScheme := x₀
      have hsubS : ∀ s t : S₀, s = t := by
        intro s t
        have hb : ∀ p : PrimeSpectrum K, p.asIdeal = ⊥ := by
          intro p
          haveI : IsSimpleOrder (Ideal K) :=
            Ring.isField_iff_isSimpleOrder_ideal.mp hK
          rcases IsSimpleOrder.eq_bot_or_eq_top p.asIdeal with h | h
          · exact h
          · exact absurd h p.isPrime.ne_top
        have h1 : e.hom s = e.hom t :=
          PrimeSpectrum.ext ((hb (e.hom s)).trans (hb (e.hom t)).symm)
        have h2 := congrArg (⇑e.inv) h1
        simpa using h2
      obtain ⟨ptK⟩ : Nonempty ↥(Spec K) := inferInstance
      obtain ⟨s0⟩ : Nonempty S₀ := ⟨e.inv ptK⟩
      have hmem : (x₀' s0).1 ∈ V₁ ∨
          (x₀' s0).1 ∈ V₂ :=
        (x₀' s0).2
      cases hmem with
      | inl hV1 =>
        have hrange : Set.range ⇑(x₀' ≫ (V₁ ⊔ V₂).ι) ⊆ Set.range ⇑V₁.ι := by
          rintro _ ⟨s, rfl⟩
          rw [hsubS s s0]
          exact ⟨⟨(x₀' s0).1, hV1⟩, rfl⟩
        have hfac : IsOpenImmersion.lift V₁.ι (x₀' ≫ (V₁ ⊔ V₂).ι) hrange ≫
            P.homOfLE (le_sup_left : V₁ ≤ V₁ ⊔ V₂) = x₀' := by
          rw [← cancel_mono (V₁ ⊔ V₂).ι, Category.assoc, Scheme.homOfLE_ι,
            IsOpenImmersion.lift_fac]
        refine ⟨openEtaleObj π V₁, sq.f₂₄, Presieve.ofArrows.mk WalkingPair.left,
          Points.mk (@FieldPoint.mk ((openEtaleObj π V₁).V.obj) S₀ hSp
            (AlgebraicGeometry.IsOpenImmersion.lift V₁.ι (x₀' ≫ (V₁ ⊔ V₂).ι) hrange :
              S₀ ⟶ V₁.toScheme)), ?_⟩
        rw [hsq24]
        simp only [openEtaleIncl_φ, Spaces.AlgSpace.ofScheme_map_hom]
        change Points.map (yoneda.map (P.homOfLE (le_sup_left : V₁ ≤ V₁ ⊔ V₂)))
            (Points.mk (⟨S₀, hSp,
              (AlgebraicGeometry.IsOpenImmersion.lift V₁.ι (x₀' ≫ (V₁ ⊔ V₂).ι) hrange :
                S₀ ⟶ V₁.toScheme)⟩ : FieldPoint (yoneda.obj V₁.toScheme))) =
          Points.mk (⟨S₀, hSp, x₀⟩ : FieldPoint (yoneda.obj (V₁ ⊔ V₂).toScheme))
        rw [Points.map_mk]
        simp only [yoneda_map_app]
        congr
      | inr hV2 =>
        have hrange : Set.range ⇑(x₀' ≫ (V₁ ⊔ V₂).ι) ⊆ Set.range ⇑V₂.ι := by
          rintro _ ⟨s, rfl⟩
          rw [hsubS s s0]
          exact ⟨⟨(x₀' s0).1, hV2⟩, rfl⟩
        have hfac : IsOpenImmersion.lift V₂.ι (x₀' ≫ (V₁ ⊔ V₂).ι) hrange ≫
            P.homOfLE (le_sup_right : V₂ ≤ V₁ ⊔ V₂) = x₀' := by
          rw [← cancel_mono (V₁ ⊔ V₂).ι, Category.assoc, Scheme.homOfLE_ι,
            IsOpenImmersion.lift_fac]
        refine ⟨openEtaleObj π V₂, sq.f₃₄, Presieve.ofArrows.mk WalkingPair.right,
          Points.mk (@FieldPoint.mk ((openEtaleObj π V₂).V.obj) S₀ hSp
            (AlgebraicGeometry.IsOpenImmersion.lift V₂.ι (x₀' ≫ (V₁ ⊔ V₂).ι) hrange :
              S₀ ⟶ V₂.toScheme)), ?_⟩
        rw [hsq34]
        simp only [openEtaleIncl_φ, Spaces.AlgSpace.ofScheme_map_hom]
        change Points.map (yoneda.map (P.homOfLE (le_sup_right : V₂ ≤ V₁ ⊔ V₂)))
            (Points.mk (⟨S₀, hSp,
              (AlgebraicGeometry.IsOpenImmersion.lift V₂.ι (x₀' ≫ (V₁ ⊔ V₂).ι) hrange :
                S₀ ⟶ V₂.toScheme)⟩ : FieldPoint (yoneda.obj V₂.toScheme))) =
          Points.mk (⟨S₀, hSp, x₀⟩ : FieldPoint (yoneda.obj (V₁ ⊔ V₂).toScheme))
        rw [Points.map_mk]
        simp only [yoneda_map_app]
        congr
  haveI : Mono sq.f₂₄ := openEtaleIncl_mono π _
  haveI : Mono sq.f₃₄ := openEtaleIncl_mono π _
  exact (GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback sq hpb hcov).subsingleton_H'_X₄
    F n (n + 1) rfl h₁ h₂ h₃

/-- Vanishing with a bound read off a finite family of opens of `P` and bounds over the
finite intersections, by induction on the size of the family via Mayer--Vietoris. -/
theorem openEtale_subsingleton_sup_finset {ι : Type*}
    (F : Sheaf (etaleTopology (schemeStack Y).toSchPseudofunctor) AddCommGrpCat.{u + 1})
    (U : ι → P.Opens) (τ : Finset ι → ℕ) (J : Finset ι) (hJ : J.Nonempty) (d : ℕ)
    (hτ : ∀ s : Finset ι, s ⊆ J → s.Nonempty → ∀ p : ℕ, τ s ≤ p →
      Subsingleton (F.H' p (openEtaleObj π (s.inf U))))
    (hd : ∀ s : Finset ι, s ⊆ J → s.Nonempty → s.card + τ s - 1 ≤ d)
    (p : ℕ) (hp : d ≤ p) :
    Subsingleton (F.H' p (openEtaleObj π (J.sup U))) := by
  classical
  have key : ∀ (n : ℕ) (U : ι → P.Opens) (τ : Finset ι → ℕ) (J : Finset ι) (d : ℕ),
      J.card ≤ n → J.Nonempty →
      (∀ s : Finset ι, s ⊆ J → s.Nonempty → ∀ p : ℕ, τ s ≤ p →
        Subsingleton (F.H' p (openEtaleObj π (s.inf U)))) →
      (∀ s : Finset ι, s ⊆ J → s.Nonempty → s.card + τ s - 1 ≤ d) →
      ∀ p : ℕ, d ≤ p → Subsingleton (F.H' p (openEtaleObj π (J.sup U))) := by
    intro n
    induction n with
    | zero =>
      intro _ _ J _ hcard hJne _ _ _ _
      have hpos := Finset.card_pos.mpr hJne
      exact (show False by omega).elim
    | succ n ih =>
      intro U τ J d hcard hJne hτ hd p hp
      by_cases h1 : J.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        have hτa : τ {a} ≤ p := by
          have h := hd {a} (Finset.Subset.refl _) (Finset.singleton_nonempty a)
          simp at h
          omega
        simpa using hτ {a} (Finset.Subset.refl _) (Finset.singleton_nonempty a) p hτa
      · have hcard2 : 2 ≤ J.card := by
          have hpos := Finset.card_pos.mpr hJne
          omega
        have hJne' := hJne
        obtain ⟨a, haJ⟩ := hJne
        have hd1 : 1 ≤ d := by
          have h := hd J (Finset.Subset.refl _) hJne'
          omega
        obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
        have hsne : (J.erase a).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem haJ]
          omega
        have hscard : (J.erase a).card ≤ n := by
          rw [Finset.card_erase_of_mem haJ]
          omega
        have hJeq : J = insert a (J.erase a) := (Finset.insert_erase haJ).symm
        have hint : Subsingleton
            (F.H' m (openEtaleObj π ((J.erase a).sup fun i => U i ⊓ U a))) := by
          refine ih (fun i => U i ⊓ U a) (fun t => τ (insert a t)) (J.erase a) (d - 1)
            hscard hsne ?_ ?_ m (by omega)
          · intro t ht htne p' hp'
            have hane : insert a t ⊆ J :=
              Finset.insert_subset haJ (ht.trans (Finset.erase_subset a J))
            have hinf : t.inf (fun i => U i ⊓ U a) = (insert a t).inf U := by
              change t.inf (U ⊓ fun _ => U a) = (insert a t).inf U
              rw [Finset.inf_inf, Finset.inf_const htne, Finset.inf_insert, inf_comm]
            rw [hinf]
            exact hτ (insert a t) hane (Finset.insert_nonempty a t) p' hp'
          · intro t ht htne
            have hane : insert a t ⊆ J :=
              Finset.insert_subset haJ (ht.trans (Finset.erase_subset a J))
            have hcard' := hd (insert a t) hane (Finset.insert_nonempty a t)
            have hanot : a ∉ t := fun h => (Finset.mem_erase.mp (ht h)).1 rfl
            rw [Finset.card_insert_of_notMem hanot] at hcard'
            omega
        have hpiece : Subsingleton
            (F.H' (m + 1) (openEtaleObj π ((J.erase a).sup U))) := by
          refine ih U τ (J.erase a) d hscard hsne ?_ ?_ (m + 1) (by omega)
          · intro t ht htne p' hp'
            exact hτ t (ht.trans (Finset.erase_subset a J)) htne p' hp'
          · intro t ht htne
            exact hd t (ht.trans (Finset.erase_subset a J)) htne
        have hsingle : Subsingleton (F.H' (m + 1) (openEtaleObj π (U a))) := by
          have hτa : τ {a} ≤ m + 1 := by
            have h := hd {a} (Finset.singleton_subset_iff.mpr haJ)
              (Finset.singleton_nonempty a)
            simp at h
            omega
          simpa using hτ {a} (Finset.singleton_subset_iff.mpr haJ)
            (Finset.singleton_nonempty a) (m + 1) hτa
        have hsup : (J.erase a).sup U ⊔ U a = J.sup U := by
          have h1 : (insert a (J.erase a)).sup U = J.sup U := by
            rw [Finset.insert_erase haJ]
          rw [Finset.sup_insert, sup_comm] at h1
          exact h1
        rw [← hsup]
        refine openEtale_subsingleton_sup π m F ?_ hpiece hsingle
        rw [Finset.sup_inf_distrib_right]
        exact hint
  exact key J.card U τ J d le_rfl hJ hτ hd p hp

end HodgeAtoms.Stack
