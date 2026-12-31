module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
public import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_function_algebra_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_augmentation
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dm_vector_bundle_pullback_cartesian

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A constant-rank Cartesian module on a Deligne-Mumford stack has a total-space package
whose universal section is the canonical section-stack one, transported from the section
sheaf to the carrier presheaf: evaluated on any morphism `f` into the total stack at a
point `y`, it is `cartesianBundleSectionStack_sec` of `f` at `y`, transported along the
defining equality of base points. -/
theorem exists_algebraicVectorBundleTotalSpaceZeroSection_sec
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) (r : ℕ)
    (E : StackFiniteLocallyFreeModule X)
    (hE : ∀ (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (t : x.base),
      (E.pullback x).rank t = r) :
    ∃ bundle : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E,
      ∀ {Y : StackInGroupoids.{u}}
        (f : Y.toSchPseudofunctor ⟶
          (cartesianBundleSectionStack X (bundleSectionSheaf X E)).1.toSchPseudofunctor)
        (y : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor),
        bundle.universal.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)) =
          (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
            (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf X E) f y).trans
              (congrArg (fun G => G.obj y)
                (Pseudofunctor.CoGrothendieck.map_comp_eq f
                  (cartesianBundleSectionStack X (bundleSectionSheaf X E)).2.1))).symm).op
            (cast (congrArg (fun P => (P ⋙ CategoryTheory.forget AddCommGrpCat).obj
                (op (cartesianBundleSectionStack_base (bundleSectionSheaf X E) f y)))
              (bundleSectionSheaf_obj X E))
              (cartesianBundleSectionStack_sec (bundleSectionSheaf X E) f y)) := by
  -- General cast lemmas, proved by cases on the functor equality.
  have cast_obj_map : ∀ {C : Type (u + 1)} [Category C] {P Q : C ⥤ Type u} (h : P = Q)
      {x y : C} (φ : x ⟶ y) (s : P.obj x),
      cast (congrArg (fun R => R.obj y) h) (P.map φ s) =
        Q.map φ (cast (congrArg (fun R => R.obj x) h) s) := by
    intro C _ P Q h x y φ s
    cases h
    rfl
  have cast_zero : ∀ {C : Type (u + 1)} [Category C] {P Q : C ⥤ AddCommGrpCat.{u}} (h : P = Q)
      (z : C),
      cast (congrArg (fun R : C ⥤ AddCommGrpCat.{u} => ↥(R.obj z)) h) (0 : ↥(P.obj z)) =
        (0 : ↥(Q.obj z)) := by
    intro C _ P Q h z
    cases h
    rfl
  have cast_sections_val : ∀ {C D : Type (u + 1)} [Category C] [Category D]
      {P Q : D ⥤ Type u} (π : C ⥤ D) (h : P = Q) (s : ↥((π ⋙ P).sections)) (z : C),
      (cast (congrArg (fun R => ↥((π ⋙ R).sections)) h) s).1 z =
        cast (congrArg (fun R => R.obj (π.obj z)) h) (s.1 z) := by
    intro C D _ _ P Q π h s z
    cases h
    rfl
  have eqToHom_elements_hom : ∀ {C : Type (u + 1)} [Category C] {P : C ⥤ Type u}
      {a b : P.Elements} (h : a = b),
      (eqToHom h).hom = eqToHom (congrArg Functor.Elements.obj h) := by
    intro C _ P a b h
    cases h
    rfl
  have hom_cast : ∀ {D : Type (u + 1)} [Category D] {a b a' b' : D}
      (ha : a = a') (hb : b = b') (u : a ⟶ b) (v : a' ⟶ b'),
      HEq u v → eqToHom ha.symm ≫ u ≫ eqToHom hb = v := by
    intro D _ a b a' b' ha hb u v huv
    subst ha
    subst hb
    rw [eq_of_heq huv]
    simp
  obtain ⟨G0⟩ := bundleGeometry_totalStackExists X hX r E hE
  obtain ⟨univ, hEquiv, hprojzero, hzero0, hsec⟩ :=
    cartesianBundleSectionStack_represents_explicit X (bundleSectionSheaf X E)
  let proj := (cartesianBundleSectionStack X (bundleSectionSheaf X E)).2.1
  let F : (Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)ᵒᵖ ⥤ Type u :=
    (bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat
  let carrierF : (Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)ᵒᵖ ⥤ Type u :=
    E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  have hF : F = carrierF :=
    congrArg (· ⋙ CategoryTheory.forget AddCommGrpCat) (bundleSectionSheaf_obj X E)
  let univC : ↥(((Pseudofunctor.CoGrothendieck.map proj).op ⋙ carrierF).sections) :=
    cast (congrArg (fun R => ↥(((Pseudofunctor.CoGrothendieck.map proj).op ⋙
      (R ⋙ CategoryTheory.forget AddCommGrpCat)).sections)) (bundleSectionSheaf_obj X E)) univ
  have hGF : (sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map proj).op F univ).IsEquivalence := by
    rw [sectionElementsPrecomp_def]
    exact hEquiv
  have hrepC : (sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map proj).op carrierF
      univC).IsEquivalence := by
    have helem : F.Elements = carrierF.Elements := congrArg Functor.Elements hF
    let eqF : F.Elements ⥤ carrierF.Elements :=
      { obj := fun e => carrierF.elementsMk e.obj
          (cast (congrArg (fun R => R.obj e.obj) hF) e.val)
        map := fun k => Functor.Elements.homMk k.hom (by
          rw [← cast_obj_map hF k.hom _, k.map_val])
        map_id := by
          intro e
          apply Functor.Elements.Hom.ext
          simp
        map_comp := by
          intro e₁ e₂ e₃ k l
          apply Functor.Elements.Hom.ext
          simp }
    haveI : eqF.Faithful := ⟨fun {e₁ e₂} k l h =>
      Functor.Elements.Hom.ext (congrArg (fun t => t.hom) h)⟩
    haveI : eqF.Full := ⟨fun {e₁ e₂} k' => by
      refine ⟨Functor.Elements.homMk k'.hom ?_, ?_⟩
      · have hw := k'.map_val
        change carrierF.map k'.hom
            (cast (congrArg (fun R => R.obj e₁.obj) hF) e₁.val) =
          cast (congrArg (fun R => R.obj e₂.obj) hF) e₂.val at hw
        rw [← cast_obj_map hF k'.hom _] at hw
        have hw2 := congrArg (cast (congrArg (fun R => R.obj e₂.obj) hF.symm)) hw
        rwa [cast_cast, cast_cast] at hw2
      · apply Functor.Elements.Hom.ext
        rfl⟩
    haveI : eqF.EssSurj := ⟨fun e' => by
      refine ⟨F.elementsMk e'.obj
        (cast (congrArg (fun R => R.obj e'.obj) hF.symm) e'.val), ⟨eqToIso ?_⟩⟩
      show carrierF.elementsMk e'.obj
          (cast (congrArg (fun R => R.obj e'.obj) hF)
            (cast (congrArg (fun R => R.obj e'.obj) hF.symm) e'.val)) = e'
      rw [cast_cast]
      cases e'
      rfl⟩
    have hobj : ∀ y : Pseudofunctor.CoGrothendieck
        (cartesianBundleSectionStack X (bundleSectionSheaf X E)).1.toSchPseudofunctor,
        (sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map proj).op carrierF univC).obj (op y) =
          ((sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map proj).op F univ) ⋙ eqF).obj (op y) := by
      intro y
      rw [sectionElementsPrecomp_obj]
      show carrierF.elementsMk _ (univC.1 (op y)) =
        eqF.obj ((sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map proj).op F univ).obj (op y))
      rw [sectionElementsPrecomp_obj]
      show carrierF.elementsMk _ (univC.1 (op y)) =
        carrierF.elementsMk _
          (cast (congrArg (fun R => R.obj (op ((Pseudofunctor.CoGrothendieck.map proj).obj y))) hF)
            (univ.1 (op y)))
      rw [show univC.1 (op y) =
        cast (congrArg (fun R => R.obj (op ((Pseudofunctor.CoGrothendieck.map proj).obj y))) hF)
          (univ.1 (op y)) from
        cast_sections_val _ hF univ (op y)]
    have hfun : sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map proj).op carrierF univC =
        (sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map proj).op F univ) ⋙ eqF := by
      refine CategoryTheory.Functor.ext ?h_obj ?h_map
      case h_obj =>
        intro x
        obtain ⟨y⟩ := x
        exact hobj y
      case h_map =>
        intro y y' φ
        have hmapC : HEq ((sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map proj).op carrierF
              univC).map φ).hom
              (((Pseudofunctor.CoGrothendieck.map proj).op).map φ) := by
          rw [sectionElementsPrecomp_def]
        have hmapF : HEq (((sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map proj).op F univ) ⋙ eqF).map φ).hom
              (((Pseudofunctor.CoGrothendieck.map proj).op).map φ) := by
          change HEq ((sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map proj).op F univ).map φ).hom
              (((Pseudofunctor.CoGrothendieck.map proj).op).map φ)
          rw [sectionElementsPrecomp_def]
        apply Functor.Elements.Hom.ext
        change ((sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map proj).op carrierF
            univC).map φ).hom =
          ((eqToHom (hobj y.unop)).hom ≫
            (((sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map proj).op F univ) ⋙ eqF).map φ).hom ≫
            (eqToHom (hobj y'.unop).symm).hom)
        rw [eqToHom_elements_hom, eqToHom_elements_hom]
        have key := hom_cast (congrArg Functor.Elements.obj (hobj y.unop))
          (congrArg Functor.Elements.obj (hobj y'.unop)) _ _ (hmapC.trans hmapF.symm)
        have key2 := congrArg (fun t => eqToHom (congrArg Functor.Elements.obj (hobj y.unop)) ≫ t ≫
          eqToHom (congrArg Functor.Elements.obj (hobj y'.unop)).symm) key
        simpa [Category.assoc] using key2
    rw [hfun]
    haveI := hGF
    haveI : eqF.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
    infer_instance
  let G : BundleTotalGeography X hX r E :=
    { total_is_dm := G0.total_is_dm
      proj_zero := hprojzero
      rank_const := fun x => (FiniteLocallyFreeSheaf.isConstantRank_iff (E.pullback x) r).mpr (hE x)
      universal := univC
      represents := hrepC
      zero_universal := by
        intro x
        rw [cast_sections_val _ hF univ
          (op ((Pseudofunctor.CoGrothendieck.map
            (cartesianBundleSectionStack X (bundleSectionSheaf X E)).2.2).obj x)), hzero0 x]
        exact cast_zero (bundleSectionSheaf_obj X E) _ }
  obtain ⟨A⟩ := bundleGeometry_functionAlgebraExists G
  obtain ⟨B⟩ := bundleGeometry_augmentationExists A
  refine ⟨
    { total_is_dm := G.total_is_dm
      proj_zero := G.proj_zero
      rank_const := G.rank_const
      universal := G.universal
      represents := G.represents
      zero_universal := G.zero_universal
      algebra := A.algebra
      evaluate := A.evaluate
      isDirectImage := A.isDirectImage
      unit := A.unit
      unit_evaluate := A.unit_evaluate
      augmentation := B.augmentation
      augmentation_zero := B.augmentation_zero
      augmentation_unit := B.augmentation_unit
      chartAlgebra := B.chartAlgebra }, fun f y => ?_⟩
  show univC.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)) = _
  rw [cast_sections_val _ hF univ (op ((Pseudofunctor.CoGrothendieck.map f).obj y)), hsec f y]
  exact cast_obj_map hF _ _

end HodgeAtoms.Stack
