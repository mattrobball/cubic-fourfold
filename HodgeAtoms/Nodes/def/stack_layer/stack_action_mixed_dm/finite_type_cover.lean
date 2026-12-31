module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_swap
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_swap.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.lft_descends_along_flat_lfp_surjective
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_dm.point_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_comp_iso_of_point_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

/-! # A stack with a flat cover by a finite type scheme is of finite type -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- A scheme mapping to one étale presentation by an étale surjection and to a second one
compatibly. -/
private theorem exists_refinement {F : SchemePresheaf.{u}} (π π' : EtalePresentation F) :
    ∃ (ρ : EtalePresentation F) (s : ρ.U ⟶ π.U) (s' : ρ.U ⟶ π'.U),
      Etale s ∧ Surjective s ∧ Etale s' ∧ Surjective s' ∧
      yoneda.map s ≫ π.a = ρ.a ∧ yoneda.map s' ≫ π'.a = ρ.a := by
  have hP := π'.isEtaleAtlas.etale.rep.isPullback π.a
  set W := π'.isEtaleAtlas.etale.rep.pullback π.a
  set s : W ⟶ π.U := π'.isEtaleAtlas.etale.rep.snd π.a
  set t : W ⟶ π'.U := π'.isEtaleAtlas.etale.rep.fst' π.a with ht
  have hW : IsPullback (yoneda.map t) (yoneda.map s) π'.a π.a := by
    simpa [ht] using hP
  have hsEt : Etale s := π'.isEtaleAtlas.etale.property π.a _ _
    (π'.isEtaleAtlas.etale.rep.isPullback π.a)
  have hsSurj : Surjective s := π'.isEtaleAtlas.surjective.property π.a _ _
    (π'.isEtaleAtlas.etale.rep.isPullback π.a)
  have htEt : Etale t := (MorphismProperty.relative_map_iff (F := yoneda) (P := @Etale)).1
    ((MorphismProperty.relative_isStableUnderBaseChange (P := @Etale) (F := yoneda)).of_isPullback
      hW.flip π.isEtaleAtlas.etale)
  have htSurj : Surjective t := (MorphismProperty.relative_map_iff (F := yoneda)
      (P := @Surjective)).1
    ((MorphismProperty.relative_isStableUnderBaseChange (P := @Surjective)
      (F := yoneda)).of_isPullback hW.flip π.isEtaleAtlas.surjective)
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    ⟨fun _ _ (_ : Etale _) (_ : Etale _) => (inferInstance : Etale _)⟩
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    ⟨fun _ _ (_ : Surjective _) (_ : Surjective _) => (inferInstance : Surjective _)⟩
  have he : MorphismProperty.presheaf @Etale (yoneda.map s ≫ π.a) :=
    (MorphismProperty.relative_isStableUnderComposition (F := yoneda) @Etale.{u}).comp_mem _ _
      ((MorphismProperty.relative_map_iff (F := yoneda) (P := @Etale)).2 hsEt)
      π.isEtaleAtlas.etale
  have hs : MorphismProperty.presheaf @Surjective (yoneda.map s ≫ π.a) :=
    (MorphismProperty.relative_isStableUnderComposition (F := yoneda) @Surjective.{u}).comp_mem _ _
      ((MorphismProperty.relative_map_iff (F := yoneda) (P := @Surjective)).2 hsSurj)
      π.isEtaleAtlas.surjective
  exact ⟨⟨W, yoneda.map s ≫ π.a, he, hs⟩, s, t, hsEt, hsSurj, htEt, htSurj, rfl, hW.w⟩

private theorem holdsViaSome_of_eqToHom_comp {P : MorphismProperty Scheme.{u}}
    {F F' : SchemePresheaf.{u}} {T : Scheme.{u}} (e : F = F') (r : F' ⟶ yoneda.obj T)
    (h : HoldsViaSome P (eqToHom e ≫ r)) : HoldsViaSome P r := by
  subst e
  rwa [eqToHom_refl, Category.id_comp] at h

/-- A stack over a quasi-compact quasi-separated base with a representable flat surjective map,
locally of finite presentation, from a quasi-compact scheme locally of finite type over the base,
is of finite type. -/
@[blueprint "stack_finite_type_of_flat_cover"]
theorem isFiniteTypeStack_of_flat_cover {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]
    (M : StackOver S) (hM : IsAlgebraicStack M.X) {W : Scheme.{u}} [CompactSpace W]
    (q : StackInGroupoids.Hom (schemeStack W) M.X)
    (hfl : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) q)
    (hsu : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (hW : LocallyOfFiniteType (M.str ((q.app (.mk (op W))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)))) :
    dmFiniteTypeProperStacks.IsFiniteTypeStack M := by
  obtain ⟨A⟩ := hM.nonempty_smoothAtlas
  obtain ⟨Q, hQfl⟩ := hfl.2.2 A.U A.map
  have hQsu : HoldsViaSome @Surjective Q.toBase := by
    obtain ⟨Q', hQ'⟩ := hsu.2.2 A.U A.map
    exact holdsViaSome_toBase_of_spaceRep_iso (R' := Q) hQ'
  have hQsm : HoldsViaSome @Smooth Q.toSource := by
    obtain ⟨P, hP⟩ := A.isSmooth.2.2 W q
    have h := holdsViaSome_toBase_of_spaceRep_iso (R' := Q.swap) hP
    rw [Q.swap_toBase] at h
    exact holdsViaSome_of_eqToHom_comp _ _ h
  obtain ⟨π₁, h₁⟩ := (holdsViaSome_iff_exists _).1 hQfl
  obtain ⟨π₂, h₂⟩ := (holdsViaSome_iff_exists _).1 hQsu
  obtain ⟨π₃, h₃⟩ := (holdsViaSome_iff_exists _).1 hQsm
  obtain ⟨ρ, s1, s3, hs1e, hs1s, hs3e, -, hρ1, hρ3⟩ := exists_refinement π₁ π₃
  obtain ⟨σ, s0, s2, hs0e, hs0s, -, hs2s, hσρ, hσ2⟩ := exists_refinement ρ π₂
  let t : σ.U ⟶ W := yoneda.preimage (σ.a ≫ Q.toSource)
  let v : σ.U ⟶ A.U := yoneda.preimage (σ.a ≫ Q.toBase)
  have hv1 : v = (s0 ≫ s1) ≫ yoneda.preimage (π₁.a ≫ Q.toBase) := by
    apply yoneda.map_injective
    simp only [v, Functor.map_preimage, Functor.map_comp, Category.assoc]
    rw [← hσρ, ← hρ1, Category.assoc, Category.assoc]
  have hv2 : v = s2 ≫ yoneda.preimage (π₂.a ≫ Q.toBase) := by
    apply yoneda.map_injective
    simp only [v, Functor.map_preimage, Functor.map_comp]
    rw [← hσ2, Category.assoc]
  have ht3 : t = (s0 ≫ s3) ≫ yoneda.preimage (π₃.a ≫ Q.toSource) := by
    apply yoneda.map_injective
    simp only [t, Functor.map_preimage, Functor.map_comp, Category.assoc]
    rw [← hσρ, ← hρ3, Category.assoc, Category.assoc]
  have hflat : Flat v := by
    have : Flat (yoneda.preimage (π₁.a ≫ Q.toBase)) := h₁.1
    rw [hv1]
    infer_instance
  have hlfp : LocallyOfFinitePresentation v := by
    have : LocallyOfFinitePresentation (yoneda.preimage (π₁.a ≫ Q.toBase)) := h₁.2
    rw [hv1]
    infer_instance
  have hsurj : Surjective v := by
    have : Surjective (yoneda.preimage (π₂.a ≫ Q.toBase)) := h₂
    rw [hv2]
    infer_instance
  -- the two maps to the stack agree on the refinement
  let x₀ : Q.space.obj (op σ.U) := yonedaEquiv σ.a
  have hpt : ∀ {Z : Scheme.{u}} (r : Q.space ⟶ yoneda.obj Z),
      r.app (op σ.U) x₀ = yoneda.preimage (σ.a ≫ r) := by
    intro Z r
    refine Eq.trans ?_ (yonedaEquiv_yoneda_map (yoneda.preimage (σ.a ≫ r)))
    rw [yoneda.map_preimage]
    rfl
  have ht : Q.toSource.app (op σ.U) x₀ = t := hpt Q.toSource
  have hv : Q.toBase.app (op σ.U) x₀ = v := hpt Q.toBase
  have hiso : Nonempty ((q.app (.mk (op σ.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (σ.U ⟶ W)) from ⟨⟨t⟩⟩) ≅
      (A.map.app (.mk (op σ.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (σ.U ⟶ A.U)) from ⟨⟨v⟩⟩)) := by
    have e := (Q.objOf x₀).iso
    rw [Q.objOf_fst, Q.objOf_snd, ht, hv, schemePt_eq_mk, schemePt_eq_mk] at e
    exact ⟨e⟩
  obtain ⟨e⟩ := hiso
  -- structure maps
  have hstr : ∀ {Z : Scheme.{u}} (f : StackInGroupoids.Hom (schemeStack Z) M.X) {V : Scheme.{u}}
      (p : V ⟶ Z), M.str ((f.app (.mk (op V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ Z)) from ⟨⟨p⟩⟩)) =
      p ≫ M.str ((f.app (.mk (op Z))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Z ⟶ Z)) from ⟨⟨𝟙 Z⟩⟩)) := by
    intro Z f V p
    let fb : (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor :=
      f.vcomp M.toBase
    exact schemeStack_hom_app_point fb p
  have hlft : LocallyOfFiniteType (M.str ((A.map.app (.mk (op A.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := by
    have : Smooth (yoneda.preimage (π₃.a ≫ Q.toSource)) := h₃
    have htlft : LocallyOfFiniteType t := by
      rw [ht3]
      infer_instance
    have hvs : v ≫ M.str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) =
        t ≫ M.str ((q.app (.mk (op W))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)) := by
      rw [← hstr A.map v, ← hstr q t]
      exact (hom_eq (yoneda.obj S) ((M.toBase.app (.mk (op σ.U))).toFunctor.map e.hom)).symm
    refine lft_descends_along_flat_lfp_surjective v _ ?_
    rw [hvs]
    infer_instance
  have hLFT : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack M :=
    (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff M).2 ⟨hM, A, hlft⟩
  -- the cover is surjective on points
  let f : W → StackPoints M.X := StackPoints.ofScheme q
  have hcont : @Continuous W (StackPoints M.X) _ (StackPoints.instTopologicalSpace M.X) f := by
    let _ := StackPoints.instTopologicalSpace M.X
    exact ⟨fun s hs => StackPoints.isOpen_iff_ofScheme.1 hs W q⟩
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨a, ha⟩ := smoothAtlas_pointOfScheme_surjective M.X A y
    change dmFiniteTypeProperStacks.pointOfScheme M.X A.U A.map a = y at ha
    rw [dmFiniteTypeProperStacks_pointOfScheme] at ha
    obtain ⟨c, hc⟩ := hsurj.surj a
    refine ⟨t c, ?_⟩
    obtain ⟨eIso, -⟩ := schemeStackMap_comp_iso_of_point_iso q A.map t v e
    have h1 : StackPoints.ofScheme ((schemeStackMap t).vcomp q) c =
        StackPoints.ofScheme ((schemeStackMap v).vcomp A.map) c :=
      StackPoints.ofScheme_eq_of_modification eIso.hom.as c
    rw [schemeStackMap_def, schemeStackMap_def] at h1
    have h2 := StackPoints.ofScheme_precomp q t c
    have h3 := StackPoints.ofScheme_precomp A.map v c
    exact (h2.symm.trans (h1.trans h3)).trans ((congrArg _ hc).trans ha)
  have hsp : @CompactSpace (StackPoints M.X) (StackPoints.instTopologicalSpace M.X) := by
    let _ := StackPoints.instTopologicalSpace M.X
    have h := isCompact_range hcont
    rw [hfs.range_eq] at h
    exact ⟨h⟩
  have hcomp : @CompactSpace (dmFiniteTypeProperStacks.points M.X)
      (dmFiniteTypeProperStacks.pointsTopology M.X) := by
    rw [dmFiniteTypeProperStacks_pointsTopology]
    exact hsp
  exact finite_type_atlas_qc_from_compact M hM inferInstance inferInstance hLFT hcomp

end HodgeAtoms.Stack
