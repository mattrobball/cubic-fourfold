module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_chart_cover_etale_of_atlas_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_point_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_pullback_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.«def».stack_layer.spaceRep_etalePres_mod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_coarse_common_open
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective

public section
namespace HodgeAtoms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

universe u

/-- If `E` is perfect of amplitude contained in `[-1, 0]`, every scheme chart of `X` is
covered by scheme charts over each of which `E` has a local presentation. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_chart_cover"]
theorem localPresentation_chartCover
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (E : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
    (hE : PerfectAmplitudeComplex X hX E) :
    ∀ (V' : Scheme.{u}) (v' : StackInGroupoids.Hom (schemeStack V') X),
      IsRepresentableWith (HoldsViaSome @Etale) v' →
        ∃ (J : Type u) (W : J → Scheme.{u})
          (g : ∀ j, StackInGroupoids.Hom (schemeStack (W j)) (schemeStack V')),
          (∀ j, IsRepresentableWith (HoldsViaSome @Etale) (g j)) ∧
            (∀ j, IsRepresentableWith (HoldsViaSome @Etale) ((g j).vcomp v')) ∧
            (∀ (T : Scheme.{u}) (ψ : T ⟶ V') (x : T),
              ∃ (j : J)
                (R : SpaceRep (g j)
                  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ψ)))
                (y : Points R.space),
                Points.map R.toBase y = schemePoint T x) ∧
            ∀ j, HasLocalPresentation hX E ((g j).vcomp v') := by
  intro V' v' hv'
  obtain ⟨ι, V, v, hv, hsurj, hpres⟩ := hE
  have hRchoice : ∀ i, ∃ R : SpaceRep (v i) v', HoldsViaSome @Etale R.toBase :=
    fun i => (hv i).2.2 V' v'
  choose R hR using hRchoice
  have hAchoice : ∀ i, ∃ (W : Scheme.{u}) (a : yoneda.obj W ⟶ (R i).space), EtaleAtlas a :=
    fun i => (R i).isAlgebraicSpace.exists_etaleAtlas
  choose W a ha using hAchoice
  let γ : ∀ i, W i ⟶ V' := fun i => yoneda.preimage (a i ≫ (R i).toBase)
  let φ : ∀ i, W i ⟶ V i := fun i => yoneda.preimage (a i ≫ (R i).toSource)
  have hγmap : ∀ i, yoneda.map (γ i) = a i ≫ (R i).toBase := fun i => yoneda.map_preimage _
  have hγet : ∀ i, Etale (γ i) := by
    intro i
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists ((R i).toBase)).mp (hR i)
    exact etale_preimage_atlas_comp (ha i) π.isEtaleAtlas (R i).toBase hπ
  have hg : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap (γ i)) := by
    intro i
    exact schemeMap_isRepresentableWith (γ i) (hγet i)
  have hgcomp : ∀ i, IsRepresentableWith (HoldsViaSome @Etale)
      ((schemeStackMap (γ i)).vcomp v') :=
    fun i => compositionRepresentableEtale _ _ (hg i) hv'
  refine ⟨ι, W, fun i => schemeStackMap (γ i), hg, hgcomp, ?_, ?_⟩
  · intro T ψ x
    obtain ⟨i, RT, yT, hyT⟩ := hsurj T ((schemeStackMap ψ).vcomp v') x
    obtain ⟨Rc, eRc, heRc⟩ := spaceRep_comp_schemeStackMap (v i) v' (R i) ψ
    obtain ⟨yC, hyC⟩ := spaceRep_point_transport RT Rc yT
    set p : Points (pullback (R i).toBase (yoneda.map ψ)) := Points.map eRc.hom yC with hp
    have hp2 : Points.map (pullback.snd (R i).toBase (yoneda.map ψ)) p = schemePoint T x := by
      rw [hp, ← pointsMap_comp, heRc, hyC, hyT]
    obtain ⟨w0, hw0⟩ := etaleAtlas_points_surjective (a i) (ha i)
      (Points.map (pullback.fst (R i).toBase (yoneda.map ψ)) p)
    have hw0' : Points.map (a i) (schemePoint (W i) w0) =
        Points.map (pullback.fst (R i).toBase (yoneda.map ψ)) p := hw0
    have hγψ : γ i w0 = ψ x := by
      apply schemePoint_injective V'
      rw [← schemePoint_map (γ i) w0, ← schemePoint_map ψ x, hγmap i, pointsMap_comp, hw0',
        ← pointsMap_comp, pullback.condition, pointsMap_comp, hp2]
    obtain ⟨s, -, hs2⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback w0 x hγψ
    obtain ⟨R', e', he'⟩ := spaceRep_schemePullback (γ i) ψ
    refine ⟨i, R', Points.map e'.hom (schemePoint (pullback (γ i) ψ) s), ?_⟩
    have hcomp : e'.hom ≫ R'.toBase = yoneda.map (pullback.snd (γ i) ψ) := by
      have h := congrArg yoneda.map he'
      rwa [yoneda.map_preimage] at h
    calc Points.map R'.toBase (Points.map e'.hom (schemePoint (pullback (γ i) ψ) s))
        = Points.map (e'.hom ≫ R'.toBase) (schemePoint (pullback (γ i) ψ) s) :=
          (pointsMap_comp _ _ _).symm
      _ = Points.map (yoneda.map (pullback.snd (γ i) ψ))
            (schemePoint (pullback (γ i) ψ) s) :=
          congrArg (fun f => Points.map f (schemePoint (pullback (γ i) ψ) s)) hcomp
      _ = schemePoint T x := by rw [schemePoint_map, hs2]
  · intro i
    obtain ⟨hVi, instVi, P, hPz, hPf, ⟨ι0⟩⟩ := hpres i
    letI := instVi
    have hWi : IsDeligneMumford (schemeStack (W i)) := schemeStack_isDeligneMumford _
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack (W i)).toSchPseudofunctor))) :=
      smallEtaleHasDerivedCategory (schemeStack (W i))
    obtain ⟨m⟩ := spaceRep_etalePres_mod (v i) v' (R i) (a i)
    obtain ⟨eα⟩ := isoOfStrongTransModification (fun s => X.isGroupoid_obj s) m
    have ι' : DerivedCategory.Q.obj P ≅ (dmStackDerivedPullback (v i) hX hVi).obj E := ι0.symm
    have hrestr := localPresentation_restriction hX E (v i) (hv i) hVi P hPz hPf ι'
      ((schemeStackMap (γ i)).vcomp v') (hgcomp i) hWi (φ i) eα.symm
    obtain ⟨hz, hf, ⟨⟨compIso, -⟩⟩⟩ := hrestr
    exact ⟨hWi, inferInstance, _, hz, hf, ⟨compIso.symm⟩⟩

end HodgeAtoms
