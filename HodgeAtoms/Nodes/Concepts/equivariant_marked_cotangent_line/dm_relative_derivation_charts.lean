module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».target_chart_point
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_of_target_lift
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.RelativeDifferentialChart
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.small_chart_family
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_finite_locally_free_of_zariski

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- Every object of the small étale site of the source of a morphism of Deligne–Mumford stacks is
covered by objects over which there is a section pair at an affine étale chart of the target. -/
@[blueprint "dm_relative_derivation_charts"]
theorem dmEtale_affineTargetChart_sieve {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X Y) (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    ∃ S ∈ etaleTopology X.toSchPseudofunctor W,
      ∀ ⦃Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor⦄ (f : Z ⟶ W), S f →
        ∃ (B : Scheme.{u}) (_ : IsAffine B)
          (v : (ofAlgSpace (AlgSpace.ofScheme.obj B)).toSchPseudofunctor.StrongTrans
            Y.toSchPseudofunctor)
          (hv : IsRepresentableWith (HoldsViaSome @Etale) v),
          Nonempty (((sectionPairFunctor g hY hX).obj
            ⟨AlgSpace.ofScheme.obj B, v, hv⟩).obj.obj (op Z)) := by
  let S : Sieve W :=
    { arrows := fun Z _ => ∃ (B : Scheme.{u}) (_ : IsAffine B)
        (v : (ofAlgSpace (AlgSpace.ofScheme.obj B)).toSchPseudofunctor.StrongTrans
          Y.toSchPseudofunctor)
        (hv : IsRepresentableWith (HoldsViaSome @Etale) v),
        Nonempty (((sectionPairFunctor g hY hX).obj
          ⟨AlgSpace.ofScheme.obj B, v, hv⟩).obj.obj (op Z))
      downward_closed := by
        rintro Z Z' f ⟨B, hB, v, hv, ⟨sp⟩⟩ k
        exact ⟨B, hB, v, hv, ⟨((sectionPairFunctor g hY hX).obj
          ⟨AlgSpace.ofScheme.obj B, v, hv⟩).obj.map k.op sp⟩⟩ }
  refine ⟨S, ?_, fun Z f hf => hf⟩
  refine etaleTopology_sieve_mem_of_pointSurj (fun Z f _ => etaleSiteHom_isEtale X hX f) ?_
  intro x
  obtain ⟨a, ha⟩ := x.exists_rep
  obtain ⟨K, hK, x0⟩ := a
  obtain ⟨K', hK', e, _he, W₀, haff, w, hw, s, hi⟩ :=
    dmAffineTargetChart_point hY K hK
      (Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (yonedaEquiv.symm x0)) W.v) g) (𝟙 K)
  obtain ⟨c, hc, m, y, hy⟩ := relativeChart_of_target_lift_unrestricted (f := g) (hX := hX)
    (hY := hY) hX hY W K' hK'
    ((yoneda.map e) ≫ (yonedaEquiv.symm x0)) W₀ haff w hw s hi
  have hm : S.arrows m := by
    let V₀ := etaleRestrict c.target.object c.target.chart.inv
      (iso_isEtaleSpaceHom c.target.chart.symm)
    refine ⟨c.target.U, hc, V₀.v, V₀.isEtale, ⟨?_⟩⟩
    let sp := c.square
    refine ⟨sp.1 ≫ c.target.chart.hom, ?_⟩
    have h : (sp.1.hom ≫ c.target.chart.hom.hom) ≫ c.target.chart.inv.hom = sp.1.hom := by
      rw [Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom, c.target.chart.hom_inv_id]
      exact Category.comp_id _
    refine ?_ ≪≫ sp.2
    change ofPresheafHom (sp.1.hom ≫ c.target.chart.hom.hom) ≫
        (ofPresheafHom c.target.chart.inv.hom ≫ c.target.object.v) ≅
      ofPresheafHom sp.1.hom ≫ c.target.object.v
    have i : ofPresheafHom (sp.1.hom ≫ c.target.chart.hom.hom) ≫
        ofPresheafHom c.target.chart.inv.hom ≅ ofPresheafHom sp.1.hom := by
      refine (Pseudofunctor.ofPresheafMapComp.{u + 1} _ _).symm ≪≫ eqToIso ?_
      exact congrArg ofPresheafHom h
    exact (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso i c.target.object.v
  have hy' : Points.map (EtaleSiteHom.φ m).hom (Points.map c.source.chart.inv.hom y) = x := by
    rw [← ha]
    exact hy.trans (Points.sound ⟨K', hK', 𝟙 K', e, by simp⟩)
  exact ⟨c.source.object, m, hm, Points.map c.source.chart.inv.hom y, hy'⟩

/-- Over a section pair, pulling a structure-sheaf section of a chart of the target back along the
corresponding section of the inverse image is pullback of global functions. -/
@[blueprint "dm_relative_derivation_charts.pulled_function"]
theorem dmCotangentPulledBack_of_sectionPair {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X Y) (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (sp : ((sectionPairFunctor g hY hX).obj V).obj.obj (op Z))
    (s : globalFunctions V.V.obj) :
    ∃ a : ((inducedEtaleRingedToposMorphism g hY hX).geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op Z),
      cotangentPulledBackRingSections
          (inducedEtaleRingedToposMorphism g hY hX).geometric
          (inducedEtaleRingedToposMorphism g hY hX).structureMap a
          (((toSheafify (etaleTopology Y.toSchPseudofunctor)
            (structurePresheaf Y.toSchPseudofunctor)).app (op V)).hom s) =
        ((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op Z)).hom
            (globalFunctionsMap sp.1.hom s) := by
  obtain ⟨ι, hι, _⟩ := exists_sheafifiedRepresentableIso_inducedEtale g hY hX
  refine ⟨(ι.inv.app V).hom.app (op Z) sp, ?_⟩
  refine (evaluateDirectImageSection_ring _ _ _ _).symm.trans ?_
  have hu := HodgeAtoms.Stack.EtaleDiffLF.inducedEtale_unit_comp_structureMap_public g hY hX
  rw [Adjunction.homEquiv_unit]
  erw [hu, structureSheafRingMap_toSheafify_app]
  exact (hι V (sectionwiseValue g hY hX V s) Z sp).trans
    (sectionwiseValue_hom_app_apply g hY hX V s (op Z) sp)

end HodgeAtoms
