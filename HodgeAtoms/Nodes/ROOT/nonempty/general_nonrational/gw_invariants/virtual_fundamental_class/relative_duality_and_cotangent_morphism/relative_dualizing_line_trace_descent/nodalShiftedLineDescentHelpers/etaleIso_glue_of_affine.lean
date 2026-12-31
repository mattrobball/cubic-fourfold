module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.overBridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.cover_frame_independence.atlas_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g



set_option backward.isDefEq.respectTransparency false

/-- Module isomorphisms on an étale cover glue if their restrictions agree over affine scheme tests. -/
theorem etaleIso_glue_of_affine {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L M : Mod[Y]) {I : Type (u + 1)} (U_Y : I → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (hcov : (etaleTopology Y.toSchPseudofunctor).CoversTop U_Y)
    (ψ : ∀ i, (P(E[(U_Y i).v, hY, algebraicSpace_isDeligneMumford (U_Y i).V])).obj L ≅
              (P(E[(U_Y i).v, hY, algebraicSpace_isDeligneMumford (U_Y i).V])).obj M)
    (h : ∀ i j (S₀ : Scheme.{u}) [IsAffine S₀] (v₀ : StackInGroupoids.Hom (schemeStack S₀) Y)
      (hv₀ : IsRepresentableWith (HoldsViaSome @Etale) v₀)
      (g₁ : (⟨AlgSpace.ofScheme.obj S₀, v₀, hv₀⟩ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) ⟶ U_Y i)
      (g₂ : (⟨AlgSpace.ofScheme.obj S₀, v₀, hv₀⟩ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) ⟶ U_Y j),
      (L.val.linearHom M).obj.map g₁.op
        ((L.linearHomObjEquiv M (U_Y i)).symm (etalePullbackHomToOverHom hY (U_Y i) (ψ i).hom)) =
      (L.val.linearHom M).obj.map g₂.op
        ((L.linearHomObjEquiv M (U_Y j)).symm (etalePullbackHomToOverHom hY (U_Y j) (ψ j).hom))) :
    ∃ b : L ≅ M, ∀ i, (P(E[(U_Y i).v, hY, algebraicSpace_isDeligneMumford (U_Y i).V])).map b.hom =
      (ψ i).hom := by
  classical
  let mkOverIso : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {L' M' : Mod[Y]}
      (ψ : (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj L' ≅
        (P(E[U.v, hY, algebraicSpace_isDeligneMumford U.V])).obj M'),
      L'.over U ≅ M'.over U := fun U {L' M'} ψ =>
    { hom := etalePullbackHomToOverHom hY U ψ.hom
      inv := etalePullbackHomToOverHom hY U ψ.inv
      hom_inv_id := by
        rw [← etalePullbackHomToOverHom_comp, ψ.hom_inv_id, etalePullbackHomToOverHom_id]
      inv_hom_id := by
        rw [← etalePullbackHomToOverHom_comp, ψ.inv_hom_id, etalePullbackHomToOverHom_id] }
  let φ : ∀ x : I, L.over (U_Y x) ≅ M.over (U_Y x) :=
    fun x => mkOverIso (U_Y x) (ψ x)
  have hcompat :
      (show Presheaf.FamilyOfElementsOnObjects (L.val.linearHom M).obj U_Y from
        fun x => (L.linearHomObjEquiv M (U_Y x)).symm (φ x).hom).IsCompatible := by
    intro Q i j fi fj
    let s_i := (L.linearHomObjEquiv M (U_Y i)).symm (φ i).hom
    let s_j := (L.linearHomObjEquiv M (U_Y j)).symm (φ j).hom
    let S_cov : Sieve Q :=
      { arrows := fun Z' q =>
          (L.val.linearHom M).obj.map (q ≫ fi).op s_i =
            (L.val.linearHom M).obj.map (q ≫ fj).op s_j
        downward_closed := fun {Z' Z''} q hq g => by
          have hcomp : ∀ {A₁ B₁ C₁ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
              (a₁ : A₁ ⟶ B₁) (b₁ : B₁ ⟶ C₁) (s : (L.val.linearHom M).obj.obj (op C₁)),
              (L.val.linearHom M).obj.map (a₁ ≫ b₁).op s =
                (L.val.linearHom M).obj.map a₁.op ((L.val.linearHom M).obj.map b₁.op s) := by
            intro A₁ B₁ C₁ a₁ b₁ s
            rw [op_comp, CategoryTheory.Functor.map_comp]
            rfl
          rw [Category.assoc, Category.assoc, hcomp g (q ≫ fi), hcomp g (q ≫ fj), hq] }
    have hS_cov : S_cov ∈ etaleTopology Y.toSchPseudofunctor Q := by
      apply HodgeAtoms.Stack.etaleTopology_sieve_mem_of_pointSurj
      · intro Z' q _
        exact HodgeAtoms.Stack.etaleSiteHom_isEtale Y hY q
      · intro ptQ
        obtain ⟨UQ, aQ, haQ⟩ := Q.V.property.exists_etaleAtlas
        obtain ⟨uQ, huQ⟩ := HodgeAtoms.Stack.etaleAtlas_points_surjective aQ haQ ptQ
        let idx := UQ.affineCover.idx uQ
        let S₀ : Scheme.{u} := UQ.affineCover.X idx
        let ι : S₀ ⟶ UQ := UQ.affineCover.f idx
        haveI : IsAffine S₀ := inferInstance
        haveI : IsOpenImmersion ι := inferInstance
        have hι_et : Etale ι := inferInstance
        obtain ⟨s₀, hs₀⟩ := UQ.affineCover.covers uQ
        let φ₀ : yoneda.obj S₀ ⟶ Q.V.obj := yoneda.map ι ≫ aQ
        haveI : (MorphismProperty.presheaf (@Etale :
            MorphismProperty Scheme.{u})).IsStableUnderComposition :=
          MorphismProperty.relative_isStableUnderComposition (P := @Etale) (F := yoneda)
        have hφ₀_et : MorphismProperty.presheaf @Etale φ₀ :=
          MorphismProperty.comp_mem (MorphismProperty.presheaf @Etale) (yoneda.map ι) aQ
            (MorphismProperty.relative_map (P := @Etale) (F := yoneda) hι_et) haQ.etale
        let v₀ : StackInGroupoids.Hom (schemeStack S₀) Y := (ofPresheafHom φ₀).vcomp Q.v
        have hv₀ : IsRepresentableWith (HoldsViaSome @Etale) v₀ :=
          HodgeAtoms.Stack.compositionRepresentableEtale (ofPresheafHom φ₀) Q.v
            (HodgeAtoms.Stack.isRepresentableEtale_of_presheaf φ₀ hφ₀_et) Q.isEtale
        let Z₀ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
          ⟨AlgSpace.ofScheme.obj S₀, v₀, hv₀⟩
        let q : Z₀ ⟶ Q := ⟨⟨φ₀⟩, @Iso.refl _ Pseudofunctor.StrongTrans.homCategory v₀⟩
        refine ⟨Z₀, q, ?_, schemePoint S₀ s₀, ?_⟩
        · exact h i j S₀ v₀ hv₀ (q ≫ fi) (q ≫ fj)
        · change Points.map (yoneda.map ι ≫ aQ) (schemePoint S₀ s₀) = ptQ
          rw [pointsMap_comp, schemePoint_map, hs₀]
          exact huQ
    have hSep : Presieve.IsSeparatedFor (L.val.linearHom M).obj S_cov.arrows :=
      ((isSheaf_iff_isSheaf_of_type _ _).mp (L.val.linearHom M).property).isSeparated
        S_cov hS_cov
    apply hSep.ext
    intro Z' q hq
    have hcomp : ∀ {A₁ B₁ C₁ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
        (a₁ : A₁ ⟶ B₁) (b₁ : B₁ ⟶ C₁) (s : (L.val.linearHom M).obj.obj (op C₁)),
        (L.val.linearHom M).obj.map a₁.op ((L.val.linearHom M).obj.map b₁.op s) =
          (L.val.linearHom M).obj.map (a₁ ≫ b₁).op s := by
      intro A₁ B₁ C₁ a₁ b₁ s
      rw [op_comp, CategoryTheory.Functor.map_comp]
      rfl
    rw [hcomp q fi, hcomp q fj]
    exact hq
  obtain ⟨b, hb, -⟩ := determinantAtlasGluingOfCompatible
    (ringCatSheaf Oet[Y]) L M (I) U_Y hcov φ hcompat
  refine ⟨b, fun i => ?_⟩
  apply etalePullbackHomToOverHom_injective hY (U_Y i)
  exact (etalePullbackHomToOverHom_map hY (U_Y i) b.hom).trans (hb i)

end HodgeAtoms
