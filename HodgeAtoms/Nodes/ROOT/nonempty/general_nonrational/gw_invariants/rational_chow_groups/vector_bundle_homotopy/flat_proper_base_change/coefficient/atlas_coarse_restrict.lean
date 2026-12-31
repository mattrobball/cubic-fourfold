module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.open_subset
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.scheme_map
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_point_map_scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_agreement_coarse_open_point_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_map_injective_open_immersion_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.representable_open_immersion_of_presheaf_hom
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.modification_symm_of_presheaf_codomain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Restricting a chart to the preimage of a dense coarse open, at a
given point whose image in the ambient stack of `W`, under `aU` followed by
the inclusion of `W`, is a scheme-witnessed image of a generic point of `W`:
the preimage open `O` of `U` under
the coarse composite of `aU`, the scheme map `sO : O ⟶ A` factoring it through
`jA`, the point `η` lies in `O` and maps to the generic point of `A`, and the
image of `η` in `W` is generic. The restriction and factorisation steps are
`chartRegularRep_openRestriction_openSubset` and
`chartRegularRep_openRestriction_factorThrough` as in
`genericChartCoarseOpenAtlasRestrict_exists`; the generic point lies in `O`
since its coarse image is the generic coarse point, which is the image of the
generic point of `A` under the dense open immersion `jA`. Step of
`atlasOverCoarseOpen_exists`. -/
@[blueprint "atlas_coarse_restrict"]
theorem atlasCoarseRestrict_exists {K : Type u} [Field K]
    {S : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S)
    (A : Scheme.{u}) (hA : IsIntegral A)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA)
    (hjAdense : DenseRange (Points.map jA))
    (U : Scheme.{u}) (hUint : IsIntegral U)
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (η : U)
    (hgenη : IsSubstackGenericPointImage S.X W.W
      (dmFiniteTypeProperStacks.pointOfScheme S.X U
        (aU.vcomp (W.W.inclusionOver S).left) η)) :
    ∃ (O : U.Opens) (sO : O.toScheme ⟶ A) (hηO : η ∈ O),
      IsIntegral O.toScheme ∧ sO ⟨η, hηO⟩ = genericPoint A ∧
      closure {StackPoints.ofScheme aU η} = Set.univ ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (((schemeStackMap O.ι).vcomp aU).vcomp
            (selectedCoarseDenseAffineOpen S W).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sO ≫ jA))) := by
  classical
  letI := hA
  letI := hUint
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver S).X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  set π : StackInGroupoids.Hom W.W.toStack
      (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left) :=
    (selectedCoarseDenseAffineOpen S W).2.1.left with hπdef
  set φ : StackInGroupoids.Hom (schemeStack A)
      (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left) :=
    ofPresheafHom jA with hφdef
  have hφ : representableOpenImmersion
      (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left).toSchPseudofunctor
      (schemeStack A).toSchPseudofunctor φ :=
    representableOpenImmersion_ofPresheafHom hjA
  set f : dmFiniteTypeProperStacks.points (schemeStack A) →
      dmFiniteTypeProperStacks.points
        (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left) :=
    stackPointsMap φ with hfdef
  have hf : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (schemeStack A)) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme (schemeStack A) T t s) =
        dmFiniteTypeProperStacks.pointOfScheme
          (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left) T (t.vcomp φ) s := by
    intro T t s
    rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
    exact stackPointsMap_ofScheme_comp t φ s
  obtain ⟨O, hO⟩ :=
    chartRegularRep_openRestriction_openSubset φ hφ f hf U
      (aU.vcomp π)
  obtain ⟨tO, hmod1⟩ :=
    chartRegularRep_openRestriction_factorThrough φ hφ f hf U
      (aU.vcomp π) O hO
  obtain ⟨sO, hmod2⟩ := chartRegularRep_openRestriction_schemeMap tO
  -- The generic coarse point and its unique preimage in `W`.
  obtain ⟨e, he⟩ := pointsAgreement_coarseOpenPointMap
    (selectedCoarseDenseAffineOpen S W).1.left
  have hWprops : IsDeligneMumford (W.W.toStackOver S).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver S) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver S) :=
    ⟨(selectedCoarseDenseAffineOpen S W).2.2.2.2.1,
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.1,
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.1⟩
  haveI : QuasiSober (StackPoints W.W.toStack) :=
    stackPoints_quasiSober (W.W.toStackOver S) hWprops
  obtain ⟨ec, hec⟩ := coarseMap_pointsHomeomorph_overBase (W.W.toStackOver S)
    hWprops.1 hWprops.2.1 hWprops.2.2
    (selectedCoarseDenseAffineOpen S W).1.left π
    (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.2.1
  have hstk : ∀ a : StackPoints W.W.toStack, stackPointsMap π a = ec a := by
    intro a
    refine StackPoints.ind (fun r => ?_) a
    change stackPointsMap π (Quot.mk _ ⟨r.S, r.isSpecOfField, r.x⟩) =
      ec (Quot.mk _ ⟨r.S, r.isSpecOfField, r.x⟩)
    rw [stackPointsMap_mk, hec r]
  have hsp_surj : Function.Surjective (schemePoint A) := by
    intro q
    obtain ⟨a, rfl⟩ := Points.exists_rep q
    obtain ⟨K, hK, ⟨e⟩⟩ := (IsSpecOfField.iff a.S).mp a.isSpecOfField
    letI : Field K := hK.toField
    let φ : Spec K ⟶ A := e.inv ≫ a.x
    let x : A := φ (IsLocalRing.closedPoint K)
    have hdesc := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K A φ
    let j : a.S ⟶ Spec (A.residueField x) :=
      e.hom ≫ Spec.map (A.descResidueField (Scheme.stalkClosedPointTo φ))
    have hj : j ≫ A.fromSpecResidueField x = a.x := by
      calc j ≫ A.fromSpecResidueField x = e.hom ≫ φ := by
            simp only [j, x, Category.assoc, hdesc]
        _ = a.x := by simp [φ]
    refine ⟨x, ?_⟩
    rw [schemePoint_eq]
    apply Points.sound
    exact ⟨a.S, a.isSpecOfField, j, 𝟙 a.S, by simpa using hj⟩
  have hsp_cont : Continuous (schemePoint A) := by
    have h : Continuous (fun y => Points.map (𝟙 (yoneda.obj A)) (schemePoint A y)) :=
      continuous_iSup_rng (i := A)
        (continuous_iSup_rng (i := 𝟙 (yoneda.obj A)) continuous_coinduced_rng)
    simpa [pointsMap_id] using h
  have hgenA : closure ({genericPoint A} : Set A) = Set.univ := by
    have h := genericPoint_spec (α := A)
    simpa using h.closure_eq
  have hspgen : closure {schemePoint A (genericPoint A)} = Set.univ := by
    have h1 : schemePoint A '' closure ({genericPoint A} : Set A)
        ⊆ closure {schemePoint A (genericPoint A)} := by
      have h := image_closure_subset_closure_image hsp_cont
        (s := ({genericPoint A} : Set A))
      simpa using h
    rw [hgenA] at h1
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨x, hx⟩ := hsp_surj q
    exact h1 ⟨x, Set.mem_univ x, hx⟩
  set q0 : Points (selectedCoarseDenseAffineOpen S W).1.left.obj :=
    Points.map jA (schemePoint A (genericPoint A)) with hq0def
  have hclq : closure {q0} = Set.univ := by
    have h2 : Points.map jA '' closure {schemePoint A (genericPoint A)}
        ⊆ closure {q0} := by
      have h := image_closure_subset_closure_image (pointsMap_continuous jA)
        (s := ({schemePoint A (genericPoint A)} : Set _))
      simpa [hq0def] using h
    rw [hspgen] at h2
    apply Set.Subset.antisymm (Set.subset_univ _)
    rw [← hjAdense.closure_range]
    exact closure_minimal (by simpa using h2) isClosed_closure
  set ξ₀ : StackPoints W.W.toStack := ec.symm (e q0) with hξdef
  have hcoarseξ : coarseOpenPointMap π ξ₀ = q0 := by
    apply EquivLike.injective e
    rw [he π ξ₀, hstk ξ₀]
    simp [hξdef]
  have hξ : closure ({ξ₀} : Set (StackPoints W.W.toStack)) = Set.univ := by
    have h1 : closure ({e q0} : Set (dmFiniteTypeProperStacks.points
        (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left))) = Set.univ := by
      have h := e.image_closure {q0}
      rw [hclq] at h
      simpa [Set.image_univ, (EquivLike.surjective e).range_eq] using h.symm
    have h2 : ec '' closure ({ξ₀} : Set (StackPoints W.W.toStack)) = Set.univ := by
      have h2' : ⇑ec '' closure ({ξ₀} : Set
          (dmFiniteTypeProperStacks.points (W.W.toStackOver S).X)) = Set.univ := by
        rw [ec.image_closure]
        have h4 : ⇑ec '' ({ξ₀} : Set
            (dmFiniteTypeProperStacks.points (W.W.toStackOver S).X))
          = {ec ξ₀} := Set.image_singleton
        have h3 : ec ξ₀ = e q0 := by simp [hξdef]
        rw [h4, h3]
        exact h1
      exact h2'
    apply Set.eq_univ_of_forall
    intro a
    have ha : ec a ∈ ec '' closure ({ξ₀} : Set (StackPoints W.W.toStack)) := by
      rw [h2]; exact Set.mem_univ _
    obtain ⟨b, hb, hba⟩ := ha
    exact (EquivLike.injective ec hba ▸ hb)
  -- The image of `η` in `W` is the same generic point.
  have hηWgen : closure {StackPoints.ofScheme aU η} = Set.univ := by
    obtain ⟨T₀, t₀, x₀, hxgen, hxeq⟩ := hgenη
    have hpt : StackPoints.ofScheme aU η = StackPoints.ofScheme t₀ x₀ := by
      apply ClosedSubstack.pointsMap_injective W.W
      have h1 : W.W.pointsMap (StackPoints.ofScheme aU η) =
          StackPoints.ofScheme (aU.vcomp (W.W.inclusionOver S).left) η := by
        rw [← ClosedSubstack.stackPointsMap_inclusionOver S W.W]
        exact stackPointsMap_ofScheme_comp aU _ η
      have h2 : W.W.pointsMap (StackPoints.ofScheme t₀ x₀) =
          StackPoints.ofScheme (t₀.vcomp (W.W.inclusionOver S).left) x₀ := by
        rw [← ClosedSubstack.stackPointsMap_inclusionOver S W.W]
        exact stackPointsMap_ofScheme_comp t₀ _ x₀
      rw [h1, h2]
      exact hxeq.symm
    rw [hpt]
    exact hxgen
  have hηξ : StackPoints.ofScheme aU η = ξ₀ :=
    rationalCycleBasisT0 (W.W.toStackOver S) hWprops ξ₀
      (StackPoints.ofScheme aU η) (hηWgen.trans hξ.symm)
  have hcoarse : coarseOpenPointMap π (StackPoints.ofScheme aU η) =
      Points.map jA (schemePoint A (genericPoint A)) := by
    rw [hηξ]
    exact hcoarseξ
  have hηO : η ∈ (O : Set U) := by
    rw [hO]
    refine ⟨StackPoints.ofScheme (schemeStackMap (𝟙 A)) (genericPoint A), ?_⟩
    rw [dmFiniteTypeProperStacks_pointOfScheme, hfdef,
      ← he φ (StackPoints.ofScheme (schemeStackMap (𝟙 A)) (genericPoint A)), hφdef,
      coarseOpenPointMap_schemeStackMap_ofPresheafHom jA (𝟙 A) (genericPoint A)]
    show e (Points.map jA (schemePoint A (genericPoint A))) = _
    rw [← hcoarse]
    show e (coarseOpenPointMap π (StackPoints.ofScheme aU η)) = _
    rw [he π (StackPoints.ofScheme aU η), stackPointsMap_ofScheme_comp aU π η]
  set x : O.toScheme := ⟨η, hηO⟩ with hxdef
  have hxval : O.ι x = η := rfl
  have hsx : sO x = genericPoint A := by
    apply schemePoint_injective A
    apply pointsMap_injective_of_presheaf_isOpenImmersion hjA
    rw [← coarseOpenPointMap_schemeStackMap_ofPresheafHom jA sO x, ← hcoarse]
    refine e.toEquiv.injective ?_
    show e (coarseOpenPointMap φ (StackPoints.ofScheme (schemeStackMap sO) x)) =
      e (coarseOpenPointMap π
        (StackPoints.ofScheme aU η))
    rw [he φ, he π (StackPoints.ofScheme aU η)]
    obtain ⟨hm2⟩ := hmod2
    have h1 : StackPoints.ofScheme tO x = StackPoints.ofScheme (schemeStackMap sO) x :=
      StackPoints.ofScheme_eq_of_modification hm2 x
    rw [← h1, stackPointsMap_ofScheme_comp tO φ x]
    obtain ⟨hm1⟩ := hmod1
    rw [StackPoints.ofScheme_eq_of_modification hm1 x]
    have h2 := StackPoints.ofScheme_precomp
      (aU.vcomp π) O.ι x
    rw [hxval] at h2
    rw [show StackPoints.ofScheme
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)).vcomp
          (aU.vcomp π)) x =
        StackPoints.ofScheme
          (aU.vcomp π) η from h2,
      stackPointsMap_ofScheme_comp aU π η]
  have hcoarseMod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap O.ι).vcomp aU).vcomp
        π)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sO ≫ jA))) := by
    obtain ⟨hm1⟩ := hmod1
    obtain ⟨hm2⟩ := hmod2
    have hassoc := (Pseudofunctor.StrongTrans.associator (schemeStackMap O.ι) aU
      π).hom.as
    have hwhisk : Pseudofunctor.StrongTrans.Modification (tO.vcomp φ)
        ((Pseudofunctor.ofPresheafMap (yoneda.map sO)).vcomp φ) :=
      (Pseudofunctor.StrongTrans.whiskerRight ⟨hm2⟩ φ).as
    obtain ⟨hsymm⟩ := strongTransModification_symm_ofPresheaf
      (B := (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left).toSchPseudofunctor)
      (P := (selectedCoarseDenseAffineOpen S W).1.left.obj) hm1
    exact ⟨hassoc.vcomp (hsymm.vcomp (hwhisk.vcomp
      (Pseudofunctor.ofPresheafMapComp (yoneda.map sO) jA).inv.as))⟩
  refine ⟨O, sO, hηO, ?_, hsx, hηWgen, hcoarseMod⟩
  haveI : Nonempty O.toScheme := ⟨x⟩
  infer_instance

/-- As `atlasCoarseRestrict_exists`, without assuming the chart scheme is integral.
The open `O` need not be integral. Every point of `U` whose chart image is a
scheme-witnessed generic point of `W` lies in `O`, because each such point has
the same coarse image as `η`, namely the generic point of `A`. -/
theorem atlasCoarseRestrict_reduced {K : Type u} [Field K]
    {S : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S)
    (A : Scheme.{u}) (hA : IsIntegral A)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA)
    (hjAdense : DenseRange (Points.map jA))
    (U : Scheme.{u})
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (η : U)
    (hgenη : IsSubstackGenericPointImage S.X W.W
      (dmFiniteTypeProperStacks.pointOfScheme S.X U
        (aU.vcomp (W.W.inclusionOver S).left) η)) :
    ∃ (O : U.Opens) (sO : O.toScheme ⟶ A) (hηO : η ∈ O),
      sO ⟨η, hηO⟩ = genericPoint A ∧
      closure {StackPoints.ofScheme aU η} = Set.univ ∧
      (∀ y : U, IsSubstackGenericPointImage S.X W.W
        (dmFiniteTypeProperStacks.pointOfScheme S.X U
          (aU.vcomp (W.W.inclusionOver S).left) y) →
        y ∈ (O : Set U)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (((schemeStackMap O.ι).vcomp aU).vcomp
            (selectedCoarseDenseAffineOpen S W).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sO ≫ jA))) := by
  classical
  letI := hA
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver S).X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  set π : StackInGroupoids.Hom W.W.toStack
      (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left) :=
    (selectedCoarseDenseAffineOpen S W).2.1.left with hπdef
  set φ : StackInGroupoids.Hom (schemeStack A)
      (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left) :=
    ofPresheafHom jA with hφdef
  have hφ : representableOpenImmersion
      (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left).toSchPseudofunctor
      (schemeStack A).toSchPseudofunctor φ :=
    representableOpenImmersion_ofPresheafHom hjA
  set f : dmFiniteTypeProperStacks.points (schemeStack A) →
      dmFiniteTypeProperStacks.points
        (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left) :=
    stackPointsMap φ with hfdef
  have hf : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (schemeStack A)) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme (schemeStack A) T t s) =
        dmFiniteTypeProperStacks.pointOfScheme
          (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left) T (t.vcomp φ) s := by
    intro T t s
    rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
    exact stackPointsMap_ofScheme_comp t φ s
  obtain ⟨O, hO⟩ :=
    chartRegularRep_openRestriction_openSubset φ hφ f hf U
      (aU.vcomp π)
  obtain ⟨tO, hmod1⟩ :=
    chartRegularRep_openRestriction_factorThrough φ hφ f hf U
      (aU.vcomp π) O hO
  obtain ⟨sO, hmod2⟩ := chartRegularRep_openRestriction_schemeMap tO
  obtain ⟨e, he⟩ := pointsAgreement_coarseOpenPointMap
    (selectedCoarseDenseAffineOpen S W).1.left
  have hWprops : IsDeligneMumford (W.W.toStackOver S).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver S) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver S) :=
    ⟨(selectedCoarseDenseAffineOpen S W).2.2.2.2.1,
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.1,
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.1⟩
  haveI : QuasiSober (StackPoints W.W.toStack) :=
    stackPoints_quasiSober (W.W.toStackOver S) hWprops
  obtain ⟨ec, hec⟩ := coarseMap_pointsHomeomorph_overBase (W.W.toStackOver S)
    hWprops.1 hWprops.2.1 hWprops.2.2
    (selectedCoarseDenseAffineOpen S W).1.left π
    (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.2.1
  have hstk : ∀ a : StackPoints W.W.toStack, stackPointsMap π a = ec a := by
    intro a
    refine StackPoints.ind (fun r => ?_) a
    change stackPointsMap π (Quot.mk _ ⟨r.S, r.isSpecOfField, r.x⟩) =
      ec (Quot.mk _ ⟨r.S, r.isSpecOfField, r.x⟩)
    rw [stackPointsMap_mk, hec r]
  have hsp_surj : Function.Surjective (schemePoint A) := by
    intro q
    obtain ⟨a, rfl⟩ := Points.exists_rep q
    obtain ⟨K, hK, ⟨e⟩⟩ := (IsSpecOfField.iff a.S).mp a.isSpecOfField
    letI : Field K := hK.toField
    let φ : Spec K ⟶ A := e.inv ≫ a.x
    let x : A := φ (IsLocalRing.closedPoint K)
    have hdesc := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K A φ
    let j : a.S ⟶ Spec (A.residueField x) :=
      e.hom ≫ Spec.map (A.descResidueField (Scheme.stalkClosedPointTo φ))
    have hj : j ≫ A.fromSpecResidueField x = a.x := by
      calc j ≫ A.fromSpecResidueField x = e.hom ≫ φ := by
            simp only [j, x, Category.assoc, hdesc]
        _ = a.x := by simp [φ]
    refine ⟨x, ?_⟩
    rw [schemePoint_eq]
    apply Points.sound
    exact ⟨a.S, a.isSpecOfField, j, 𝟙 a.S, by simpa using hj⟩
  have hsp_cont : Continuous (schemePoint A) := by
    have h : Continuous (fun y => Points.map (𝟙 (yoneda.obj A)) (schemePoint A y)) :=
      continuous_iSup_rng (i := A)
        (continuous_iSup_rng (i := 𝟙 (yoneda.obj A)) continuous_coinduced_rng)
    simpa [pointsMap_id] using h
  have hgenA : closure ({genericPoint A} : Set A) = Set.univ := by
    have h := genericPoint_spec (α := A)
    simpa using h.closure_eq
  have hspgen : closure {schemePoint A (genericPoint A)} = Set.univ := by
    have h1 : schemePoint A '' closure ({genericPoint A} : Set A)
        ⊆ closure {schemePoint A (genericPoint A)} := by
      have h := image_closure_subset_closure_image hsp_cont
        (s := ({genericPoint A} : Set A))
      simpa using h
    rw [hgenA] at h1
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨x, hx⟩ := hsp_surj q
    exact h1 ⟨x, Set.mem_univ x, hx⟩
  set q0 : Points (selectedCoarseDenseAffineOpen S W).1.left.obj :=
    Points.map jA (schemePoint A (genericPoint A)) with hq0def
  have hclq : closure {q0} = Set.univ := by
    have h2 : Points.map jA '' closure {schemePoint A (genericPoint A)}
        ⊆ closure {q0} := by
      have h := image_closure_subset_closure_image (pointsMap_continuous jA)
        (s := ({schemePoint A (genericPoint A)} : Set _))
      simpa [hq0def] using h
    rw [hspgen] at h2
    apply Set.Subset.antisymm (Set.subset_univ _)
    rw [← hjAdense.closure_range]
    exact closure_minimal (by simpa using h2) isClosed_closure
  set ξ₀ : StackPoints W.W.toStack := ec.symm (e q0) with hξdef
  have hcoarseξ : coarseOpenPointMap π ξ₀ = q0 := by
    apply EquivLike.injective e
    rw [he π ξ₀, hstk ξ₀]
    simp [hξdef]
  have hξ : closure ({ξ₀} : Set (StackPoints W.W.toStack)) = Set.univ := by
    have h1 : closure ({e q0} : Set (dmFiniteTypeProperStacks.points
        (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left))) = Set.univ := by
      have h := e.image_closure {q0}
      rw [hclq] at h
      simpa [Set.image_univ, (EquivLike.surjective e).range_eq] using h.symm
    have h2 : ec '' closure ({ξ₀} : Set (StackPoints W.W.toStack)) = Set.univ := by
      have h2' : ⇑ec '' closure ({ξ₀} : Set
          (dmFiniteTypeProperStacks.points (W.W.toStackOver S).X)) = Set.univ := by
        rw [ec.image_closure]
        have h4 : ⇑ec '' ({ξ₀} : Set
            (dmFiniteTypeProperStacks.points (W.W.toStackOver S).X))
          = {ec ξ₀} := Set.image_singleton
        have h3 : ec ξ₀ = e q0 := by simp [hξdef]
        rw [h4, h3]
        exact h1
      exact h2'
    apply Set.eq_univ_of_forall
    intro a
    have ha : ec a ∈ ec '' closure ({ξ₀} : Set (StackPoints W.W.toStack)) := by
      rw [h2]; exact Set.mem_univ _
    obtain ⟨b, hb, hba⟩ := ha
    exact (EquivLike.injective ec hba ▸ hb)
  have hηWgen : closure {StackPoints.ofScheme aU η} = Set.univ := by
    obtain ⟨T₀, t₀, x₀, hxgen, hxeq⟩ := hgenη
    have hpt : StackPoints.ofScheme aU η = StackPoints.ofScheme t₀ x₀ := by
      apply ClosedSubstack.pointsMap_injective W.W
      have h1 : W.W.pointsMap (StackPoints.ofScheme aU η) =
          StackPoints.ofScheme (aU.vcomp (W.W.inclusionOver S).left) η := by
        rw [← ClosedSubstack.stackPointsMap_inclusionOver S W.W]
        exact stackPointsMap_ofScheme_comp aU _ η
      have h2 : W.W.pointsMap (StackPoints.ofScheme t₀ x₀) =
          StackPoints.ofScheme (t₀.vcomp (W.W.inclusionOver S).left) x₀ := by
        rw [← ClosedSubstack.stackPointsMap_inclusionOver S W.W]
        exact stackPointsMap_ofScheme_comp t₀ _ x₀
      rw [h1, h2]
      exact hxeq.symm
    rw [hpt]
    exact hxgen
  have hηξ : StackPoints.ofScheme aU η = ξ₀ :=
    rationalCycleBasisT0 (W.W.toStackOver S) hWprops ξ₀
      (StackPoints.ofScheme aU η) (hηWgen.trans hξ.symm)
  have hcoarse : coarseOpenPointMap π (StackPoints.ofScheme aU η) =
      Points.map jA (schemePoint A (genericPoint A)) := by
    rw [hηξ]
    exact hcoarseξ
  have hηO : η ∈ (O : Set U) := by
    rw [hO]
    refine ⟨StackPoints.ofScheme (schemeStackMap (𝟙 A)) (genericPoint A), ?_⟩
    rw [dmFiniteTypeProperStacks_pointOfScheme, hfdef,
      ← he φ (StackPoints.ofScheme (schemeStackMap (𝟙 A)) (genericPoint A)), hφdef,
      coarseOpenPointMap_schemeStackMap_ofPresheafHom jA (𝟙 A) (genericPoint A)]
    show e (Points.map jA (schemePoint A (genericPoint A))) = _
    rw [← hcoarse]
    show e (coarseOpenPointMap π (StackPoints.ofScheme aU η)) = _
    rw [he π (StackPoints.ofScheme aU η), stackPointsMap_ofScheme_comp aU π η]
  set x : O.toScheme := ⟨η, hηO⟩ with hxdef
  have hxval : O.ι x = η := rfl
  have hsx : sO x = genericPoint A := by
    apply schemePoint_injective A
    apply pointsMap_injective_of_presheaf_isOpenImmersion hjA
    rw [← coarseOpenPointMap_schemeStackMap_ofPresheafHom jA sO x, ← hcoarse]
    refine e.toEquiv.injective ?_
    show e (coarseOpenPointMap φ (StackPoints.ofScheme (schemeStackMap sO) x)) =
      e (coarseOpenPointMap π
        (StackPoints.ofScheme aU η))
    rw [he φ, he π (StackPoints.ofScheme aU η)]
    obtain ⟨hm2⟩ := hmod2
    have h1 : StackPoints.ofScheme tO x = StackPoints.ofScheme (schemeStackMap sO) x :=
      StackPoints.ofScheme_eq_of_modification hm2 x
    rw [← h1, stackPointsMap_ofScheme_comp tO φ x]
    obtain ⟨hm1⟩ := hmod1
    rw [StackPoints.ofScheme_eq_of_modification hm1 x]
    have h2 := StackPoints.ofScheme_precomp
      (aU.vcomp π) O.ι x
    rw [hxval] at h2
    rw [show StackPoints.ofScheme
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)).vcomp
          (aU.vcomp π)) x =
        StackPoints.ofScheme
          (aU.vcomp π) η from h2,
      stackPointsMap_ofScheme_comp aU π η]
  have hcoarseMod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap O.ι).vcomp aU).vcomp
        π)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sO ≫ jA))) := by
    obtain ⟨hm1⟩ := hmod1
    obtain ⟨hm2⟩ := hmod2
    have hassoc := (Pseudofunctor.StrongTrans.associator (schemeStackMap O.ι) aU
      π).hom.as
    have hwhisk : Pseudofunctor.StrongTrans.Modification (tO.vcomp φ)
        ((Pseudofunctor.ofPresheafMap (yoneda.map sO)).vcomp φ) :=
      (Pseudofunctor.StrongTrans.whiskerRight ⟨hm2⟩ φ).as
    obtain ⟨hsymm⟩ := strongTransModification_symm_ofPresheaf
      (B := (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left).toSchPseudofunctor)
      (P := (selectedCoarseDenseAffineOpen S W).1.left.obj) hm1
    exact ⟨hassoc.vcomp (hsymm.vcomp (hwhisk.vcomp
      (Pseudofunctor.ofPresheafMapComp (yoneda.map sO) jA).inv.as))⟩
  have hcover : ∀ y : U, IsSubstackGenericPointImage S.X W.W
      (dmFiniteTypeProperStacks.pointOfScheme S.X U
        (aU.vcomp (W.W.inclusionOver S).left) y) → y ∈ (O : Set U) := by
    intro y hyImg
    have hyWgen : closure {StackPoints.ofScheme aU y} = Set.univ := by
      obtain ⟨T₀, t₀, x₀, hxgen, hxeq⟩ := hyImg
      have hpt : StackPoints.ofScheme aU y = StackPoints.ofScheme t₀ x₀ := by
        apply ClosedSubstack.pointsMap_injective W.W
        have h1 : W.W.pointsMap (StackPoints.ofScheme aU y) =
            StackPoints.ofScheme (aU.vcomp (W.W.inclusionOver S).left) y := by
          rw [← ClosedSubstack.stackPointsMap_inclusionOver S W.W]
          exact stackPointsMap_ofScheme_comp aU _ y
        have h2 : W.W.pointsMap (StackPoints.ofScheme t₀ x₀) =
            StackPoints.ofScheme (t₀.vcomp (W.W.inclusionOver S).left) x₀ := by
          rw [← ClosedSubstack.stackPointsMap_inclusionOver S W.W]
          exact stackPointsMap_ofScheme_comp t₀ _ x₀
        rw [h1, h2]
        exact hxeq.symm
      rw [hpt]
      exact hxgen
    have hyξ : StackPoints.ofScheme aU y = ξ₀ :=
      rationalCycleBasisT0 (W.W.toStackOver S) hWprops ξ₀
        (StackPoints.ofScheme aU y) (hyWgen.trans hξ.symm)
    have hcoarseY : coarseOpenPointMap π (StackPoints.ofScheme aU y) =
        Points.map jA (schemePoint A (genericPoint A)) := by
      rw [hyξ]
      exact hcoarseξ
    rw [hO]
    refine ⟨StackPoints.ofScheme (schemeStackMap (𝟙 A)) (genericPoint A), ?_⟩
    rw [dmFiniteTypeProperStacks_pointOfScheme, hfdef,
      ← he φ (StackPoints.ofScheme (schemeStackMap (𝟙 A)) (genericPoint A)), hφdef,
      coarseOpenPointMap_schemeStackMap_ofPresheafHom jA (𝟙 A) (genericPoint A)]
    show e (Points.map jA (schemePoint A (genericPoint A))) = _
    rw [← hcoarseY]
    show e (coarseOpenPointMap π (StackPoints.ofScheme aU y)) = _
    rw [he π (StackPoints.ofScheme aU y), stackPointsMap_ofScheme_comp aU π y]
  exact ⟨O, sO, hηO, hsx, hηWgen, hcover, hcoarseMod⟩

end HodgeAtoms.Stack
