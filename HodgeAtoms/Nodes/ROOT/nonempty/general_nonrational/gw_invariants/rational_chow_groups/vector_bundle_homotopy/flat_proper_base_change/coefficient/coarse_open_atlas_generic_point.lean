module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_agreement_coarse_open_point_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A point of an étale surjective atlas over the generic coarse point: given an
integral closed substack `V`, its selected coarse space with coarse map `π`, a
dense open immersion `jB : B ⟶ M_V` from an integral scheme, and a representable
étale surjective atlas `p : U₀ ⟶ V`, some point `u₀` of `U₀` maps to the generic
point of `V` and its coarse image is the image of the generic point of `B`.
(Minting step of `genericChartCoarseOpenAtlasRestrict_exists`: surjectivity of
the atlas composed with bijectivity of the coarse point map and density of
`jB`.) -/
@[blueprint "coarse_open_atlas_generic_point"]
theorem coarseOpenAtlasGenericPoint_exists {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (V : IntegralClosedSubstack X)
    (B : Scheme.{u}) (hB : IsIntegral B)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (hjBdense : DenseRange (Points.map jB))
    (U₀ : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U₀) V.W.toStack)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    ∃ u₀ : U₀,
      closure {StackPoints.ofScheme p u₀} = Set.univ ∧
      coarseOpenPointMap (selectedCoarseDenseAffineOpen X V).2.1.left
          (StackPoints.ofScheme p u₀) =
        Points.map jB (schemePoint B (genericPoint B)) := by
  classical
  letI := hB
  set π : StackInGroupoids.Hom V.W.toStack
      (ofAlgSpace (selectedCoarseDenseAffineOpen X V).1.left) :=
    (selectedCoarseDenseAffineOpen X V).2.1.left with hπdef
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (V.W.toStackOver X).X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (ofAlgSpace (selectedCoarseDenseAffineOpen X V).1.left)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  obtain ⟨e', he'⟩ := pointsAgreement_coarseOpenPointMap
    (selectedCoarseDenseAffineOpen X V).1.left
  obtain ⟨ec, hec⟩ := coarseMap_pointsHomeomorph_overBase (V.W.toStackOver X)
    (selectedCoarseDenseAffineOpen X V).2.2.2.2.1
    (selectedCoarseDenseAffineOpen X V).2.2.2.2.2.1
    (selectedCoarseDenseAffineOpen X V).2.2.2.2.2.2.1
    (selectedCoarseDenseAffineOpen X V).1.left π
    (selectedCoarseDenseAffineOpen X V).2.2.2.2.2.2.2.1
  have hstk : ∀ a : StackPoints V.W.toStack, stackPointsMap π a = ec a := by
    intro a
    refine StackPoints.ind (fun r => ?_) a
    change stackPointsMap π (Quot.mk _ ⟨r.S, r.isSpecOfField, r.x⟩)
      = ec (Quot.mk _ ⟨r.S, r.isSpecOfField, r.x⟩)
    rw [stackPointsMap_mk, hec r]
  -- The generic point of `B` is dense, `schemePoint B` is surjective and continuous.
  have hsp_surj : Function.Surjective (schemePoint B) := by
    intro q
    obtain ⟨a, rfl⟩ := Points.exists_rep q
    obtain ⟨K, hK, ⟨e⟩⟩ := (IsSpecOfField.iff a.S).mp a.isSpecOfField
    letI : Field K := hK.toField
    let φ : Spec K ⟶ B := e.inv ≫ a.x
    let x : B := φ (IsLocalRing.closedPoint K)
    have hdesc := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K B φ
    let j : a.S ⟶ Spec (B.residueField x) :=
      e.hom ≫ Spec.map (B.descResidueField (Scheme.stalkClosedPointTo φ))
    have hj : j ≫ B.fromSpecResidueField x = a.x := by
      calc j ≫ B.fromSpecResidueField x = e.hom ≫ φ := by
            simp only [j, x, Category.assoc, hdesc]
        _ = a.x := by simp [φ]
    refine ⟨x, ?_⟩
    rw [schemePoint_eq]
    apply Points.sound
    exact ⟨a.S, a.isSpecOfField, j, 𝟙 a.S, by simpa using hj⟩
  have hsp_cont : Continuous (schemePoint B) := by
    have h : Continuous (fun y => Points.map (𝟙 (yoneda.obj B)) (schemePoint B y)) :=
      continuous_iSup_rng (i := B)
        (continuous_iSup_rng (i := 𝟙 (yoneda.obj B)) continuous_coinduced_rng)
    simpa [pointsMap_id] using h
  have hgenB : closure ({genericPoint B} : Set B) = Set.univ := by
    have h := genericPoint_spec (α := B)
    simpa using h.closure_eq
  have hspgen : closure {schemePoint B (genericPoint B)} = Set.univ := by
    have h1 : schemePoint B '' closure ({genericPoint B} : Set B)
        ⊆ closure {schemePoint B (genericPoint B)} := by
      have h := image_closure_subset_closure_image hsp_cont
        (s := ({genericPoint B} : Set B))
      simpa using h
    rw [hgenB] at h1
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨x, hx⟩ := hsp_surj q
    exact h1 ⟨x, Set.mem_univ x, hx⟩
  -- Hence `q0` is generic in the coarse space.
  set q0 : Points (selectedCoarseDenseAffineOpen X V).1.left.obj :=
    Points.map jB (schemePoint B (genericPoint B)) with hq0def
  have hclq : closure {q0} = Set.univ := by
    have h2 : Points.map jB '' closure {schemePoint B (genericPoint B)}
        ⊆ closure {q0} := by
      have h := image_closure_subset_closure_image (pointsMap_continuous jB)
        (s := ({schemePoint B (genericPoint B)} : Set _))
      simpa [hq0def] using h
    rw [hspgen] at h2
    apply Set.Subset.antisymm (Set.subset_univ _)
    rw [← hjBdense.closure_range]
    exact closure_minimal (by simpa using h2) isClosed_closure
  -- The unique preimage of `q0` in `V` is generic and coarse-maps to `q0`.
  set ξ₀ : StackPoints V.W.toStack := ec.symm (e' q0) with hξdef
  have hcoarseξ : coarseOpenPointMap π ξ₀ = q0 := by
    apply EquivLike.injective e'
    rw [he' π ξ₀, hstk ξ₀]
    simp [hξdef]
  have hξ : closure ({ξ₀} : Set (StackPoints V.W.toStack)) = Set.univ := by
    have h1 : closure ({e' q0} : Set (dmFiniteTypeProperStacks.points
        (ofAlgSpace (selectedCoarseDenseAffineOpen X V).1.left))) = Set.univ := by
      have h := e'.image_closure {q0}
      rw [hclq] at h
      simpa [Set.image_univ, (EquivLike.surjective e').range_eq] using h.symm
    have h2 : ec '' closure ({ξ₀} : Set (StackPoints V.W.toStack)) = Set.univ := by
      have h2' : ⇑ec '' closure ({ξ₀} : Set
            (dmFiniteTypeProperStacks.points (V.W.toStackOver X).X)) = Set.univ := by
        rw [ec.image_closure]
        have h4 : ⇑ec '' ({ξ₀} : Set
              (dmFiniteTypeProperStacks.points (V.W.toStackOver X).X))
            = {ec ξ₀} := Set.image_singleton
        have h3 : ec ξ₀ = e' q0 := by simp [hξdef]
        rw [h4, h3]
        exact h1
      exact h2'
    apply Set.eq_univ_of_forall
    intro a
    have ha : ec a ∈ ec '' closure ({ξ₀} : Set (StackPoints V.W.toStack)) := by
      rw [h2]; exact Set.mem_univ _
    obtain ⟨b, hb, hba⟩ := ha
    exact (EquivLike.injective ec hba ▸ hb)
  -- Lift `ξ₀` through the representable étale surjective atlas `p`.
  have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    refine ⟨hpEt.1, hpEt.2.1, fun T t => ?_⟩
    obtain ⟨R, πR, hπR⟩ := hpEt.2.2 T t
    exact ⟨R, πR, by letI := hπR; infer_instance⟩
  let A : SmoothAtlas V.W.toStack.toSchPseudofunctor :=
    ⟨U₀, p, hsmooth, hpSurj⟩
  obtain ⟨u₀, hu₀⟩ := smoothAtlas_pointOfScheme_surjective V.W.toStack A ξ₀
  have hu0 : StackPoints.ofScheme p u₀ = ξ₀ := by
    change dmFiniteTypeProperStacks.pointOfScheme V.W.toStack A.U A.map u₀ = ξ₀ at hu₀
    rwa [dmFiniteTypeProperStacks_pointOfScheme] at hu₀
  refine ⟨u₀, ?_, ?_⟩
  · rw [hu0]
    exact hξ
  · exact (congrArg (coarseOpenPointMap π) hu0).trans hcoarseξ

end HodgeAtoms.Stack
