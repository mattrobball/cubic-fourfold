module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.coarse_open_immersion_points_dense_range
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_agreement_coarse_open_point_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_points_dense_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Through a representable etale chart whose coarse image factors through a
dominant morphism to an integral scheme followed by a dense open immersion
into the selected coarse space, there is a field-valued point of the chart
representing the generic point of the integral closed substack: the range of
the chart on points is open (etale) and dense (the coarse composite is dense
and the coarse point map is a homeomorphism), so it contains the generic
point of the irreducible point space. -/
@[blueprint "generic_field_point_etale_coarse_chart"]
theorem genericFieldPoint_etaleCoarseChart {K : Type u} [Field K]
    {S : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (U A : Scheme.{u})
    (sW : U ⟶ A)
    (aW : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA) (hA : IsIntegral A)
    (hdsW : IsDominant sW)
    (haW : IsRepresentableWith (HoldsViaSome @Etale) aW)
    (hcoW : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aW.vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA)))) :
    ∃ (F : Type u) (_ : Field F)
      (tW : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) (schemeStack U)),
      closure {StackPoints.ofScheme (tW.vcomp aW) (IsLocalRing.closedPoint F)} =
        Set.univ := by
  classical
  have hopen : IsOpenMap (StackPoints.ofScheme aW) := by
    have hflat : IsRepresentableWith (HoldsViaSome
        (fun {V W : Scheme.{u}} (f : V ⟶ W) =>
          Flat f ∧ LocallyOfFinitePresentation f)) aW := by
      obtain ⟨h1, h2, h3⟩ := (isRepresentableWith_iff aW).mp haW
      refine (isRepresentableWith_iff aW).mpr ⟨h1, h2, fun T t => ?_⟩
      obtain ⟨R, hR⟩ := h3 T t
      obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
      have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      exact ⟨R, π, inferInstance, inferInstance⟩
    exact etaleAtlas_isOpenMap aW hflat
  have hdense : DenseRange (StackPoints.ofScheme aW) := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left)) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (StackOver.ofAlgSpace (selectedCoarseDenseAffineOpen S W).1).X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (StackOver.ofAlgSpace (selectedCoarseDenseAffineOpen S W).1).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver S).X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    obtain ⟨eA, heA⟩ := pointsAgreement_coarseOpenPointMap
      (selectedCoarseDenseAffineOpen S W).1.left
    obtain ⟨eC, heC⟩ := coarseMap_pointsHomeomorph_overBase (W.W.toStackOver S)
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.1
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.1
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.1
      (selectedCoarseDenseAffineOpen S W).1.left
      (selectedCoarseDenseAffineOpen S W).2.1.left
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.2.1
    have heCeq : ∀ z : StackPoints W.W.toStack,
        eC z = stackPointsMap (selectedCoarseDenseAffineOpen S W).2.1.left z := by
      intro z
      refine StackPoints.ind ?_ z
      rintro ⟨S', hS', x⟩
      exact (heC ⟨S', hS', x⟩).trans (stackPointsMap_mk _ _ _ _).symm
    obtain ⟨hmod⟩ := hcoW
    let ρ : StackInGroupoids.Hom (schemeStack U)
        (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left) :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA)
    have hmod2 : Pseudofunctor.StrongTrans.Modification
        ((schemeStackMap sW).vcomp (HodgeAtoms.Stack.ofPresheafHom jA)) ρ :=
      (Pseudofunctor.ofPresheafMapComp (yoneda.map sW) jA).inv.as
    have hkey : ∀ y : U, coarseOpenPointMap
        (selectedCoarseDenseAffineOpen S W).2.1.left
        (StackPoints.ofScheme aW y) =
        Points.map (yoneda.map sW ≫ jA) (schemePoint U y) := by
      intro y
      have stepA : eA (coarseOpenPointMap
            (selectedCoarseDenseAffineOpen S W).2.1.left
            (StackPoints.ofScheme aW y)) = StackPoints.ofScheme ρ y :=
        (heA _ _).trans ((stackPointsMap_ofScheme_comp _ _ _).trans
          (StackPoints.ofScheme_eq_of_modification hmod y))
      have hspec : coarseOpenPointMap (HodgeAtoms.Stack.ofPresheafHom jA)
          (StackPoints.ofScheme (schemeStackMap sW) y) =
          Points.map jA (schemePoint A (sW y)) := by
        simp only [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk,
          coarseOpenPointMap, ← StackPoints.mk_eq_quot_mk, StackPoints.lift_mk,
          schemePoint_eq, Points.map_mk]
        apply Points.sound
        refine ⟨Spec (U.residueField y),
          ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
          Spec.map (sW.residueFieldMap y), ?_⟩
        simp [schemeStackMap_def, pt]
        show (ConcreteCategory.hom (jA.app (op (Spec (U.residueField y)))))
            (U.fromSpecResidueField y ≫ sW) =
          (ConcreteCategory.hom
            ((selectedCoarseDenseAffineOpen S W).fst.left.obj.map
              (Spec.map (sW.residueFieldMap y)).op))
            ((ConcreteCategory.hom (jA.app (op (Spec (A.residueField (sW y))))))
              (A.fromSpecResidueField (sW y)))
        rw [← jA.naturality_apply]
        simp [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
      have stepB : StackPoints.ofScheme ρ y =
          eA (Points.map (yoneda.map sW ≫ jA) (schemePoint U y)) :=
        (((stackPointsMap_ofScheme_comp _ _ _).trans
          (StackPoints.ofScheme_eq_of_modification hmod2 y)).symm).trans
        ((heA _ _).symm.trans (congrArg eA
          ((hspec).trans
            ((congrArg (Points.map jA) (schemePoint_map sW y).symm).trans
              (pointsMap_comp _ _ _).symm))))
      exact eA.injective (stepA.trans stepB)
    have hdenseA : DenseRange (Points.map (yoneda.map sW ≫ jA)) := by
      have hs : DenseRange (Points.map (yoneda.map sW)) :=
        (schemePointsDenseRange_iff sW).mpr hdsW.denseRange
      have hj : DenseRange (Points.map jA) :=
        coarseOpenImmersion_points_denseRange W A hA jA hjA
      have hcomp : Points.map (yoneda.map sW ≫ jA) =
          Points.map jA ∘ Points.map (yoneda.map sW) :=
        funext fun x => pointsMap_comp _ _ _
      rw [hcomp]
      exact hj.comp hs (pointsMap_continuous jA)
    have hsurj : Function.Surjective (schemePoint U) := by
      intro p
      induction p using Points.ind with
      | mk a =>
        have hne : Nonempty a.S := by
          obtain ⟨K, hK, ⟨e⟩⟩ := a.isSpecOfField
          letI : Field K := hK.toField
          let e : a.S ≅ Spec (CommRingCat.of K) := e
          exact ⟨e.inv default⟩
        let z : a.S := Classical.choice hne
        let v : a.S ⟶ U := a.x
        refine ⟨v z, ?_⟩
        rw [schemePoint]
        apply Points.sound
        refine ⟨Spec (a.S.residueField z),
          ⟨a.S.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          Spec.map (v.residueFieldMap z), a.S.fromSpecResidueField z, ?_⟩
        change Spec.map (v.residueFieldMap z) ≫ U.fromSpecResidueField (v z) =
          a.S.fromSpecResidueField z ≫ v
        exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField v z
    have hdenseU : DenseRange
        (fun y : U => Points.map (yoneda.map sW ≫ jA) (schemePoint U y)) := by
      show DenseRange (Points.map (yoneda.map sW ≫ jA) ∘ schemePoint U)
      rw [DenseRange, hsurj.range_comp]
      exact hdenseA
    have hdenseStack : DenseRange
        (fun y : U => stackPointsMap (selectedCoarseDenseAffineOpen S W).2.1.left
          (StackPoints.ofScheme aW y)) := by
      have heq : (fun y : U => stackPointsMap
            (selectedCoarseDenseAffineOpen S W).2.1.left
            (StackPoints.ofScheme aW y)) =
          eA ∘ (fun y : U => Points.map (yoneda.map sW ≫ jA)
            (schemePoint U y)) :=
        funext fun y => (heA _ _).symm.trans (congrArg eA (hkey y))
      rw [heq]
      exact eA.surjective.denseRange.comp hdenseU eA.continuous
    have hdenseC : DenseRange
        (fun y : U => eC (StackPoints.ofScheme aW y)) := by
      have heq : (fun y : U => eC (StackPoints.ofScheme aW y)) =
          (fun y : U => stackPointsMap (selectedCoarseDenseAffineOpen S W).2.1.left
            (StackPoints.ofScheme aW y)) :=
        funext fun y => heCeq _
      rw [heq]
      exact hdenseStack
    have heq2 : (fun y : U => StackPoints.ofScheme aW y) =
        eC.symm ∘ (fun y : U => eC (StackPoints.ofScheme aW y)) :=
      funext fun y => (eC.symm_apply_apply _).symm
    show DenseRange (fun y : U => StackPoints.ofScheme aW y)
    rw [heq2]
    exact eC.symm.surjective.denseRange.comp hdenseC eC.symm.continuous
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  obtain ⟨η, hη⟩ := integral_points_generic W
  have hη' : @closure (StackPoints W.W.toStack)
      (StackPoints.instTopologicalSpace _) {η} = Set.univ := hη
  have hmem : η ∈ Set.range (StackPoints.ofScheme aW) := by
    have hopenRange : IsOpen (Set.range (StackPoints.ofScheme aW)) := by
      have h := hopen Set.univ isOpen_univ
      rwa [Set.image_univ] at h
    have hne : (Set.range (StackPoints.ofScheme aW)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcl := hdense.closure_range
      rw [hempty, closure_empty] at hcl
      have hmemη : η ∈ (∅ : Set (StackPoints W.W.toStack)) :=
        hcl.symm ▸ Set.mem_univ η
      exact hmemη
    by_contra hnot
    have hsub : @closure (StackPoints W.W.toStack)
        (StackPoints.instTopologicalSpace _) {η} ⊆
        (Set.range (StackPoints.ofScheme aW))ᶜ :=
      closure_minimal (Set.singleton_subset_iff.mpr hnot)
        hopenRange.isClosed_compl
    rw [hη'] at hsub
    obtain ⟨w, hw⟩ := hne
    exact hsub (Set.mem_univ w) hw
  obtain ⟨x, hx⟩ := hmem
  refine ⟨↥(U.residueField x), inferInstance,
    schemeStackMap (U.fromSpecResidueField x), ?_⟩
  have heq : StackPoints.ofScheme
      ((schemeStackMap (U.fromSpecResidueField x)).vcomp aW)
      (IsLocalRing.closedPoint ↥(U.residueField x)) = η :=
    (StackPoints.ofScheme_precomp aW (U.fromSpecResidueField x) _).trans
      ((congrArg (StackPoints.ofScheme aW)
        (Scheme.fromSpecResidueField_apply x _)).trans hx)
  rw [heq]
  exact hη'

end HodgeAtoms.Stack
