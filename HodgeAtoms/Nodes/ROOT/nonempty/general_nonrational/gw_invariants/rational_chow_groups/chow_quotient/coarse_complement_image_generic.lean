module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.coarse_open_immersion_points_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.coarse_points_map_closure_singleton_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.selected_coarse_points_dim_lt_top
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.selected_coarse_space_points_noetherian_irreducible
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.stacks_086U_decent_dense_open_scheme
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_points_quasisober
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space_public.integral_coarse_moduli_space
import TauCeti.Topology.KrullDimension.Image
import TauCeti.Topology.KrullDimension.Irreducible

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The image under the coarse map `f` of the complement of the dense open `A₀` in the
selected coarse space of `W` meets the dense open `B₀` only in a proper closed subset of
`B₀`: the generic point of `B₀` is not in that image. Here `q` is proper with dense
field-point image and representably finite, and `W`, `V` have equal dimension, so the
coarse map is finite and the image of the complement, a proper closed subset of the
coarse space of `W`, is a proper closed subset of the coarse space of `V`.
Step of `genericFibreCoarseWitnessPreimage`. -/
@[blueprint "coarse_complement_image_generic"]
theorem coarseComplementImageGeneric {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hdim : W.dimension = V.dimension)
    (hfin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      q.left)
    (A₀ B₀ : Scheme.{u}) [IsIntegral A₀] [IsIntegral B₀] (g₀ : A₀ ⟶ B₀) [IsDominant g₀]
    (f : (selectedCoarseDenseAffineOpen S W).1 ⟶ (selectedCoarseDenseAffineOpen X V).1)
    (jA₀ : yoneda.obj A₀ ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB₀ : yoneda.obj B₀ ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjA₀open : (@IsOpenImmersion).presheaf jA₀)
    (hjB₀open : (@IsOpenImmersion).presheaf jB₀)
    (hsq : yoneda.map g₀ ≫ jB₀ = jA₀ ≫ f.left.hom) :
    ∃ Z : Set B₀, IsClosed Z ∧ genericPoint B₀ ∉ Z ∧
      ∀ x : Points (selectedCoarseDenseAffineOpen S W).1.left.obj,
        x ∉ Set.range (Points.map jA₀) →
        ∀ y : B₀, Points.map f.left.hom x = Points.map jB₀ (schemePoint B₀ y) → y ∈ Z := by
  classical
  haveI : IrreducibleSpace (Points (selectedCoarseDenseAffineOpen S W).1.left.obj) :=
    (selectedCoarseSpace_points_noetherian_irreducible S W).2
  haveI : IrreducibleSpace (Points (selectedCoarseDenseAffineOpen X V).1.left.obj) :=
    (selectedCoarseSpace_points_noetherian_irreducible X V).2
  haveI : TopologicalSpace.NoetherianSpace
      (Points (selectedCoarseDenseAffineOpen S W).1.left.obj) :=
    (selectedCoarseSpace_points_noetherian_irreducible S W).1
  haveI : QuasiSober (Points (selectedCoarseDenseAffineOpen S W).1.left.obj) :=
    decent_points_quasisober _
      (integral_coarse_moduli_space S W _
        ⟨(selectedCoarseDenseAffineOpen S W).2.2.2.2.1,
          (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.1,
          (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.1,
          (selectedCoarseDenseAffineOpen S W).2.1.left,
          (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.2.1⟩).1
  have hjAdense : DenseRange (Points.map jA₀) :=
    coarseOpenImmersion_points_denseRange W A₀ inferInstance jA₀ hjA₀open
  have hjBdense : DenseRange (Points.map jB₀) :=
    coarseOpenImmersion_points_denseRange V B₀ inferInstance jB₀ hjB₀open
  have schemePoint_surj : ∀ (T : Scheme.{u}) (p : Points (yoneda.obj T)),
      ∃ x : T, schemePoint T x = p := by
    intro T p
    refine Points.ind (fun fp => ?_) p
    obtain ⟨K, hK, ⟨e⟩⟩ := fp.isSpecOfField
    let _ := hK.toField
    let e : fp.S ≅ Spec (CommRingCat.of K) := e
    let s0 : fp.S := e.inv default
    let φ : fp.S ⟶ T := fp.x
    refine ⟨φ s0, Points.sound ⟨Spec (fp.S.residueField s0),
      ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map (φ.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ s0
  have hgen : ∀ {F : SchemePresheaf.{u}} {U : Scheme.{u}} [IsIntegral U]
      (j : yoneda.obj U ⟶ F) (hj : (@IsOpenImmersion).presheaf j)
      (hdense : DenseRange (Points.map j)),
      closure ({Points.map j (schemePoint U (genericPoint U))} : Set (Points F)) =
        Set.univ := by
    intro F U _ j hj hdense
    have hφcont : Continuous (fun a : U => Points.map j (schemePoint U a)) :=
      (isOpenEmbedding_pointsMap_of_presheaf_isOpenImmersion j hj).continuous
    have hrange : Set.range (fun a : U => Points.map j (schemePoint U a)) ⊆
        closure ({Points.map j (schemePoint U (genericPoint U))} : Set (Points F)) := by
      rintro _ ⟨a, rfl⟩
      rw [← specializes_iff_mem_closure]
      exact (genericPoint_specializes a).map hφcont
    have hrangeEq : Set.range (fun a : U => Points.map j (schemePoint U a)) =
        Set.range (Points.map j) := by
      ext z
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨schemePoint U a, rfl⟩
      · rintro ⟨p, rfl⟩
        obtain ⟨a, ha⟩ := schemePoint_surj U p
        exact ⟨a, by
          show Points.map j (schemePoint U a) = Points.map j p
          rw [ha]⟩
    have hsub : closure (Set.range (Points.map j)) ⊆
        closure ({Points.map j (schemePoint U (genericPoint U))} : Set (Points F)) := by
      rw [← hrangeEq]
      have h1 := closure_mono hrange
      rwa [closure_closure] at h1
    rw [hdense.closure_range] at hsub
    exact Set.eq_univ_of_univ_subset hsub
  have hηVgen : closure ({Points.map jB₀ (schemePoint B₀ (genericPoint B₀))} :
      Set (Points (selectedCoarseDenseAffineOpen X V).1.left.obj)) = Set.univ :=
    hgen jB₀ hjB₀open hjBdense
  set C : Set (Points (selectedCoarseDenseAffineOpen S W).1.left.obj) :=
    (Set.range (Points.map jA₀))ᶜ with hCdef
  have hCclosed : IsClosed C :=
    isClosed_compl_iff.mpr (presheafOpen_range_isOpen jA₀ hjA₀open)
  have hCne : C ≠ Set.univ := by
    intro h
    have hmem : Points.map jA₀ (schemePoint A₀ (genericPoint A₀)) ∈ C := by
      rw [h]
      exact Set.mem_univ _
    exact hmem ⟨schemePoint A₀ (genericPoint A₀), rfl⟩
  have hdimMW : topologicalKrullDim
        (Points (selectedCoarseDenseAffineOpen S W).1.left.obj) = W.dimension :=
    (selectedCoarseDenseAffineOpen_dimension_eq_points S W).symm.trans
      (coarseDenseAffineDimension S W)
  have hdimMV : topologicalKrullDim
        (Points (selectedCoarseDenseAffineOpen X V).1.left.obj) = V.dimension :=
    (selectedCoarseDenseAffineOpen_dimension_eq_points X V).symm.trans
      (coarseDenseAffineDimension X V)
  have hfinMW : topologicalKrullDim
        (Points (selectedCoarseDenseAffineOpen S W).1.left.obj) ≠ ⊤ :=
    ne_of_lt (selectedCoarsePointsDimLtTop W)
  have hCdim_ne : topologicalKrullDim C ≠ ⊤ := by
    have hle : topologicalKrullDim C ≤
        topologicalKrullDim (Points (selectedCoarseDenseAffineOpen S W).1.left.obj) :=
      Topology.IsInducing.subtypeVal.topologicalKrullDim_le
    exact ne_top_of_le_ne_top hfinMW hle
  have hClt : topologicalKrullDim C <
      topologicalKrullDim (Points (selectedCoarseDenseAffineOpen S W).1.left.obj) :=
    hCclosed.topologicalKrullDim_lt hCne hCdim_ne
  have himg : topologicalKrullDim
        (closure ((Points.map f.left.hom) '' C)) ≤ topologicalKrullDim C := by
    have h := TauCeti.topologicalKrullDim_closure_image_le_of_singleton
      (pointsMap_continuous f.left.hom) C
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      (fun x _ => coarsePointsMapClosureSingletonLe W V f x)
      (fun i => by
        haveI : QuasiSober (closure C) :=
          isClosed_closure.isClosedEmbedding_subtypeVal.quasiSober
        exact QuasiSober.sober i.property.1
          (isClosed_of_mem_irreducibleComponents _ i.property))
    rwa [hCclosed.closure_eq] at h
  have hlt : topologicalKrullDim
        (closure ((Points.map f.left.hom) '' C)) <
      topologicalKrullDim (Points (selectedCoarseDenseAffineOpen X V).1.left.obj) :=
    himg.trans_lt (hClt.trans_eq (hdimMW.trans (hdim.trans hdimMV.symm)))
  have hgenNotMem : Points.map jB₀ (schemePoint B₀ (genericPoint B₀)) ∉
      closure ((Points.map f.left.hom) '' C) := by
    intro hmem
    have hsub : closure ({Points.map jB₀ (schemePoint B₀ (genericPoint B₀))} :
        Set (Points (selectedCoarseDenseAffineOpen X V).1.left.obj)) ⊆
        closure ((Points.map f.left.hom) '' C) := by
      have h1 := closure_mono (Set.singleton_subset_iff.mpr hmem)
      rwa [closure_closure] at h1
    rw [hηVgen] at hsub
    have huniv : closure ((Points.map f.left.hom) '' C) = Set.univ :=
      Set.eq_univ_of_univ_subset hsub
    rw [huniv] at hlt
    rw [show topologicalKrullDim
          (Set.univ : Set (Points (selectedCoarseDenseAffineOpen X V).1.left.obj)) =
        topologicalKrullDim
          (Points (selectedCoarseDenseAffineOpen X V).1.left.obj) from
      IsHomeomorph.topologicalKrullDim_eq Subtype.val
        (by rw [← Homeomorph.Set.univ_apply]
            exact (Homeomorph.Set.univ _).isHomeomorph)] at hlt
    exact lt_irrefl _ hlt
  refine ⟨(fun y : B₀ => Points.map jB₀ (schemePoint B₀ y)) ⁻¹'
      closure ((Points.map f.left.hom) '' C), ?_, ?_, ?_⟩
  · exact isClosed_closure.preimage
      (isOpenEmbedding_pointsMap_of_presheaf_isOpenImmersion jB₀ hjB₀open).continuous
  · intro hmem
    exact hgenNotMem hmem
  · intro x hx y hxy
    have hxC : x ∈ C := hx
    show Points.map jB₀ (schemePoint B₀ y) ∈
      closure ((Points.map f.left.hom) '' C)
    rw [← hxy]
    exact subset_closure ⟨x, hxC, rfl⟩

end HodgeAtoms.Stack
