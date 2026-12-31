module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.coarse_witness_shrink_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.coarse_complement_image_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.coarse_open_immersion_points_dense_range
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.stacks_086U_decent_dense_open_scheme

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A witness of the coarse degree `d` of `q` whose dense affine opens satisfy the preimage
containment on points: the inverse image under the coarse map `f` of the points of `B` is
contained in the points of `A`. Obtained from any coarse-degree witness by shrinking `B` to a
dense affine open disjoint from the image of the complement of `A` (the coarse map is proper
and finite and `W`, `V` have equal dimension, so that image is a proper closed subset) and
restricting `A` to the corresponding principal open; the function fields, and hence the
degree `d`, do not change. -/
@[blueprint "stack_generic_fiber_coarse_witness_preimage"]
theorem genericFibreCoarseWitnessPreimage {K : Type u} [Field K]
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
    (d : ℕ) (hd : HasCoarseDegree W V q d) :
    ∃ (A B : Scheme.{u}) (g : A ⟶ B)
      (_ : AlgebraicGeometry.IsIntegral A) (_ : AlgebraicGeometry.IsIntegral B) (_ : IsDominant g)
      (f : (selectedCoarseDenseAffineOpen S W).1 ⟶ (selectedCoarseDenseAffineOpen X V).1)
      (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
      (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj),
      (DenseRange (Points.map f.left.hom) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
          (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)) ∧
        IsAffine A ∧ Nonempty A ∧ IsAffine B ∧ Nonempty B ∧
        (@IsOpenImmersion).presheaf jA ∧ DenseRange (Points.map jA) ∧
        (@IsOpenImmersion).presheaf jB ∧ DenseRange (Points.map jB) ∧
        yoneda.map g ≫ jB = jA ≫ f.left.hom ∧
        (letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
          Module.finrank B.functionField A.functionField = d) ∧
        (Points.map f.left.hom) ⁻¹' Set.range (Points.map jB) ⊆
          Set.range (Points.map jA)) := by
  obtain ⟨A₀, B₀, g₀, hA₀int, hB₀int, hg₀dom, f, jA₀, jB₀, hfdense, hmodq, hAaff, hAne,
    hBaff, hBne, hjAopen, hjAdense, hjBopen, hjBdense, hsq, hdeg⟩ := hd
  haveI : AlgebraicGeometry.IsIntegral A₀ := hA₀int
  haveI : AlgebraicGeometry.IsIntegral B₀ := hB₀int
  haveI : IsDominant g₀ := hg₀dom
  obtain ⟨Z, hZclosed, hZgen, hZ⟩ := coarseComplementImageGeneric W V q hq hdense hdim hfin
    A₀ B₀ g₀ f jA₀ jB₀ hjAopen hjBopen hsq
  obtain ⟨A', B', g', hA'int, hB'int, hg'dom, iA, iB, hA'aff, hA'ne, hB'aff, hB'ne,
    hiAopen, hiBopen, hiAdom, hiBdom, hisq, hdisj, hpreA, hdeg'⟩ :=
    shrinkCoarseWitnessData g₀ hAaff hBaff hAne hBne Z hZclosed hZgen d hdeg
  haveI : IsOpenImmersion iA := hiAopen
  haveI : IsOpenImmersion iB := hiBopen
  have hjA'open : (@IsOpenImmersion).presheaf (yoneda.map iA ≫ jA₀) :=
    MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map_iff.mpr inferInstance) hjAopen
  have hjB'open : (@IsOpenImmersion).presheaf (yoneda.map iB ≫ jB₀) :=
    MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map_iff.mpr inferInstance) hjBopen
  have hjA'dense : DenseRange (Points.map (yoneda.map iA ≫ jA₀)) :=
    coarseOpenImmersion_points_denseRange W A' hA'int _ hjA'open
  have hjB'dense : DenseRange (Points.map (yoneda.map iB ≫ jB₀)) :=
    coarseOpenImmersion_points_denseRange V B' hB'int _ hjB'open
  have hsquare : yoneda.map g' ≫ (yoneda.map iB ≫ jB₀) =
      (yoneda.map iA ≫ jA₀) ≫ f.left.hom := by
    calc yoneda.map g' ≫ (yoneda.map iB ≫ jB₀)
        = yoneda.map (g' ≫ iB) ≫ jB₀ := by rw [← Category.assoc, ← Functor.map_comp]
      _ = yoneda.map (iA ≫ g₀) ≫ jB₀ := by rw [← hisq]
      _ = yoneda.map iA ≫ (yoneda.map g₀ ≫ jB₀) := by
          rw [Functor.map_comp, Category.assoc]
      _ = yoneda.map iA ≫ (jA₀ ≫ f.left.hom) := by rw [hsq]
      _ = (yoneda.map iA ≫ jA₀) ≫ f.left.hom := by rw [Category.assoc]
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
  have hpre : (Points.map f.left.hom) ⁻¹' Set.range (Points.map (yoneda.map iB ≫ jB₀)) ⊆
      Set.range (Points.map (yoneda.map iA ≫ jA₀)) := by
    intro x hx
    obtain ⟨ptB', hptB'⟩ := hx
    obtain ⟨y', hy'⟩ := schemePoint_surj B' ptB'
    have hxB₀ : Points.map f.left.hom x = Points.map jB₀ (schemePoint B₀ (iB y')) := by
      calc Points.map f.left.hom x = Points.map (yoneda.map iB ≫ jB₀) ptB' := hptB'.symm
        _ = Points.map (yoneda.map iB ≫ jB₀) (schemePoint B' y') := by rw [hy']
        _ = Points.map jB₀ (schemePoint B₀ (iB y')) := by
            rw [pointsMap_comp, schemePoint_map]
    have hxA₀range : x ∈ Set.range (Points.map jA₀) := by
      by_contra hxA
      exact hdisj y' (hZ x hxA (iB y') hxB₀)
    obtain ⟨ptA, hptA⟩ := hxA₀range
    obtain ⟨a, ha⟩ := schemePoint_surj A₀ ptA
    have hφ : Points.map f.left.hom x = Points.map jB₀ (schemePoint B₀ (g₀ a)) := by
      calc Points.map f.left.hom x = Points.map f.left.hom (Points.map jA₀ ptA) := by
            rw [hptA]
        _ = Points.map f.left.hom (Points.map jA₀ (schemePoint A₀ a)) := by rw [ha]
        _ = Points.map (jA₀ ≫ f.left.hom) (schemePoint A₀ a) := by rw [pointsMap_comp]
        _ = Points.map (yoneda.map g₀ ≫ jB₀) (schemePoint A₀ a) := by rw [hsq]
        _ = Points.map jB₀ (schemePoint B₀ (g₀ a)) := by
            rw [pointsMap_comp, schemePoint_map]
    have hga : g₀ a = iB y' := by
      have hinj := (isOpenEmbedding_pointsMap_of_presheaf_isOpenImmersion
        jB₀ hjBopen).injective
      exact (hinj (hxB₀.symm.trans hφ)).symm
    obtain ⟨a', ha'⟩ := hpreA a ⟨y', hga⟩
    refine ⟨schemePoint A' a', ?_⟩
    calc Points.map (yoneda.map iA ≫ jA₀) (schemePoint A' a')
        = Points.map jA₀ (schemePoint A₀ (iA a')) := by
          rw [pointsMap_comp, schemePoint_map]
      _ = Points.map jA₀ (schemePoint A₀ a) := by rw [ha']
      _ = Points.map jA₀ ptA := by rw [ha]
      _ = x := hptA
  exact ⟨A', B', g', hA'int, hB'int, hg'dom, f, yoneda.map iA ≫ jA₀, yoneda.map iB ≫ jB₀,
    hfdense, hmodq, hA'aff, hA'ne, hB'aff, hB'ne, hjA'open, hjA'dense, hjB'open, hjB'dense,
    hsquare, hdeg', hpre⟩

end HodgeAtoms.Stack
