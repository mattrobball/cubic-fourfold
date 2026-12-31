module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_embedding.cone_map

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Scheme-theoretic vanishing of the coordinate tests membership in the zero fibre. -/
theorem StackDeformationSpace.mem_zero_chart_iff {B : Scheme.{u}} {W Z : StackOver B}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w)
    {A T : Scheme.{u}} (b : T ⟶ B) (d : A ⟶ 𝔸(PUnit.{u + 1}; T))
    (a : StackInGroupoids.Hom (schemeStack A) D.total.X)
    (ha : a.vcomp D.parameter = schemeStackMap (d ≫ AffineSpace.map PUnit.{u + 1} b))
    {P : Scheme.{u}} (g : P ⟶ A) :
    D.zero.objects.prop ⟨op P⟩ ((a.app ⟨op P⟩).toFunctor.obj (schemePt g)) ↔
      (g ≫ d).appTop (AffineSpace.coord T PUnit.unit) = 0 := by
  let y := (a.app ⟨op P⟩).toFunctor.obj (schemePt g)
  let q := g ≫ d ≫ AffineSpace.map PUnit.{u + 1} b
  let z := AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 B) fun _ => 0
  have he : (D.parameter.app ⟨op P⟩).toFunctor.obj y = schemePt q := by
    change ((a.vcomp D.parameter).app ⟨op P⟩).toFunctor.obj (schemePt g) = _
    rw [ha, schemeStackMap_obj_schemePt]
  have hc : q.appTop (AffineSpace.coord B PUnit.unit) =
      (g ≫ d).appTop (AffineSpace.coord T PUnit.unit) := by
    dsimp only [q]
    rw [← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.map_appTop_coord]
  rw [← hc]
  constructor
  · intro hy
    let x : (D.zero.toStackOver D.total).X.toSchPseudofunctor.obj ⟨op P⟩ := ⟨y, hy⟩
    obtain ⟨e⟩ := D.zero_isFibre.twoCell
    have h : Nonempty (((schemeStackMap z).app ⟨op P⟩).toFunctor.obj
        (((D.zero.toStackOver D.total).toBase.app ⟨op P⟩).toFunctor.obj x) ≅
        (D.parameter.app ⟨op P⟩).toFunctor.obj y) :=
      ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op P⟩)).app x⟩
    rw [he] at h
    generalize ((D.zero.toStackOver D.total).toBase.app ⟨op P⟩).toFunctor.obj x = u at h
    obtain ⟨⟨v⟩⟩ := u
    rw [← schemePt_eq_mk v, schemeStackMap_obj_schemePt, schemePt_eq_mk, schemePt_eq_mk] at h
    have hv : v ≫ z = q := Discrete.eq_of_hom h.some.hom
    rw [← hv, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      show z.appTop (AffineSpace.coord B PUnit.unit) = 0 from
        AffineSpace.homOfVector_appTop_coord _ _ _, map_zero]
  · intro h
    let v := q ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)
    have hv : v ≫ z = q := by
      apply AffineSpace.hom_ext
      · rw [Category.assoc, AffineSpace.homOfVector_over, Category.comp_id]
      · intro j
        cases j
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
          map_zero, h]
    have hq : ((schemeStackMap z).app ⟨op P⟩).toFunctor.obj (schemePt v) =
        (D.parameter.app ⟨op P⟩).toFunctor.obj y := by
      rw [he, schemeStackMap_obj_schemePt, hv]
    obtain ⟨x, ⟨e⟩⟩ := D.exists_zero_lift P y (schemePt v) ⟨eqToIso hq⟩
    have := D.zero.isClosedUnderIsomorphisms
    exact (D.zero.objects.prop ⟨op P⟩).prop_of_iso e x.property

end HodgeAtoms.Stack
