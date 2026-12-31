module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data.atlas_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas.elim.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.image_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_fibre_reflect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cone_factor
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api

public section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

variable {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {b : StackInGroupoids.Hom X (schemeStack Base)} {P : CotangentNormalSheafCharts p b}

private theorem atlas_mem_iff_native (loc : RelativeConeLocalInclusions P)
    (c : RelativeConeEmbeddingChart p) :
    letI := c.isClosedImmersion
    let A := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X
    let i := (MorphismProperty.Over.forget _ _ c.U).map c.i.normalConeToNormalSheafOver
    ∀ (T : Scheme.{0}) (t : T ⟶ A.left),
      (saturatedImage (loc.j c).φ).prop ⟨op T⟩ (((P.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
        (((P.atlas c).app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩)) ↔
      ∃ z : T ⟶ (Over.mk c.i.normalConeToBase).left, z ≫ i.left = t := by
  have := c.isClosedImmersion
  intro A i
  obtain ⟨j, -, hj, hm⟩ := loc.exists_atlas_mem_iff c
  let C := Over.mk c.i.normalConeToBase
  have eq : j = i := by
    have h := (hj C (𝟙 C)).trans ((congrArg _
      (relativeSpecSymmetricAlgebraHomAddEquiv_apply c.i.conormal C (𝟙 C ≫ i))).trans
      (relativeSpecSymmetricAlgebraPullbackHomEquiv_apply c.i.conormal C (𝟙 C ≫ i)).symm)
    simpa only [Category.id_comp] using
      (relativeSpecSymmetricAlgebraPullbackHomEquiv c.i.conormal C).injective h
  subst j
  exact hm

/-- A smooth surjective map to the base change of the coarse cone identifies
its inverse image in the finer normal fibre, via the conormal atlas squares. -/
@[blueprint "HodgeAtoms.Stack.RelativeConeLocalInclusions.image_eq_of_smooth_atlas_transition"]
theorem RelativeConeLocalInclusions.image_eq_of_smooth_atlas_transition
    (loc : RelativeConeLocalInclusions P) (c : RelativeConeEmbeddingChart p)
    (l : RelativeConeChartLift (p := p) c.toSource)
    (g : StackInGroupoids.Hom (P.quotient c).X (P.quotient l.chart).X)
    (sq : (P.equivariant c).φ ≫ coneNormalOver P.projection l ≅ g ≫ (P.equivariant l.chart).φ) :
    letI := c.isClosedImmersion
    letI := l.chart.isClosedImmersion
    let A := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X
    let B := ((relativeSpecSymmetricAlgebraAddGrp l.chart.U).obj (op l.chart.i.conormal)).X
    let C := Over.mk c.i.normalConeToBase
    let D := Over.mk l.chart.i.normalConeToBase
    let i := (MorphismProperty.Over.forget _ _ l.chart.U).map l.chart.i.normalConeToNormalSheafOver
    let j := (MorphismProperty.Over.forget _ _ c.U).map c.i.normalConeToNormalSheafOver
    ∀ (m : A.left ⟶ B.left), m ≫ B.hom = A.hom ≫ l.map →
    (P.atlas c ≫ g ≅ schemeStackMap m ≫ P.atlas l.chart) →
    ∀ (α : C ⟶ (Over.pullback l.map).obj D), Smooth α.left → Surjective α.left →
    j.left ≫ m = α.left ≫ pullback.fst D.hom l.map ≫ i.left →
    saturatedImage (loc.j c).φ =
      inverseImage (coneNormalOver P.projection l) (saturatedImage (loc.j l.chart).φ) := by
  have := c.isClosedImmersion
  have := l.chart.isClosedImmersion
  intro A B C D i j m hm atlas α hsm hsur hsq
  have hj : AlgebraicGeometry.IsClosedImmersion j.left := by
    change AlgebraicGeometry.IsClosedImmersion c.i.normalConeToNormalSheafOver.left
    rw [Scheme.Hom.normalConeToNormalSheafOver_left]
    infer_instance
  have fiber (T : Scheme.{0}) (t : T ⟶ A.left) (z : T ⟶ C.left)
      (hb : t ≫ A.hom = z ≫ C.hom) (he : t ≫ m = z ≫ j.left ≫ m) :
      ∃ z' : T ⟶ C.left, z' ≫ j.left = t := by
    let a := P.atlas c ≫ (P.equivariant c).φ
    let Xₜ := LocallyDiscrete.mk (op T)
    let pt (s : T ⟶ A.left) := (a.app Xₜ).toFunctor.obj ⟨⟨s⟩⟩
    have base (s : T ⟶ A.left) : (pt s).snd.down.as = s ≫ A.hom := by
      obtain ⟨φ, hφ⟩ := isConormalQuotientAtlas_exists _ _ _ (P.atlasModel c)
      let e := (P.equivariant c).overX
      have i₁ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e Xₜ)).app
        (((P.atlas c).app Xₜ).toFunctor.obj ⟨⟨s⟩⟩)
      have i₂ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hφ.overBase.some Xₜ)).app ⟨⟨s⟩⟩
      exact (Discrete.eq_of_hom i₁.hom).trans
        ((congrArg (fun f => ((f.app Xₜ).toFunctor.obj
          (((P.atlas c).app Xₜ).toFunctor.obj ⟨⟨s⟩⟩)).down.as) (Over.w φ)).symm.trans
          (Discrete.eq_of_hom i₂.hom))
    let F := ((coneNormalOver P.projection l).app Xₜ).toFunctor
    let iso (s : T ⟶ A.left) : F.obj (pt s) ≅
        ((P.equivariant l.chart).φ.app Xₜ).toFunctor.obj
          (((P.atlas l.chart).app Xₜ).toFunctor.obj ⟨⟨s ≫ m⟩⟩) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq Xₜ)).app
        (((P.atlas c).app Xₜ).toFunctor.obj ⟨⟨s⟩⟩) ≪≫
      ((P.equivariant l.chart).φ.app Xₜ).toFunctor.mapIso
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp atlas Xₜ)).app ⟨⟨s⟩⟩)
    have hbase : (pt t).snd = (pt (z ≫ j.left)).snd := by
      apply ULift.ext
      apply Discrete.ext
      have hjw : j.left ≫ A.hom = C.hom := Over.w j
      rw [base, base, Category.assoc, hjw, hb]
    have he' : t ≫ m = (z ≫ j.left) ≫ m := he.trans (Category.assoc _ _ _).symm
    have e : F.obj (pt t) ≅ F.obj (pt (z ≫ j.left)) :=
      iso t ≪≫ eqToIso (by rw [he']) ≪≫ (iso _).symm
    obtain ⟨e'⟩ := normalFibreRestriction_reflectsIso P.projection l _ _ hbase e
    have : (saturatedImage (loc.j c).φ).IsClosedUnderIsomorphisms :=
      ⟨fun T => by rw [saturatedImage_prop]; infer_instance⟩
    exact (atlas_mem_iff_native loc c T t).mp
      (((saturatedImage (loc.j c).φ).prop Xₜ).prop_of_iso e'.symm
        ((atlas_mem_iff_native loc c T _).mpr ⟨z, rfl⟩))
  apply loc.image_eq_of_atlas_transition c l.chart _ g sq m atlas
  intro T t
  exact (atlas_mem_iff_native loc c T t).trans
    ((coneFactor_iff_of_smooth l.map i j m hm α hsq fiber T t).trans
      (atlas_mem_iff_native loc l.chart T _).symm)

end HodgeAtoms.Stack
