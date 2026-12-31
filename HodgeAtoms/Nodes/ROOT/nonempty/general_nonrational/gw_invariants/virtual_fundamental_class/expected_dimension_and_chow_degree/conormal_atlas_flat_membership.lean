module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data.atlas_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.flat_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.affine_flat

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
  {pX : StackInGroupoids.Hom X (schemeStack Base)} {model : CotangentNormalSheafCharts p pX}

/-- Membership on the atlas is factorization through the native degree-one morphism,
expressed on the scheme over the chart source. -/
theorem RelativeConeLocalInclusions.atlas_mem_iff_degreeOne
    (incl : RelativeConeLocalInclusions model) (c : RelativeConeEmbeddingChart p) :
    letI := c.isClosedImmersion
    ∀ (T : Over c.U) (t : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X),
      (saturatedImage (incl.j c).φ).prop ⟨op T.left⟩
        (((model.equivariant c).φ.app ⟨op T.left⟩).toFunctor.obj
          (((model.atlas c).app ⟨op T.left⟩).toFunctor.obj (ULift.up (Discrete.mk t.left)))) ↔
      ∃ z : T ⟶ Over.mk c.i.normalConeToBase,
        relativeSpecSymmetricAlgebraPullbackHomEquiv c.i.conormal T
            (z ≫ (MorphismProperty.Over.forget _ _ c.U).map c.i.normalConeToNormalSheafOver) =
          relativeSpecSymmetricAlgebraPullbackHomEquiv c.i.conormal T t := by
  have := c.isClosedImmersion
  intro T t
  obtain ⟨i, -, hi, hm⟩ := incl.exists_atlas_mem_iff c
  have native (z : T ⟶ Over.mk c.i.normalConeToBase) :
      relativeSpecSymmetricAlgebraPullbackHomEquiv c.i.conormal T (z ≫ i) =
        relativeSpecSymmetricAlgebraPullbackHomEquiv c.i.conormal T
          (z ≫ (MorphismProperty.Over.forget _ _ c.U).map c.i.normalConeToNormalSheafOver) := by
    refine (hi T z).trans ?_
    refine Eq.trans ?_ (relativeSpecSymmetricAlgebraPullbackHomEquiv_apply c.i.conormal T
      (z ≫ (MorphismProperty.Over.forget _ _ c.U).map c.i.normalConeToNormalSheafOver)).symm
    exact congrArg _ (relativeSpecSymmetricAlgebraHomAddEquiv_apply c.i.conormal T
      (z ≫ (MorphismProperty.Over.forget _ _ c.U).map c.i.normalConeToNormalSheafOver))
  refine (hm T.left t.left).trans ?_
  constructor
  · rintro ⟨x, hx⟩
    let z : T ⟶ Over.mk c.i.normalConeToBase := Over.homMk x (by
      exact (congrArg (x ≫ ·) (Over.w i).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hx).trans (Over.w t))))
    have he : z ≫ i = t := Over.OverMorphism.ext hx
    exact ⟨z, (native z).symm.trans (congrArg
      (relativeSpecSymmetricAlgebraPullbackHomEquiv c.i.conormal T) he)⟩
  · rintro ⟨z, hz⟩
    have he : z ≫ i = t :=
      (relativeSpecSymmetricAlgebraPullbackHomEquiv c.i.conormal T).injective ((native z).trans hz)
    exact ⟨z.left, congrArg (fun f => f.left) he⟩

/-- Matched conormal functionals have equivalent cone membership after flat
base change of the ambient embedding. -/
theorem RelativeConeLocalInclusions.atlas_mem_iff_flat
    {Base' : Scheme.{0}} {X' S' : StackInGroupoids.{0}} {p' : StackInGroupoids.Hom X' S'}
    {pX' : StackInGroupoids.Hom X' (schemeStack Base')}
    {model' : CotangentNormalSheafCharts p' pX'}
    (incl : RelativeConeLocalInclusions model) (incl' : RelativeConeLocalInclusions model')
    (c : RelativeConeEmbeddingChart p) (d : RelativeConeEmbeddingChart p')
    {g : d.U ⟶ c.U} {r : d.P ⟶ c.P} [Flat r] (sq : IsPullback d.i g r c.i) :
    letI := c.isClosedImmersion
    letI := d.isClosedImmersion
    ∀ (T : Over d.U)
      (t : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp d.U).obj (op d.i.conormal)).X)
      (s : (Over.map g).obj T ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X),
      relativeSpecSymmetricAlgebraPullbackHomEquiv c.i.conormal ((Over.map g).obj T) s =
        (Scheme.Modules.pullbackComp T.hom g).inv.app c.i.conormal.obj ≫
          (Scheme.Modules.pullback T.hom).map (conormalCartesianMap sq) ≫
            relativeSpecSymmetricAlgebraPullbackHomEquiv d.i.conormal T t →
      ((saturatedImage (incl'.j d).φ).prop ⟨op T.left⟩
        (((model'.equivariant d).φ.app ⟨op T.left⟩).toFunctor.obj
          (((model'.atlas d).app ⟨op T.left⟩).toFunctor.obj (ULift.up (Discrete.mk t.left)))) ↔
       (saturatedImage (incl.j c).φ).prop ⟨op T.left⟩
        (((model.equivariant c).φ.app ⟨op T.left⟩).toFunctor.obj
          (((model.atlas c).app ⟨op T.left⟩).toFunctor.obj (ULift.up (Discrete.mk s.left))))) := by
  have := c.isClosedImmersion
  have := d.isClosedImmersion
  intro T t s hs
  obtain ⟨q, hq, hc⟩ := exists_normalCone_flat_comparison sq
  refine (incl'.atlas_mem_iff_degreeOne d T t).trans (Iff.trans ?_
    (incl.atlas_mem_iff_degreeOne c ((Over.map g).obj T) s).symm)
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨(Over.map g).map z ≫ q, (hc T z).trans ?_⟩
    rw [hz, hs]
  · rintro ⟨y, hy⟩
    have hw : y.left ≫ c.i.normalConeToBase = T.hom ≫ g := Over.w y
    let z : T ⟶ Over.mk d.i.normalConeToBase :=
      Over.homMk (hq.lift y.left T.hom hw) (hq.lift_snd _ _ _)
    have he : (Over.map g).map z ≫ q = y := Over.OverMorphism.ext (hq.lift_fst _ _ _)
    have h := hc T z
    rw [he, hy, hs] at h
    have hIso : IsIso (conormalCartesianMap sq) := HodgeAtoms.conormalCartesianMap_isIso_of_flat sq
    have hMap : IsIso ((Scheme.Modules.pullback T.hom).map (conormalCartesianMap sq)) :=
      (Scheme.Modules.pullback T.hom).map_isIso (conormalCartesianMap sq)
    have hComp : IsIso ((Scheme.Modules.pullbackComp T.hom g).inv.app c.i.conormal.obj) :=
      NatIso.inv_app_isIso (Scheme.Modules.pullbackComp T.hom g) c.i.conormal.obj
    refine ⟨z, ?_⟩
    exact (cancel_epi ((Scheme.Modules.pullback T.hom).map (conormalCartesianMap sq))).mp
      ((cancel_epi ((Scheme.Modules.pullbackComp T.hom g).inv.app c.i.conormal.obj)).mp h.symm)

end HodgeAtoms.Stack
