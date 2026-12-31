module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_pair
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsConormalChartCompatible
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_projection_map
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Give the ambient chart its ground field structure. -/
theorem regularSpecialization_overChart {K : Type} [Field K]
    {B Y : StackOver (Spec (.of K))} {d : ℤ}
    (hB : SmoothAlgebraicStackOfDimension B d)
    (t : StackOver.Hom B Y) {P : Scheme.{0}}
    (a : StackInGroupoids.Hom (schemeStack P) B.X)
    (ha : IsRepresentableWith (HoldsViaSome @Smooth) a) :
    ∃ (p : P ⟶ Spec (.of K)) (_ : Smooth p)
      (g : StackOver.Hom (schemeOverStack (Over.mk p)) Y), g.left = a.vcomp t.left := by
  obtain ⟨p, hp⟩ := exists_schemeStackMap_eq_vcomp B.toBase a
  have h : B.str ((a.app ⟨op P⟩).toFunctor.obj
      (show ULift.{1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 _⟩⟩)) = p := by
    have e := schemeStackMap_app_id p
    rw [hp] at e
    exact congrArg (fun z => z.down.as) e
  have sm := smooth_str_of_smooth_chart B hB.1 hB.2.1 a ha
  rw [h] at sm
  let f : StackOver.Hom (schemeOverStack (Over.mk p)) B := Over.homMk a hp.symm
  exact ⟨p, sm, @CategoryStruct.comp _ _ (schemeOverStack (Over.mk p)).toOver
    B.toOver Y.toOver f t, rfl⟩

end HodgeAtoms.Stack
