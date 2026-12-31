module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data
public import Mathlib.Algebra.Group.End
import Mathlib.CategoryTheory.Monoidal.Mon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartAbsoluteRepresentableMap
public import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.Tactic.Continuity

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w t s

/-- The chart comparison map: `chartAbsoluteRepresentableMap p q g d A`, the adjoint
transpose of the sheafification-unit section of the direct image of each sheafified
representable along the comparison `d`. -/
def geometricChartComparison
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    {E : Type t} [Category.{s} E] (p : E ⥤ C) (q : E ⥤ D)
    (g : GeometricMorphism J K)
    (d : g.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (A : E) :
    let U := p.obj A
    let V := q.obj A
    let Uhat := (presheafToSheaf J (Type w)).obj (yoneda.obj U)
    let Vhat := (presheafToSheaf K (Type w)).obj (yoneda.obj V)
    g.L.obj Uhat ⟶ Vhat :=
  chartAbsoluteRepresentableMap p q g d A

/-- If the direct image of a geometric morphism is identified, on a family of objects, with
restriction along a functor to the source site, then the adjoint comparison from the inverse image
of each sheafified representable to the corresponding sheafified representable is invertible. -/
@[blueprint "geometric_chart_comparison_is_iso"]
theorem geometricChartComparison_isIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    {E : Type t} [Category.{s} E] (p : E ⥤ C) (q : E ⥤ D)
    (g : GeometricMorphism J K)
    (d : g.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (A : E) :
    IsIso (geometricChartComparison p q g d A) := by
  show IsIso (chartAbsoluteRepresentableMap p q g d A)
  rw [chartAbsoluteRepresentableMap_eq]
  set U := p.obj A with hU
  set V := q.obj A with hV
  set Uhat := (presheafToSheaf J (Type w)).obj (yoneda.obj U) with hUhat
  set Vhat := (presheafToSheaf K (Type w)).obj (yoneda.obj V) with hVhat
  set ηFl := (sheafificationAdjunction K (Type w)).unit.app (yoneda.obj V) with hηFl
  set ηEtAdj := (sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) (g.R.obj Vhat)
    with hηEtAdj
  set chartMap := (g.adj.homEquiv Uhat Vhat).symm
    (ηEtAdj.symm (yonedaEquiv.symm ((d.inv.app Vhat).app (op A) (ηFl.app (op V) (𝟙 V)))))
    with hchart
  -- The inverse transpose of a section of the direct image of `G`.
  let toHom : ∀ G : Sheaf K (Type w), G.obj.obj (op V) → (g.L.obj Uhat ⟶ G) := fun G x =>
    (g.adj.homEquiv Uhat G).symm
      (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) (g.R.obj G)).symm
        (yonedaEquiv.symm ((d.inv.app G).app (op A) x)))
  -- The section of `G` at `V` attached to a map out of `Vhat`.
  let ev : ∀ G : Sheaf K (Type w), (Vhat ⟶ G) → G.obj.obj (op V) := fun G h =>
    h.hom.app (op V) (ηFl.app (op V) (𝟙 V))
  have hfac : ∀ (G : Sheaf K (Type w)) (h : Vhat ⟶ G), chartMap ≫ h = toHom G (ev G h) := by
    intro G h
    have hnat : (h.hom.app (op V) ≫ (d.inv.app G).app (op A)) =
        (d.inv.app Vhat).app (op A) ≫ (g.R.map h).hom.app (op U) :=
      congrArg (fun τ => τ.app (op A)) (d.inv.naturality h)
    have hsec : yonedaEquiv.symm ((d.inv.app Vhat).app (op A) (ηFl.app (op V) (𝟙 V))) ≫
        (sheafToPresheaf J (Type w)).map (g.R.map h) =
        yonedaEquiv.symm ((d.inv.app G).app (op A) (ev G h)) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact (ConcreteCategory.congr_hom hnat (ηFl.app (op V) (𝟙 V))).symm
    have h1 : ηEtAdj.symm (yonedaEquiv.symm ((d.inv.app Vhat).app (op A) (ηFl.app (op V) (𝟙 V)))) ≫
        g.R.map h =
        ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) (g.R.obj G)).symm
          (yonedaEquiv.symm ((d.inv.app Vhat).app (op A) (ηFl.app (op V) (𝟙 V))) ≫
            (sheafToPresheaf J (Type w)).map (g.R.map h)) :=
      ((sheafificationAdjunction J (Type w)).homEquiv_naturality_right_symm _ _).symm
    have h2 : chartMap ≫ h = (g.adj.homEquiv Uhat G).symm
        (ηEtAdj.symm (yonedaEquiv.symm ((d.inv.app Vhat).app (op A) (ηFl.app (op V) (𝟙 V)))) ≫
          g.R.map h) :=
      (g.adj.homEquiv_naturality_right_symm _ _).symm
    rw [h2, h1, hsec]
  have hev : ∀ G : Sheaf K (Type w), Function.Bijective (ev G) := by
    intro G
    have : ev G = fun h => yonedaEquiv
        ((sheafificationAdjunction K (Type w)).homEquiv (yoneda.obj V) G h) := by
      funext h
      rw [Adjunction.homEquiv_unit, yonedaEquiv_comp]
      rfl
    rw [this]
    exact (((sheafificationAdjunction K (Type w)).homEquiv (yoneda.obj V) G).trans
      yonedaEquiv).bijective
  have htoHom : ∀ G : Sheaf K (Type w), Function.Bijective (toHom G) := by
    intro G
    have hd : Function.Bijective ((d.inv.app G).app (op A)) :=
      (isIso_iff_bijective _).1 inferInstance
    exact ((g.adj.homEquiv Uhat G).symm.bijective.comp
      (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) (g.R.obj G)).symm.bijective.comp
        (yonedaEquiv.symm.bijective.comp hd)))
  have hbij : ∀ G : Sheaf K (Type w), Function.Bijective (fun h : Vhat ⟶ G => chartMap ≫ h) := by
    intro G
    have : (fun h : Vhat ⟶ G => chartMap ≫ h) = toHom G ∘ ev G := funext (hfac G)
    rw [this]
    exact (htoHom G).comp (hev G)
  obtain ⟨k, hk⟩ := (hbij _).2 (𝟙 (g.L.obj Uhat))
  refine ⟨k, hk, (hbij _).1 ?_⟩
  simp only [← Category.assoc, hk, Category.id_comp]
  rw [Category.comp_id]

end HodgeAtoms.Stack
