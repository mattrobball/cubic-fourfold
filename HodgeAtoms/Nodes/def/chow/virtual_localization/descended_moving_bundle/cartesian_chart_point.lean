module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.cartesian_chart_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_point_factor
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice

/-!
# Points of a Cartesian chart over points of another
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option autoImplicit false

/-- An invertible cell between maps of stacks gives an isomorphism of the images of each object. -/
theorem nonempty_iso_app_of_iso {A B : SchPseudofunctor.{u}} {a b : A ⟶ B} (e : a ≅ b)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A.obj V) :
    Nonempty ((a.app V).toFunctor.obj x ≅ (b.app V).toFunctor.obj x) :=
  ⟨(Cat.Hom.toNatIso
    { hom := e.hom.as.app V
      inv := e.inv.as.app V
      hom_inv_id := congrArg (fun m => m.as.app V) e.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app V) e.inv_hom_id }).app x⟩

/-- Let `c` and `d` be Cartesian charts of one morphism, the map of chart schemes of `c` being a
monomorphism, and let an arrow of étale charts of the targets be covered by an arrow of the sources. A
point of the target of `d` and a point of the source of `c` with one image in the target of `c` come from
a point of the source of `d`. -/
theorem IsDmCartesianChart.exists_source_point {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {c d : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)} (hd : IsDmCartesianChart d)
    [Mono c.schemeMap] (r : d.target.object ⟶ c.target.object) (t : d.source.object ⟶ c.source.object)
    (ht : dmEtaleChartMap t ≫ c.schemeMap = d.schemeMap ≫ dmEtaleChartMap r)
    (δ : d.target.U) (x : c.source.U) (h : dmEtaleChartMap r δ = c.schemeMap x) :
    ∃ y : d.source.U, dmEtaleChartMap t y = x := by
  obtain ⟨q, -, hq⟩ := Scheme.Pullback.exists_preimage_pullback δ x h
  let P := pullback (dmEtaleChartMap r) c.schemeMap
  let a : P ⟶ d.target.U := pullback.fst _ _
  let b : P ⟶ c.source.U := pullback.snd _ _
  have hab : a ≫ dmEtaleChartMap r = b ≫ c.schemeMap := pullback.condition
  let b' : c.source.object.V.obj.obj (op P) := c.source.chart.inv.hom.app (op P) b
  let a' : d.target.object.V.obj.obj (op P) := d.target.chart.inv.hom.app (op P) a
  have key : c.square.1.hom.app (op P) b' = r.φ.hom.app (op P) a' := by
    have h₁ := congr($(relativeChartMap_yonedaMap i hF hX c.source c.target c.square).app (op P) b)
    have h₂ := congr($(yoneda_map_dmEtaleChartMap r).app (op P) a)
    have h₃ : c.target.chart.hom.hom.app (op P) (c.square.1.hom.app (op P) b') =
        c.target.chart.hom.hom.app (op P) (r.φ.hom.app (op P) a') :=
      h₁.symm.trans (hab.symm.trans h₂)
    have e : c.target.chart.hom.hom ≫ c.target.chart.inv.hom = 𝟙 _ :=
      congrArg (fun f => f.hom) c.target.chart.hom_inv_id
    have e₁ : ∀ w, c.target.chart.inv.hom.app (op P) (c.target.chart.hom.hom.app (op P) w) = w :=
      fun w => congr($(e).app (op P) w)
    exact (e₁ _).symm.trans ((congrArg (c.target.chart.inv.hom.app (op P)) h₃).trans (e₁ _))
  obtain ⟨γ₁⟩ := nonempty_iso_app_of_iso c.square.2.symm ⟨op P⟩ ⟨⟨b'⟩⟩
  obtain ⟨γ₂⟩ := nonempty_iso_app_of_iso r.iso.symm ⟨op P⟩ ⟨⟨a'⟩⟩
  have γ₀ : (c.target.object.v.app ⟨op P⟩).toFunctor.obj ⟨⟨c.square.1.hom.app (op P) b'⟩⟩ ≅
      (c.target.object.v.app ⟨op P⟩).toFunctor.obj ⟨⟨r.φ.hom.app (op P) a'⟩⟩ :=
    eqToIso (by rw [key])
  obtain ⟨g, hg⟩ := hd.exists_schemeMap_factor a
    ((c.source.object.v.app ⟨op P⟩).toFunctor.obj ⟨⟨b'⟩⟩) (γ₁ ≪≫ γ₀ ≪≫ γ₂)
  have hgt : g ≫ dmEtaleChartMap t = b := by
    rw [← cancel_mono c.schemeMap, Category.assoc, ht, reassoc_of% hg, hab]
  refine ⟨g q, ?_⟩
  rw [← Scheme.Hom.comp_apply, hgt]
  exact hq

end HodgeAtoms
