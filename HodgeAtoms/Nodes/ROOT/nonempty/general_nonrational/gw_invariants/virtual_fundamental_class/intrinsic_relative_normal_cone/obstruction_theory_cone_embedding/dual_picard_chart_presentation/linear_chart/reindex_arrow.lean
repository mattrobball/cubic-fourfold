module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp

public section

open CategoryTheory Opposite Bicategory

namespace HodgeAtoms.Stack

/-- A total arrow constructed from a fibre map followed by an inverse
restriction is unchanged by identifying the functors and the forward
restriction component. -/
theorem chartReindexRestrict {D : Type*} [Category* D]
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat) {c d : D} (f : d ⟶ c)
    {x : P.obj ⟨op d⟩} {y : P.obj ⟨op c⟩}
    (u : x ⟶ (P.map f.op.toLoc).toFunctor.obj y)
    {A B : P.obj ⟨op d⟩ ⥤ P.obj ⟨op d⟩} (h : A = B)
    {v w : P.obj ⟨op c⟩} (k : v = w)
    (i : (P.map f.op.toLoc).toFunctor.obj v ≅ A.obj ((P.map f.op.toLoc).toFunctor.obj y))
    (j : (P.map f.op.toLoc).toFunctor.obj w ≅ B.obj ((P.map f.op.toLoc).toFunctor.obj y))
    (e : HEq i.hom j.hom) :
    HEq (show (⟨d, A.obj x⟩ : P.CoGrothendieck) ⟶ ⟨c, v⟩ from ⟨f, A.map u ≫ i.inv⟩)
        (show (⟨d, B.obj x⟩ : P.CoGrothendieck) ⟶ ⟨c, w⟩ from ⟨f, B.map u ≫ j.inv⟩) := by
  subst B w
  have hij : i = j := Iso.ext (eq_of_heq e)
  subst j
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Changing base preserves scaled total arrows at the image scalar. -/
theorem chartReindexScaled {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : C ⥤ D) (R : Sheaf J CommRingCat.{1}) (O : Sheaf K CommRingCat.{1})
    (ρ : R.obj ⟶ g.op ⋙ O.obj)
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat) (L : StructureSheafLinearPicardStack K O P)
    (M : StructureSheafLinearPicardStack J R (g.op.toPseudofunctor.comp P))
    (H : ChartScalarReindex g R O ρ P L M)
    {x y : (g.op.toPseudofunctor.comp P).CoGrothendieck} (f : x ⟶ y)
    (s : R.obj.obj (op y.base)) (t : R.obj.obj (op x.base))
    (ht : t = R.obj.map f.base.op s) :
    let a := coGrothendieckPrecomp g P
    let v := (ρ.app (op y.base)).hom s
    let w := (ρ.app (op x.base)).hom t
    ∃ h : w = O.obj.map (a.map f).base.op v,
      HEq (a.map (normalPicardScaledArrowFrom M f s t ht))
        (normalPicardScaledArrowFrom L (a.map f) v w h) := by
  subst t
  intro a v w
  have hw : w = O.obj.map (a.map f).base.op v :=
    ConcreteCategory.congr_hom (ρ.naturality f.base.op) s
  refine ⟨hw, ?_⟩
  have hA : M.scalar x.base (R.obj.map f.base.op s) =
      L.scalar (g.obj x.base) (O.obj.map (a.map f).base.op v) :=
    (H.scalar _ _).trans (congrArg (L.scalar (g.obj x.base)) hw)
  clear_value w
  subst w
  erw [normalPicardScaledArrowFrom_eq, normalPicardScaledArrowFrom_eq]
  simp only [eqToHom_refl, Category.id_comp]
  exact chartReindexRestrict P (g.map f.base) (x := x.fiber) (y := y.fiber) f.fiber hA
    (congrArg (fun F : P.obj ⟨op (g.obj y.base)⟩ ⥤ P.obj ⟨op (g.obj y.base)⟩ => F.obj y.fiber) (H.scalar y.base s))
    ((M.scalarRestriction f.base s).app y.fiber)
    ((L.scalarRestriction (g.map f.base) v).app y.fiber)
    (H.restrict f.base s y.fiber)

end HodgeAtoms.Stack
