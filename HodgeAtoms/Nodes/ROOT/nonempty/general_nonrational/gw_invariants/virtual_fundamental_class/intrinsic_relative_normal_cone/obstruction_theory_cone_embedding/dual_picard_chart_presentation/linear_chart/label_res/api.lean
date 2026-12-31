module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.section_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_data.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_vertical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.lift_scalar
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.family_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.label_vertical.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.label_comparisons.api

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open Pseudofunctor.CoGrothendieck (ι)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Cones
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
variable {D : Type 1} [Category.{1} D] {K : GrothendieckTopology D}
    {O : Sheaf K CommRingCat.{1}} {Y : D}
    [(K.over Y).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{1,2}}
    (L : StructureSheafLinearPicardStack K O P)
    {N : SheafOfModules.{1} (ringCatSheaf (O.over Y))}
    {x : ∀ U : Over Y, N.val.obj (op U) → (P.over Y).obj ⟨op U⟩}
    {res : ∀ {U V : Over Y} (f : V ⟶ U) (b : N.val.obj (op U)) (b' : N.val.obj (op V)),
      b' = N.val.map f.op b → (x V b' ⟶ ((P.over Y).map f.op.toLoc).toFunctor.obj (x U b))}
    (A : ChartScalarFamily (chartPicardRestrictedLinear Y P L) N x @res)
    (U : Over Y) (b : N.val.obj (op U))

/-- Moving both ends of a labelled restriction along equal tests preserves its arrow. -/
theorem chartLabelTransportRestriction {W : Scheme.{0}} (θ : Over W ⥤ Over Y)
    {u v u' v' : Over W} (hu : u' = u) (hv : v' = v)
    (f : v ⟶ u) (f' : v' ⟶ u') (hf : HEq f'.left f.left)
    (l : N.val.obj (op (θ.obj u))) (k : N.val.obj (op (θ.obj v)))
    (l' : N.val.obj (op (θ.obj u'))) (k' : N.val.obj (op (θ.obj v')))
    (hl : HEq l' l) (hk : HEq k' k) (h' : k' = N.val.map (θ.map f').op l') :
    ∃ h : k = N.val.map (θ.map f).op l,
      HEq ((coGrothendieckPrecomp (Over.forget Y) P).map
        (show (⟨θ.obj v', x _ k'⟩ : (P.over Y).CoGrothendieck) ⟶ ⟨θ.obj u', x _ l'⟩ from
          ⟨θ.map f', res (θ.map f') l' k' h'⟩))
        ((coGrothendieckPrecomp (Over.forget Y) P).map
        (show (⟨θ.obj v, x _ k⟩ : (P.over Y).CoGrothendieck) ⟶ ⟨θ.obj u, x _ l⟩ from
          ⟨θ.map f, res (θ.map f) l k h⟩)) := by
  subst u' v'
  have hff : f' = f := (Over.forget W).map_injective (eq_of_heq hf)
  subst f'
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hk
  exact ⟨h', HEq.rfl⟩

/-- Forgetting the slice carries the scalar family restriction square to the inverse comparison law. -/
theorem chartLabelVerticalRestriction {V : Over Y} (f : V ⟶ U)
    (s : (O.over Y).obj.obj (op U)) (t : (O.over Y).obj.obj (op V))
    (ht : t = (O.over Y).obj.map f.op s)
    (c : N.val.obj (op U)) (b' c' : N.val.obj (op V))
    (hb : b' = N.val.map f.op b) (hc : c' = N.val.map f.op c)
    (k : c = (show (ringCatSheaf (O.over Y)).obj.obj (op U) from s) • b)
    (k' : c' = (show (ringCatSheaf (O.over Y)).obj.obj (op V) from t) • b')
    (y v z w : P.CoGrothendieck)
    (hy : y = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨U, x U b⟩ : (P.over Y).CoGrothendieck))
    (hv : v = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨V, x V b'⟩ : (P.over Y).CoGrothendieck))
    (hz : z = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨U, x U c⟩ : (P.over Y).CoGrothendieck))
    (hw : w = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨V, x V c'⟩ : (P.over Y).CoGrothendieck))
    (r : O.obj.obj (op y.base)) (q : O.obj.obj (op v.base))
    (hr : HEq r s) (hq : HEq q t)
    (i : v ⟶ y) (j : w ⟶ z)
    (g : z ⟶ (⟨y.base, (L.scalar y.base r).obj y.fiber⟩ : P.CoGrothendieck))
    (h : w ⟶ (⟨v.base, (L.scalar v.base q).obj v.fiber⟩ : P.CoGrothendieck))
    (hi : HEq i ((coGrothendieckPrecomp (Over.forget Y) P).map
      (show (⟨V, x V b'⟩ : (P.over Y).CoGrothendieck) ⟶ ⟨U, x U b⟩ from ⟨f, res f b b' hb⟩)))
    (hj : HEq j ((coGrothendieckPrecomp (Over.forget Y) P).map
      (show (⟨V, x V c'⟩ : (P.over Y).CoGrothendieck) ⟶ ⟨U, x U c⟩ from ⟨f, res f c c' hc⟩)))
    (hg : HEq g ((coGrothendieckPrecomp (Over.forget Y) P).map
      ((ι (P.over Y) U).map (A.scale U s b c k).inv)))
    (hh : HEq h ((coGrothendieckPrecomp (Over.forget Y) P).map
      ((ι (P.over Y) V).map (A.scale V t b' c' k').inv))) :
    ∃ he : q = O.obj.map i.base.op r,
      j ≫ g = h ≫ normalPicardScaledArrowFrom L i r q he := by
  subst y v z w
  have h1 : r = s := eq_of_heq hr
  have h2 : q = t := eq_of_heq hq
  subst r q
  let F := coGrothendieckPrecomp (Over.forget Y) P
  let M := chartPicardRestrictedLinear Y P L
  let a : (⟨V, x V b'⟩ : (P.over Y).CoGrothendieck) ⟶ ⟨U, x U b⟩ := ⟨f, res f b b' hb⟩
  let d : (⟨V, x V c'⟩ : (P.over Y).CoGrothendieck) ⟶ ⟨U, x U c⟩ := ⟨f, res f c c' hc⟩
  let α := (ι (P.over Y) U).mapIso (A.scale U s b c k)
  let β := (ι (P.over Y) V).mapIso (A.scale V t b' c' k')
  have ha : i = F.map a := eq_of_heq hi
  have hd : j = F.map d := eq_of_heq hj
  have hα : g = F.map α.inv := eq_of_heq hg
  have hβ : h = F.map β.inv := eq_of_heq hh
  subst i j g h
  obtain ⟨he, he'⟩ := chartReindexScaled (Over.forget Y) (O.over Y) O (𝟙 _) P L M
    (chartScalarReindexSlice Y O P L) a s t ht
  refine ⟨he, ?_⟩
  let m := normalPicardScaledArrowFrom M a s t ht
  have hm : F.map m = normalPicardScaledArrowFrom L (F.map a) s t he := eq_of_heq he'
  have law : m ≫ α.hom = β.hom ≫ d :=
    chartScalarFamily_total_res M N x (@res) A f s t ht b c b' c' hb hc k k'
  have hsq : d ≫ α.inv = β.inv ≫ m := by
    apply (cancel_mono α.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, law, Iso.inv_hom_id_assoc]
  exact (F.map_comp _ _).symm.trans ((congrArg F.map hsq).trans
    ((F.map_comp _ _).trans (congrArg (fun k => F.map β.inv ≫ k) hm)))

/-- Testwise homogeneity identifies the scaled restriction with the restriction of scaled labels. -/
theorem chartLabelRestrictionFromFibres {S W C : Scheme.{0}} (p : C ⟶ W) (sU : W ⟶ S)
    (src : PointedContractingA1Action (schemeStack W) (schemeStack C)
      (schemeStackMap p) (schemeStackMap sU))
    (θ : Over W ⥤ Over Y)
    (a : N.val.obj (op (θ.obj (Over.mk p))))
    (e : ∀ U : Over W, Γ(U.left, ⊤) ≃+* (O.over Y).obj.obj (op (θ.obj U)))
    (hs : ∀ (U : Over W) (f : Γ(U.left, ⊤)) (g h : U ⟶ Over.mk p),
      ((src.m U.left f).obj ⟨⟨g.left⟩⟩).down.as = h.left →
      N.val.map (θ.map h).op a =
        (show (ringCatSheaf (O.over Y)).obj.obj (op (θ.obj U)) from e U f) •
          N.val.map (θ.map g).op a)
    (V : (schemeStack C).toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
    (c : ∀ w : (schemeStack C).toSchPseudofunctor.CoGrothendieck,
          Γ(w.base, ⊤) → O.obj.obj (op (V.obj w).base))

    (cmp : ∀ (w : (schemeStack C).toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      let y := V.obj w
      V.obj ⟨w.base, (src.m w.base t).obj w.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (c w t)).obj y.fiber⟩)
    (hy : ∀ w, V.obj w = (coGrothendieckPrecomp (Over.forget Y) P).obj
      (⟨θ.obj (Over.mk (w.fiber.down.as ≫ p)), x _ (N.val.map
        (θ.map (show Over.mk (w.fiber.down.as ≫ p) ⟶ Over.mk p from
          Over.homMk w.fiber.down.as rfl)).op a)⟩ : (P.over Y).CoGrothendieck))
    (hr : ∀ w t, HEq (c w t) (e (Over.mk (w.fiber.down.as ≫ p)) t))
    (hi : ∀ w t, HEq (cmp w t).hom ((coGrothendieckPrecomp (Over.forget Y) P).map
      ((ι (P.over Y) (θ.obj (Over.mk (w.fiber.down.as ≫ p)))).map
        (A.scale _ (e (Over.mk (w.fiber.down.as ≫ p)) t)
          (N.val.map (θ.map (show Over.mk (w.fiber.down.as ≫ p) ⟶ Over.mk p from
            Over.homMk w.fiber.down.as rfl)).op a) _ rfl).inv))) 
    (he : ∀ {u v : Over W} (f : u ⟶ v) s, e u (f.left.appTop s) =
      (O.over Y).obj.map (θ.map f).op (e v s))
    (hf :
  let T := (schemeStack C).toSchPseudofunctor.CoGrothendieck
  let U (w : T) := Over.mk (w.fiber.down.as ≫ p)
  let g (w : T) : U w ⟶ Over.mk p := Over.homMk w.fiber.down.as rfl
  let j (w : T) := θ.obj (U w)
  let b (w : T) := N.val.map (θ.map (g w)).op a
  let Z (w : T) : (P.over Y).CoGrothendieck := ⟨j w, x (j w) (b w)⟩
  let F := coGrothendieckPrecomp (Over.forget Y) P
  ∀ {w v : T} (f : w ⟶ v), ∃ (i : U w ⟶ U v) (_ : i.left = f.base)
    (h : b w = N.val.map (θ.map i).op (b v)),
    HEq (V.map f) (F.map (show Z w ⟶ Z v from
      ⟨θ.map i, res (θ.map i) (b v) (b w) h⟩))) :
    CotangentLocal.normalScalarRestrictionEquation src L V c cmp := by
  intro w v f s
  let T := (schemeStack C).toSchPseudofunctor.CoGrothendieck
  let U (z : T) := Over.mk (z.fiber.down.as ≫ p)
  let g (z : T) : U z ⟶ Over.mk p := Over.homMk z.fiber.down.as rfl
  let l (z : T) := N.val.map (θ.map (g z)).op a
  let mv (z : T) (r : Γ(z.base, ⊤)) : T := ⟨z.base, (src.m z.base r).obj z.fiber⟩
  let d (z : T) (r : Γ(z.base, ⊤)) :=
    (show (ringCatSheaf (O.over Y)).obj.obj (op (θ.obj (U z))) from e (U z) r) • l z
  let t := f.base.appTop s
  have hv := chartLabelTestScale (N := N) p sU src θ a e hs v s
  have hw := chartLabelTestScale (N := N) p sU src θ a e hs w t
  obtain ⟨i, ei, hb, hi₀⟩ := hf f
  obtain ⟨j, ej, hc, hj⟩ := hf (normalActionScaledArrow src f s)
  have hji : HEq j.left i.left := heq_of_eq (ej.trans ei.symm)
  obtain ⟨hd, hj'⟩ := chartLabelTransportRestriction (P := P) (N := N) (x := x) (res := @res)
    θ hv.1 hw.1 i j hji (d v s) (d w t) (l (mv v s)) (l (mv w t)) hv.2 hw.2 hc
  have ht : e (U w) t = (O.over Y).obj.map (θ.map i).op (e (U v) s) := by
    refine Eq.trans ?_ (he i s)
    exact congrArg (fun k : w.base ⟶ v.base => e (U w) (k.appTop s)) ei.symm
  exact chartLabelVerticalRestriction L A (θ.obj (U v)) (l v) (θ.map i)
    (e (U v) s) (e (U w) t) ht (d v s) (l w) (d w t) hb hd rfl rfl
    (V.obj v) (V.obj w) (V.obj (mv v s)) (V.obj (mv w t)) (hy v) (hy w)
    ((hy (mv v s)).trans (chartLabelMovedObject (P := P) (N := N) x (congrArg θ.obj hv.1) hv.2))
    ((hy (mv w t)).trans (chartLabelMovedObject (P := P) (N := N) x (congrArg θ.obj hw.1) hw.2))
    (c v s) (c w t) (hr v s) (hr w t) (V.map f) (V.map (normalActionScaledArrow src f s))
    (cmp v s).hom (cmp w t).hom hi₀ (hj.trans hj') (hi v s) (hi w t)

end HodgeAtoms.Stack
