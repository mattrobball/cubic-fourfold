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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_triangles_model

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

/-- Transport of a scale arrow to equal slice and section data. -/
theorem chartLabelMappedScale (s : (O.over Y).obj.obj (op U))
    {V : Over Y} (v : V = U) (c : N.val.obj (op V)) (hc : HEq c b)
    (r : (O.over Y).obj.obj (op V)) (hr : HEq r s)
    (d : N.val.obj (op U)) (hd : d = (show (ringCatSheaf (O.over Y)).obj.obj (op U) from s) • b) :
    HEq ((coGrothendieckPrecomp (Over.forget Y) P).map
          ((ι (P.over Y) V).map (A.scale V r c _ rfl).inv))
        ((coGrothendieckPrecomp (Over.forget Y) P).map
          ((ι (P.over Y) U).map (A.scale U s b d hd).inv)) := by
  subst V d
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hr
  rfl

/-- Inverse scale comparisons in one fibre obey multiplication in the total category. -/
theorem chartLabelVerticalMul (s t : (O.over Y).obj.obj (op U))
    (c d : N.val.obj (op U))
    (ht : c = (show (ringCatSheaf (O.over Y)).obj.obj (op U) from t) • b)
    (hs : d = (show (ringCatSheaf (O.over Y)).obj.obj (op U) from s) • c)
    (hm : d = (show (ringCatSheaf (O.over Y)).obj.obj (op U) from s * t) • b)
    (y v z w : P.CoGrothendieck)
    (hy : y = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨U, x U b⟩ : (P.over Y).CoGrothendieck))
    (hv : v = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨U, x U c⟩ : (P.over Y).CoGrothendieck))
    (hz : z = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨U, x U d⟩ : (P.over Y).CoGrothendieck))
    (r q m : O.obj.obj (op y.base)) (r' : O.obj.obj (op v.base))
    (hr : HEq r s) (hq : HEq q t) (hmu : HEq m (s * t)) (hr' : HEq r' s)
    (f : z ⟶ w) (hf : ∃ h, f = eqToHom h)
    (g : v ⟶ (⟨y.base, (L.scalar y.base q).obj y.fiber⟩ : P.CoGrothendieck))
    (i : z ⟶ (⟨y.base, (L.scalar y.base m).obj y.fiber⟩ : P.CoGrothendieck))
    (j : w ⟶ (⟨v.base, (L.scalar v.base r').obj v.fiber⟩ : P.CoGrothendieck))
    (hg : HEq g ((coGrothendieckPrecomp (Over.forget Y) P).map
      ((ι (P.over Y) U).map (A.scale U t b c ht).inv)))
    (hi : HEq i ((coGrothendieckPrecomp (Over.forget Y) P).map
      ((ι (P.over Y) U).map (A.scale U (s*t) b d hm).inv)))
    (hj : HEq j ((coGrothendieckPrecomp (Over.forget Y) P).map
      ((ι (P.over Y) U).map (A.scale U s c d hs).inv))) :
    let scaled (a : O.obj.obj (op y.base)) : P.CoGrothendieck :=
      ⟨y.base, (L.scalar y.base a).obj y.fiber⟩
    ∃ (h : m = r * q) (k : r' = O.obj.map g.base.op r),
      i ≫ eqToHom (congrArg scaled h) ≫ (ι P y.base).map ((L.scalarMul y.base r q).hom.app y.fiber) =
      f ≫ j ≫ normalPicardScaledArrowFrom L g r r' k := by
  obtain ⟨e, rfl⟩ := hf
  subst w y v z
  have h1 : r = s := eq_of_heq hr
  have h2 : q = t := eq_of_heq hq
  have h3 : m = s * t := eq_of_heq hmu
  have h4 : r' = s := eq_of_heq hr'
  subst r q m r'
  let a₁ := A.scale U t b c ht
  let a₂ := A.scale U s c d hs
  let a₃ := A.scale U (s*t) b d hm
  let I := ι P U.left
  have h5 : g = I.map a₁.inv := (eq_of_heq hg).trans
    (coGrothendieckPrecomp_ι (Over.forget Y) P U a₁.inv)
  have h6 : i = I.map a₃.inv := (eq_of_heq hi).trans
    (coGrothendieckPrecomp_ι (Over.forget Y) P U a₃.inv)
  have h7 : j = I.map a₂.inv := (eq_of_heq hj).trans
    (coGrothendieckPrecomp_ι (Over.forget Y) P U a₂.inv)
  subst g i j
  have hres : (show O.obj.obj (op U.left) from s) = O.obj.map (𝟙 U.left).op s := by
    rw [op_id, O.obj.map_id]; rfl
  refine ⟨rfl, hres, ?_⟩
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp]
  erw [normalPicardScaledArrowFrom_ι_map L a₁.inv s hres]
  have law : a₃.inv ≫ (L.scalarMul U.left s t).hom.app (x U b) =
      a₂.inv ≫ (L.scalar U.left s).map a₁.inv := by
    apply (cancel_epi a₃.hom).mp
    rw [Iso.hom_inv_id_assoc]
    have m₁ : a₃.hom = (L.scalarMul U.left s t).hom.app (x U b) ≫
        (L.scalar U.left s).map a₁.hom ≫ a₂.hom := A.mul U s t b c d ht hs hm
    rw [m₁, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  exact (I.map_comp _ _).symm.trans ((congrArg I.map law).trans (I.map_comp _ _))

/-- Homogeneous test labels and the vertical comparisons give the multiplication law. -/
theorem chartLabelMulFromFibres {S W C : Scheme.{0}} (p : C ⟶ W) (sU : W ⟶ S)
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
            Over.homMk w.fiber.down.as rfl)).op a) _ rfl).inv))) :
    CotangentLocal.normalScalarMulEquation src L V c cmp := by
  intro w s t
  let T := (schemeStack C).toSchPseudofunctor.CoGrothendieck
  let U (z : T) := Over.mk (z.fiber.down.as ≫ p)
  let g (z : T) : U z ⟶ Over.mk p := Over.homMk z.fiber.down.as rfl
  let l (z : T) := N.val.map (θ.map (g z)).op a
  let v : T := ⟨w.base, (src.m w.base t).obj w.fiber⟩
  let z : T := ⟨w.base, (src.m w.base (s*t)).obj w.fiber⟩
  let J := θ.obj (U w)
  let E := e (U w)
  let R := (ringCatSheaf (O.over Y)).obj.obj (op J)
  let b₁ := (show R from E t) • l w
  let b₂ := (show R from E s * E t) • l w
  have ht := chartLabelTestScale (N := N) p sU src θ a e hs w t
  have hm := chartLabelTestScale (N := N) p sU src θ a e hs w (s*t)
  have hs' : b₂ = (show R from E s) • b₁ :=
    mul_smul (show R from E s) (show R from E t) (l w)
  have heq {X Y : Over W} (h : X = Y) (r : Γ(X.left, ⊤)) (q : Γ(Y.left, ⊤))
      (k : HEq r q) : HEq (e X r) (e Y q) := by
    subst Y
    obtain rfl := eq_of_heq k
    rfl
  have hv : HEq (e (U v) s) (E s) := heq ht.1 s s HEq.rfl
  have hl : HEq (l z) b₂ := hm.2.trans (heq_of_eq
    (congrArg (fun r : R => r • l w) (show (show R from E (s*t)) = (show R from E s * E t)
      from map_mul E s t)))
  refine chartLabelVerticalMul L A J (l w) (E s) (E t) b₁ b₂ rfl hs' rfl
    (V.obj w) (V.obj v) (V.obj z) _ (hy w)
    ((hy v).trans (chartLabelMovedObject (N := N) (P := P) x (congrArg θ.obj ht.1) ht.2))
    ((hy z).trans (chartLabelMovedObject (N := N) (P := P) x (congrArg θ.obj hm.1) hl))
    (c w s) (c w t) (c w (s*t)) (c v s) (hr w s) (hr w t)
    ((hr w (s*t)).trans (heq_of_eq (map_mul E s t))) ((hr v s).trans hv) _
    (chartLabelTestDiscrete V ((src.assocIso w.base s t).hom.app w.fiber))
    (cmp w t).hom (cmp w (s*t)).hom (cmp v s).hom (hi w t) ?_ ?_
  · exact (hi w (s*t)).trans (chartLabelMappedScale L A J (l w) (E s * E t)
      (V := J) rfl (l w) HEq.rfl (E (s*t)) (heq_of_eq (map_mul E s t)) b₂ rfl)
  · exact (hi v s).trans (chartLabelMappedScale L A J b₁ (E s)
      (congrArg θ.obj ht.1) (l v) ht.2 (e (U v) s) hv b₂ hs')

end HodgeAtoms.Stack
