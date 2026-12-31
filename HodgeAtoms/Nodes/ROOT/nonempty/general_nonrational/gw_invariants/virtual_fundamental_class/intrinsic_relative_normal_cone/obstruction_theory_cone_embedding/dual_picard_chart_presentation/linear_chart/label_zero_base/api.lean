module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.section_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_data.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_vertical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.lift_scalar
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.label_unit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.label_base.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.label_res.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.label_comparisons.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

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
open Pseudofunctor.CoGrothendieck (map)
open CategoryTheory.Limits

/-- On the zero section the test diagram identifies naturally with the pulled-back unit. -/
theorem chartLabelZeroDiagram {S W C : Scheme.{0}} (p : C ⟶ W) (sU : W ⟶ S)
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
    (hy : ∀ w, V.obj w = (coGrothendieckPrecomp (Over.forget Y) P).obj
      (⟨θ.obj (Over.mk (w.fiber.down.as ≫ p)), x _ (N.val.map
        (θ.map (show Over.mk (w.fiber.down.as ≫ p) ⟶ Over.mk p from
          Over.homMk w.fiber.down.as rfl)).op a)⟩ : (P.over Y).CoGrothendieck))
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
      ⟨θ.map i, res (θ.map i) (b v) (b w) h⟩)))
    (d : (schemeStack W).toSchPseudofunctor.CoGrothendieck ⥤ Over W)
    (hd : ∀ w : (schemeStack C).toSchPseudofunctor.CoGrothendieck, Over.mk (w.fiber.down.as ≫ p) = d.obj ((map (schemeStackMap p)).obj w))
    (hdm : ∀ {w v} (f : w ⟶ v), HEq (d.map f).left f.base)
    (R : D ⥤ P.CoGrothendieck) (hR : CotangentLocal.IsPicardUnitSection L R) :
    ∃ δ : map src.zeroSection ⋙ V ≅ (d ⋙ θ) ⋙ Over.forget Y ⋙ R,
      ∀ w : (schemeStack C).toSchPseudofunctor.CoGrothendieck,
           let U := θ.obj (Over.mk (w.fiber.down.as ≫ p))
           HEq (δ.hom.app ((map (schemeStackMap p)).obj w))
             ((coGrothendieckPrecomp (Over.forget Y) P).map ((ι (P.over Y) U).map (A.origin U).hom)) := by
  let T := (schemeStack C).toSchPseudofunctor.CoGrothendieck
  let H := (schemeStack W).toSchPseudofunctor.CoGrothendieck
  let U (w : T) := Over.mk (w.fiber.down.as ≫ p)
  let g (w : T) : U w ⟶ Over.mk p := Over.homMk w.fiber.down.as rfl
  let l (w : T) := N.val.map (θ.map (g w)).op a
  let Z := map src.zeroSection
  let π := map (schemeStackMap p)
  have hsec (w : H) : π.obj (Z.obj w) = w := by
    have h : (π.obj (Z.obj w)).fiber = w.fiber := ULift.ext (Discrete.ext
      (Discrete.eq_of_hom (X := (π.obj (Z.obj w)).fiber.down) (Y := w.fiber.down)
        ((src.zeroSection_over.hom.as.app ⟨op w.base⟩).toNatTrans.app w.fiber)))
    exact congrArg (fun a => (⟨w.base,a⟩ : H)) h
  have hu (w : H) : U (Z.obj w) = d.obj w :=
    (hd (Z.obj w)).trans (congrArg d.obj (hsec w))
  have hl (w : H) : HEq (l (Z.obj w)) (0 : N.val.obj (op (θ.obj (d.obj w)))) := by
    let z := Z.obj w
    have he : ((src.m z.base 0).obj z.fiber).down.as = z.fiber.down.as := by
      have heq : (π.obj z).fiber = w.fiber := ULift.ext (Discrete.ext
        (Discrete.eq_of_hom (X := (π.obj z).fiber.down) (Y := w.fiber.down)
          ((src.zeroSection_over.hom.as.app ⟨op w.base⟩).toNatTrans.app w.fiber)))
      have hm : (src.m z.base 0).obj z.fiber =
          ((src.zeroSection.app ⟨op w.base⟩).toFunctor.obj (π.obj z).fiber) :=
        ULift.ext (Discrete.ext (Discrete.eq_of_hom
          (X := ((src.m z.base 0).obj z.fiber).down)
          (Y := ((src.zeroSection.app ⟨op w.base⟩).toFunctor.obj (π.obj z).fiber).down)
          ((src.zeroIso z.base).hom.app z.fiber)))
      exact congrArg (fun a => a.down.as) (hm.trans
        (congrArg (src.zeroSection.app ⟨op w.base⟩).toFunctor.obj heq))
    have h := hs (U z) 0 (g z) (g z) he
    have h0 : (show (ringCatSheaf (O.over Y)).obj.obj (op (θ.obj (U z))) from e (U z) 0) = 0 :=
      map_zero (e (U z))
    rw [h0, zero_smul] at h
    have aux {a b : Over W} (e : a = b) :
        HEq (0 : N.val.obj (op (θ.obj a))) (0 : N.val.obj (op (θ.obj b))) := by subst b; rfl
    exact (heq_of_eq h).trans (aux (hu w))
  have hobj (w : H) := (hy (Z.obj w)).trans
    (chartLabelMovedObject (P := P) (N := N) x (congrArg θ.obj (hu w)) (hl w))
  have hbase := chartLabelOriginOnBase L A (d ⋙ θ) (Z ⋙ V) R hR hobj
  have hx : ∃ δ : Z ⋙ V ≅ (d ⋙ θ) ⋙ Over.forget Y ⋙ R, ∀ w,
      HEq (δ.hom.app w) ((coGrothendieckPrecomp (Over.forget Y) P).map
        ((ι (P.over Y) (θ.obj (d.obj w))).map (A.origin (θ.obj (d.obj w))).hom)) := by
    apply hbase
    intro w v f
    obtain ⟨i, ei, k, hk⟩ := hf (Z.map f)
    obtain ⟨m, hm⟩ := chartLabelTransportRestriction (N := N) (P := P) (x := x) (res := @res)
      θ (hu v) (hu w) (d.map f) i ((heq_of_eq ei).trans (hdm f).symm) 0 0 _ _ (hl v) (hl w) k
    exact Exists.intro m (hk.trans hm)
  obtain ⟨δ,hδ⟩ := hx
  refine ⟨δ, fun w => (hδ (π.obj w)).trans ?_⟩
  have aux {a b : Over Y} (e : a = b) :
      HEq ((coGrothendieckPrecomp (Over.forget Y) P).map ((ι (P.over Y) a).map (A.origin a).hom))
        ((coGrothendieckPrecomp (Over.forget Y) P).map ((ι (P.over Y) b).map (A.origin b).hom)) := by
    subst b
    rfl
  exact aux (congrArg θ.obj (hd w).symm)

end HodgeAtoms.Stack
