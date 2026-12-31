module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.section_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_data.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_vertical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.lift_scalar
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open Pseudofunctor.CoGrothendieck (ι)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Cones
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A vertical arrow of scheme tests maps to the canonical equality arrow. -/
theorem chartLabelTestDiscrete {C U : Scheme.{0}} {A : Type*} [Category* A]
    (V : (schemeStack C).toSchPseudofunctor.CoGrothendieck ⥤ A)
    {x y : (schemeStack C).toSchPseudofunctor.obj ⟨op U⟩} (f : x ⟶ y) :
    ∃ h, V.map ((ι (schemeStack C).toSchPseudofunctor U).map f) = eqToHom h := by
  have h : x = y := ULift.ext (Discrete.ext (Discrete.eq_of_hom (X := x.down) (Y := y.down) f))
  subst y
  have hf : f = 𝟙 x := Discrete.hom_eq (X := x.down) (Y := x.down)
  exact ⟨rfl, by rw [hf, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, eqToHom_refl]⟩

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

/-- At the unit scalar the comparison of a labelled object cancels
the unit constraint, including transport along the test unit. -/
theorem chartLabelVerticalOne (s : (O.over Y).obj.obj (op U)) (hs : s = 1)
    (y z : P.CoGrothendieck) (hy : y = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨U, x U b⟩ : (P.over Y).CoGrothendieck))
    (r : O.obj.obj (op y.base)) (hr : HEq r s)
    (f : y ⟶ z) (hf : ∃ h, f = eqToHom h)
    (g : z ⟶ (⟨y.base, (L.scalar y.base r).obj y.fiber⟩ : P.CoGrothendieck))
    (hg : HEq g ((coGrothendieckPrecomp (Over.forget Y) P).map ((ι (P.over Y) U).map (A.scale U s b _ rfl).inv))) :
    let scaled (t : O.obj.obj (op y.base)) : P.CoGrothendieck := ⟨y.base, (L.scalar y.base t).obj y.fiber⟩
    ∃ h : r = 1, f ≫ g ≫ eqToHom (congrArg scaled h) ≫
      (ι P y.base).map ((L.scalarOne y.base).hom.app y.fiber) = 𝟙 y := by
  obtain ⟨e, rfl⟩ := hf
  subst z y s
  have hr' : r = 1 := eq_of_heq hr
  subst r
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp]
  let M := chartPicardRestrictedLinear Y P L
  have h1 : (1 : (ringCatSheaf (O.over Y)).obj.obj (op U)) • b = b := one_smul _ _
  have h11 : ((1 : (ringCatSheaf (O.over Y)).obj.obj (op U)) * 1) • b = b := by rw [mul_one]; exact h1
  have hm := A.mul U 1 1 b b b h1.symm h1.symm h11.symm
  let i := A.scale U 1 b b h1.symm
  have ht (t : (O.over Y).obj.obj (op U)) (h : t = 1) (k) :
      (A.scale U t b b k).hom =
        eqToHom (congrArg (fun a => (M.scalar U a).obj (x U b)) h) ≫ i.hom := by
    subst t
    rw [eqToHom_refl, Category.id_comp]
  rw [ht _ (one_mul 1)] at hm
  change _ ≫ i.hom = (M.scalarMul U 1 1).hom.app (x U b) ≫ (M.scalar U 1).map i.hom ≫ i.hom at hm
  rw [← M.one_mul, Category.assoc] at hm
  have hn := (M.scalarOne U).hom.naturality i.hom
  change (M.scalar U 1).map i.hom ≫ (M.scalarOne U).hom.app (x U b) =
    (M.scalarOne U).hom.app ((M.scalar U 1).obj (x U b)) ≫ i.hom at hn
  rw [← hn] at hm
  have hi : i.hom = (M.scalarOne U).hom.app (x U b) := by
    apply (cancel_epi ((M.scalar U 1).map i.hom)).mp
    exact ((cancel_epi ((M.scalarMul U 1 1).hom.app (x U b))).mp hm).symm
  have hg' (c : N.val.obj (op U)) (hc : c = b) (k) :
      HEq ((coGrothendieckPrecomp (Over.forget Y) P).map ((ι (P.over Y) U).map (A.scale U 1 b c k).inv)) ((coGrothendieckPrecomp (Over.forget Y) P).map ((ι (P.over Y) U).map i.inv)) := by
    subst c
    rfl
  have ge : g = (coGrothendieckPrecomp (Over.forget Y) P).map ((ι (P.over Y) U).map i.inv) := eq_of_heq (hg.trans (hg' _ h1 _))
  rw [ge]
  erw [coGrothendieckPrecomp_ι (Over.forget Y) P U i.inv]
  have hi' : i.hom = (L.scalarOne U.left).hom.app (x U b) := hi
  have hcomp : i.inv ≫ (L.scalarOne U.left).hom.app (x U b) = 𝟙 (x U b) :=
    (congrArg (fun f => i.inv ≫ f) hi'.symm).trans i.inv_hom_id
  exact ((ι P U.left).map_comp _ _).symm.trans
    ((congrArg (ι P U.left).map hcomp).trans ((ι P U.left).map_id _))


/-- The scaled label at zero is the zero label and its comparison
followed by the scalar-zero constraint gives the origin map. -/
theorem chartLabelVerticalZero (s : (O.over Y).obj.obj (op U)) (hs : s = 0)
    (y z w : P.CoGrothendieck) (hy : y = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨U, x U b⟩ : (P.over Y).CoGrothendieck)) (hz : z = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨U, x U 0⟩ : (P.over Y).CoGrothendieck))
    (r : O.obj.obj (op y.base)) (hr : HEq r s)
    (f : z ⟶ w) (hf : ∃ h, f = eqToHom h)
    (g : z ⟶ (⟨y.base, (L.scalar y.base r).obj y.fiber⟩ : P.CoGrothendieck))
    (hg : HEq g ((coGrothendieckPrecomp (Over.forget Y) P).map ((ι (P.over Y) U).map (A.scale U s b _ rfl).inv)))
    (o : w ⟶ (⟨y.base, (L.monoidal y.base).tensorUnit⟩ : P.CoGrothendieck))
    (ho : HEq o ((coGrothendieckPrecomp (Over.forget Y) P).map ((ι (P.over Y) U).map (A.origin U).hom))) :
    let scaled (t : O.obj.obj (op y.base)) : P.CoGrothendieck := ⟨y.base, (L.scalar y.base t).obj y.fiber⟩
    ∃ h : r = 0, g ≫ eqToHom (congrArg scaled h) ≫
      (ι P y.base).map ((L.scalarZero y.base).hom.app y.fiber) = f ≫ o := by
  obtain ⟨e, rfl⟩ := hf
  subst w y z s
  have hr' : r = 0 := eq_of_heq hr
  subst r
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp]
  have h0 : (0 : (ringCatSheaf (O.over Y)).obj.obj (op U)) • b = 0 := zero_smul _ _
  let i := A.scale U 0 b 0 h0.symm
  have hg' (c : N.val.obj (op U)) (hc : c = 0) (k) :
      HEq ((coGrothendieckPrecomp (Over.forget Y) P).map ((ι (P.over Y) U).map (A.scale U 0 b c k).inv)) ((coGrothendieckPrecomp (Over.forget Y) P).map ((ι (P.over Y) U).map i.inv)) := by
    subst c
    rfl
  have ge : g = (coGrothendieckPrecomp (Over.forget Y) P).map ((ι (P.over Y) U).map i.inv) := eq_of_heq (hg.trans (hg' _ h0 _))
  have oe : o = (coGrothendieckPrecomp (Over.forget Y) P).map ((ι (P.over Y) U).map (A.origin U).hom) := eq_of_heq ho
  rw [ge, oe]
  erw [coGrothendieckPrecomp_ι (Over.forget Y) P U i.inv,
    coGrothendieckPrecomp_ι (Over.forget Y) P U (A.origin U).hom]
  have hi : i.hom ≫ (A.origin U).hom = (L.scalarZero U.left).hom.app (x U b) :=
    A.zero U b h0.symm
  have hcomp : i.inv ≫ (L.scalarZero U.left).hom.app (x U b) = (A.origin U).hom := by
    rw [← hi, Iso.inv_hom_id_assoc]
  exact ((ι P U.left).map_comp _ _).symm.trans (congrArg (ι P U.left).map hcomp)

/-- On scaling a test the map to the base chart stays fixed, and its
label on this common object is multiplied by the specified coefficient. -/
theorem chartLabelTestScale {S W C : Scheme.{0}} (p : C ⟶ W) (sU : W ⟶ S)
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
    (w : (schemeStack C).toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)) :
    let T := (schemeStack C).toSchPseudofunctor.CoGrothendieck
    let v : T := ⟨w.base, (src.m w.base t).obj w.fiber⟩
    let u (z : T) := Over.mk (z.fiber.down.as ≫ p)
    let g (z : T) : u z ⟶ Over.mk p := Over.homMk z.fiber.down.as rfl
    let l (z : T) := N.val.map (θ.map (g z)).op a
    u v = u w ∧ HEq (l v) ((show (ringCatSheaf (O.over Y)).obj.obj (op (θ.obj (u w)))
        from e (u w) t) • l w) := by
  intro T v u g l
  have hp : v.fiber.down.as ≫ p = w.fiber.down.as ≫ p := by
    have f := scalarOverAt (schemeStackMap p) (schemeStackMap sU)
      src.action src.action_over w.base t w.fiber
    let q := ((schemeStackMap p).app ⟨op w.base⟩).toFunctor
    have h := Discrete.eq_of_hom (X := (q.obj v.fiber).down) (Y := (q.obj w.fiber).down) f
    dsimp only [q, schemeStackMap_def] at h
    exact h
  let i : u w ⟶ Over.mk p := Over.homMk v.fiber.down.as hp
  have hi : HEq (g v) i := by
    have h (z : w.base ⟶ W) (hz : v.fiber.down.as ≫ p = z) :
        HEq (g v) (Over.homMk v.fiber.down.as hz : Over.mk z ⟶ Over.mk p) := by
      subst z
      rfl
    exact h _ hp
  refine ⟨congrArg Over.mk hp, ?_⟩
  have aux {A B : Over W} (h : A = B) (f : A ⟶ Over.mk p) (j : B ⟶ Over.mk p)
      (hf : HEq f j) : HEq (N.val.map (θ.map f).op a) (N.val.map (θ.map j).op a) := by
    subst B
    obtain rfl := eq_of_heq hf
    rfl
  exact (aux (congrArg Over.mk hp) (g v) i hi).trans (heq_of_eq (hs (u w) t (g w) i rfl))

end HodgeAtoms.Stack
