module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushTorsor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u v w

set_option backward.isDefEq.respectTransparency false in
/-- Whiskering a point model along a functor between the test categories of
geometric objects. -/
def NormalQuotientPointModel.whisker {U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C] {δ : A ⟶ C} {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology D}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {K K' : Type*} [Category* K] [Category* K'] {tests : D ⥤ Over U}
    {geom : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (m : NormalQuotientPointModel δ d tests geom picard) (φ : K' ⥤ K) :
    NormalQuotientPointModel δ d tests (φ ⋙ geom) (φ ⋙ picard) where
  base := Functor.isoWhiskerLeft φ m.base
  groupPoints := m.groupPoints
  conePoints := m.conePoints
  differential := m.differential
  sections z := m.sections (φ.obj z)
  overCone z := m.overCone (φ.obj z)
  equivariant z := m.equivariant (φ.obj z)
  naturality f := m.naturality (φ.map f)

variable {C₀ : Type 1} [Category.{1} C₀] {J₀ : GrothendieckTopology C₀} {q' q : C₀}
  (j : q' ⟶ q) {U' U : Scheme.{0}} {A' C' : Over U'} {A C : Over U}
  [GrpObj A'] [ModObj A' C'] [GrpObj A] [ModObj A C] {δ' : A' ⟶ C'} {δ : A ⟶ C}
  {B₀' B₁' : Sheaf (J₀.over q') AddCommGrpCat.{1}} {d' : B₀' ⟶ B₁'}
  {B₀ B₁ : Sheaf (J₀.over q) AddCommGrpCat.{1}} {d : B₀ ⟶ B₁}
  {K : Type 1} [Category.{0,1} K] {tests' : Over q' ⥤ Over U'} {tests : Over q ⥤ Over U}
  {geom' : K ⥤ (quotientSlice A' C').CoGrothendieck}
  {geom : K ⥤ (quotientSlice A C).CoGrothendieck}
  {picard' : K ⥤ (abelianQuotientStack (J₀.over q') B₀' B₁' d').CoGrothendieck}
  {picard : K ⥤ (abelianQuotientStack (J₀.over q) B₀ B₁ d).CoGrothendieck}
  {h : U' ⟶ U} {a : A'.left ⟶ A.left} {c : C'.left ⟶ C.left}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
/-- The map of Picard torsor sections induced by a geometric pushforward unit
through two point models, transported to the pushforward base. -/
def NormalQuotientPushforward.sectionMap
    (m' : NormalQuotientPointModel δ' d' tests' geom' picard')
    (m : NormalQuotientPointModel δ d tests geom picard)
    (p : NormalQuotientPushforward h a c geom' geom)
    (testsχ : ∀ T : Over q', tests.obj ((Over.map j).obj T) =
      (Over.map h).obj (tests'.obj T))
    (testsχnat : ∀ {T₁ T₂ : Over q'} (φ : T₁ ⟶ T₂),
      (tests.map ((Over.map j).map φ)).left ≫ (eqToHom (testsχ T₂)).left =
        (eqToHom (testsχ T₁)).left ≫ (tests'.map φ).left)
    (β : ∀ x' : K, (picard.obj x').base ≅ (Over.map j).obj (picard'.obj x').base)
    (hβ : ∀ x' : K, (tests.map (β x').hom).left =
      (m.base.inv.app x').left ≫ eqToHom (p.overTest x') ≫ (m'.base.app x').hom.left ≫
        eqToHom (congrArg Over.left (testsχ (picard'.obj x').base)).symm) (x' : K) :
    (picard'.obj x').fiber.torsor.sheaf ⟶
      ((overmapFunctor J₀ j B₀ B₁ d (picard'.obj x').base).obj
        (((abelianQuotientStack (J₀.over q) B₀ B₁ d).map (β x').inv.op.toLoc).toFunctor.obj
          (picard.obj x').fiber)).torsor.sheaf where
  hom :=
    { app := fun W => TypeCat.ofHom fun s =>
        overmapOfSection J₀ j B₀ B₁ d (picard'.obj x').base
          (((abelianQuotientStack (J₀.over q) B₀ B₁ d).map (β x').inv.op.toLoc).toFunctor.obj
            (picard.obj x').fiber) W.unop
          ((m.sections x').hom.app (op (Over.mk ((Over.map j).map W.unop.hom ≫ (β x').inv)))
            (ULift.up (Over.homMk (Over.homMk
              ((eqToHom (testsχ W.unop.left)).left ≫
                ((m'.sections x').inv.app (op W.unop) s).down.left.left ≫ p.unit x') (by
                -- inner over-U compatibility
                have hew : ((m'.sections x').inv.app (op W.unop) s).down.left.left ≫
                    (geom'.obj x').fiber.π.left =
                  (tests'.map W.unop.hom).left ≫ (m'.base.inv.app x').left :=
                  congrArg Over.Hom.left (Over.w
                    ((m'.sections x').inv.app (op W.unop) s).down)
                have hInvW : (m'.base.inv.app x').left ≫ (geom'.obj x').base.hom =
                    (tests'.obj (picard'.obj x').base).hom :=
                  Over.w (m'.base.inv.app x')
                have hEO : eqToHom (p.overTest x').symm ≫ (geom.obj x').base.hom =
                    (geom'.obj x').base.hom ≫ h := by
                  rw [p.overChart x', ← Category.assoc, eqToHom_trans,
                    show eqToHom ((p.overTest x').symm.trans (p.overTest x')) =
                      𝟙 ((geom'.obj x').base.left) from rfl, Category.id_comp]
                show ((eqToHom (testsχ W.unop.left)).left ≫
                    ((m'.sections x').inv.app (op W.unop) s).down.left.left ≫ p.unit x') ≫
                    (geom.obj x').fiber.E.hom =
                  (tests.obj ((Over.map j).obj W.unop.left)).hom
                calc ((eqToHom (testsχ W.unop.left)).left ≫
                      ((m'.sections x').inv.app (op W.unop) s).down.left.left ≫ p.unit x') ≫
                      (geom.obj x').fiber.E.hom
                    = (eqToHom (testsχ W.unop.left)).left ≫
                      (((m'.sections x').inv.app (op W.unop) s).down.left.left ≫
                        (p.unit x' ≫ (geom.obj x').fiber.π.left) ≫ (geom.obj x').base.hom) := by
                      rw [← Over.w (geom.obj x').fiber.π]
                      simp only [Category.assoc]
                  _ = (eqToHom (testsχ W.unop.left)).left ≫
                      (((tests'.map W.unop.hom).left ≫ (m'.base.inv.app x').left ≫
                        eqToHom (p.overTest x').symm) ≫ (geom.obj x').base.hom) := by
                      have hstep : ((m'.sections x').inv.app (op W.unop) s).down.left.left ≫
                          ((geom'.obj x').fiber.π.left ≫ eqToHom (p.overTest x').symm) =
                        (tests'.map W.unop.hom).left ≫ (m'.base.inv.app x').left ≫
                          eqToHom (p.overTest x').symm := by
                        rw [← Category.assoc, hew, Category.assoc]
                      rw [p.overProjection x',
                        ← Category.assoc ((m'.sections x').inv.app (op W.unop) s).down.left.left,
                        hstep]
                  _ = (eqToHom (testsχ W.unop.left)).left ≫
                      ((tests'.obj W.unop.left).hom ≫ h) := by
                      simp only [Category.assoc]
                      rw [hEO, ← Category.assoc (m'.base.inv.app x').left,
                        hInvW, ← Category.assoc
                        ((tests'.map W.unop.hom).left), Over.w (tests'.map W.unop.hom)]
                  _ = (tests.obj ((Over.map j).obj W.unop.left)).hom := by
                      have h1 := Over.w (eqToHom (testsχ W.unop.left))
                      rw [Over.map_obj_hom] at h1
                      exact h1))
              (by
                have hew : ((m'.sections x').inv.app (op W.unop) s).down.left.left ≫
                    (geom'.obj x').fiber.π.left =
                  (tests'.map W.unop.hom).left ≫ (m'.base.inv.app x').left :=
                  congrArg Over.Hom.left (Over.w
                    ((m'.sections x').inv.app (op W.unop) s).down)
                have happ' : (m'.base.app x').hom.left ≫ (m'.base.inv.app x').left = 𝟙 _ :=
                  congrArg Over.Hom.left (congrArg (fun α => α.app x') m'.base.hom_inv_id)
                have hinvm' : (m'.base.inv.app x').left ≫ (m'.base.app x').hom.left = 𝟙 _ :=
                  congrArg Over.Hom.left (congrArg (fun α => α.app x') m'.base.inv_hom_id)
                have happm_inv : (m.base.app x').hom.left ≫ (m.base.inv.app x').left = 𝟙 _ :=
                  congrArg Over.Hom.left (congrArg (fun α => α.app x') m.base.hom_inv_id)
                have hinvm : (m.base.inv.app x').left ≫ (m.base.app x').hom.left = 𝟙 _ :=
                  congrArg Over.Hom.left (congrArg (fun α => α.app x') m.base.inv_hom_id)
                have key : (tests.map (β x').hom).left ≫ (tests.map (β x').inv).left =
                    𝟙 ((tests.obj (picard.obj x').base).left) := by
                  rw [← Over.comp_left, ← Functor.map_comp, (β x').hom_inv_id,
                    tests.map_id, Over.id_left]
                have key2' : ((eqToHom (testsχ (picard'.obj x').base)).left ≫
                      (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                      (m.base.app x').hom.left) ≫ (tests.map (β x').hom).left =
                    𝟙 ((tests.obj ((Over.map j).obj (picard'.obj x').base)).left) := by
                  rw [hβ x']
                  simp only [Category.assoc]
                  rw [← Category.assoc (m.base.app x').hom.left, happm_inv, Category.id_comp,
                    ← Category.assoc (eqToHom (p.overTest x').symm),
                    eqToHom_trans (p.overTest x').symm (p.overTest x'),
                    show eqToHom ((p.overTest x').symm.trans (p.overTest x')) =
                      𝟙 ((geom'.obj x').base.left) from rfl, Category.id_comp,
                    ← Category.assoc (m'.base.inv.app x').left, hinvm', Category.id_comp,
                    Over.eqToHom_left (testsχ (picard'.obj x').base), eqToHom_trans,
                    show eqToHom _ = 𝟙 ((tests.obj ((Over.map j).obj (picard'.obj x').base)).left)
                      from rfl]
                have hβinv : (tests.map (β x').inv).left =
                    (eqToHom (testsχ (picard'.obj x').base)).left ≫
                      (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                      (m.base.app x').hom.left := by
                  calc (tests.map (β x').inv).left
                      = 𝟙 ((tests.obj ((Over.map j).obj (picard'.obj x').base)).left) ≫
                        (tests.map (β x').inv).left := (Category.id_comp _).symm
                    _ = (((eqToHom (testsχ (picard'.obj x').base)).left ≫
                          (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                          (m.base.app x').hom.left) ≫ (tests.map (β x').hom).left) ≫
                        (tests.map (β x').inv).left := by
                      rw [key2']
                    _ = ((eqToHom (testsχ (picard'.obj x').base)).left ≫
                          (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                          (m.base.app x').hom.left) ≫
                        ((tests.map (β x').hom).left ≫ (tests.map (β x').inv).left) :=
                      Category.assoc _ _ _
                    _ = (eqToHom (testsχ (picard'.obj x').base)).left ≫
                          (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                          (m.base.app x').hom.left := by
                      rw [key]
                      exact Category.comp_id _
                apply Over.OverMorphism.ext
                show ((eqToHom (testsχ W.unop.left)).left ≫
                    ((m'.sections x').inv.app (op W.unop) s).down.left.left ≫ p.unit x') ≫
                    (geom.obj x').fiber.π.left =
                  (tests.map ((Over.map j).map W.unop.hom ≫ (β x').inv)).left ≫
                    (m.base.inv.app x').left
                calc ((eqToHom (testsχ W.unop.left)).left ≫
                      ((m'.sections x').inv.app (op W.unop) s).down.left.left ≫ p.unit x') ≫
                      (geom.obj x').fiber.π.left
                    = (eqToHom (testsχ W.unop.left)).left ≫
                      ((tests'.map W.unop.hom).left ≫ (m'.base.inv.app x').left ≫
                        eqToHom (p.overTest x').symm) := by
                      simp only [Category.assoc]
                      rw [p.overProjection x',
                        ← Category.assoc
                          ((m'.sections x').inv.app (op W.unop) s).down.left.left, hew,
                        Category.assoc]
                  _ = (tests.map ((Over.map j).map W.unop.hom ≫ (β x').inv)).left ≫
                      (m.base.inv.app x').left := by
                      rw [Functor.map_comp, Over.comp_left, hβinv]
                      simp only [← Category.assoc]
                      rw [testsχnat W.unop.hom,
                        Category.assoc ((((eqToHom (testsχ W.unop.left)).left ≫
                          (tests'.map W.unop.hom).left) ≫ (m'.base.inv.app x').left) ≫
                          eqToHom (p.overTest x').symm) ((m.base.app x').hom.left)
                          ((m.base.inv.app x').left),
                        happm_inv]
                      apply Eq.symm
                      exact Category.comp_id _))))

      naturality := by
        intro W W' φ
        apply ConcreteCategory.hom_ext
        intro s
        have hinv_all : ∀ t, (m'.sections x').hom.app W
            ((m'.sections x').inv.app W t) = t := fun t =>
          congrFun (congrArg (fun k => k.app W) (m'.sections x').inv_hom_id) t
        have hdown : (((m'.sections x').inv.app (op W'.unop))
            (((picard'.obj x').fiber.torsor.sheaf.obj.map φ) s)).down.left.left =
          (tests'.map φ.unop.left).left ≫
            ((m'.sections x').inv.app (op W.unop) s).down.left.left := by
          have h1 := NatTrans.naturality_apply (m'.sections x').hom φ
            ((m'.sections x').inv.app W s)
          rw [hinv_all s] at h1
          have h2 := congrArg (fun t => (m'.sections x').inv.app W' t) h1
          rw [show ∀ t, (m'.sections x').inv.app W'
              ((m'.sections x').hom.app W' t) = t from fun t =>
            congrFun (congrArg (fun k => k.app W') (m'.sections x').hom_inv_id) t] at h2
          have h3 := congrArg (fun t => t.down.left.left) h2.symm
          simpa using h3
        simp only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply]
        simp only [hdown]
        congr 1
        rw [show ∀ t, (((overmapFunctor J₀ j B₀ B₁ d (picard'.obj x').base).obj
              (((abelianQuotientStack (J₀.over q) B₀ B₁ d).map
                (β x').inv.op.toLoc).toFunctor.obj
                (picard.obj x').fiber)).torsor.sheaf.obj.map φ)
            (overmapOfSection J₀ j B₀ B₁ d (picard'.obj x').base _ W.unop t) =
          overmapOfSection J₀ j B₀ B₁ d (picard'.obj x').base _ W'.unop
            ((((abelianQuotientStack (J₀.over q) B₀ B₁ d).map
                (β x').inv.op.toLoc).toFunctor.obj
                (picard.obj x').fiber).torsor.sheaf.obj.map
              ((overMapSliceForward j (picard'.obj x').base).map φ.unop).op t) from
          fun t => overmapOfSection_map J₀ j B₀ B₁ d (picard'.obj x').base _ φ.unop t]
        congr 1
        have hcompat : ∀ (W₀ : Over (picard'.obj x').base)
            (e : (Over.post tests' ⋙ Over.map (m'.base.inv.app x')).obj W₀ ⟶
              Over.mk (geom'.obj x').fiber.π),
            ((eqToHom (testsχ W₀.left)).left ≫ e.left.left ≫ p.unit x') ≫
                (geom.obj x').fiber.E.hom =
              (tests.obj ((Over.map j).obj W₀.left)).hom ∧
            ((eqToHom (testsχ W₀.left)).left ≫ e.left.left ≫ p.unit x') ≫
                (geom.obj x').fiber.π.left =
              (tests.map ((Over.map j).map W₀.hom ≫ (β x').inv)).left ≫
                (m.base.inv.app x').left := by
          intro W₀ e
          have hew : e.left.left ≫
              (geom'.obj x').fiber.π.left =
            (tests'.map W₀.hom).left ≫ (m'.base.inv.app x').left :=
            congrArg Over.Hom.left (Over.w
              e)
          have hInvW : (m'.base.inv.app x').left ≫ (geom'.obj x').base.hom =
              (tests'.obj (picard'.obj x').base).hom :=
            Over.w (m'.base.inv.app x')
          have hEO : eqToHom (p.overTest x').symm ≫ (geom.obj x').base.hom =
              (geom'.obj x').base.hom ≫ h := by
            rw [p.overChart x', ← Category.assoc, eqToHom_trans,
              show eqToHom ((p.overTest x').symm.trans (p.overTest x')) =
                𝟙 ((geom'.obj x').base.left) from rfl, Category.id_comp]
          have happ' : (m'.base.app x').hom.left ≫ (m'.base.inv.app x').left = 𝟙 _ :=
            congrArg Over.Hom.left (congrArg (fun α => α.app x') m'.base.hom_inv_id)
          have hinvm' : (m'.base.inv.app x').left ≫ (m'.base.app x').hom.left = 𝟙 _ :=
            congrArg Over.Hom.left (congrArg (fun α => α.app x') m'.base.inv_hom_id)
          have happm_inv : (m.base.app x').hom.left ≫ (m.base.inv.app x').left = 𝟙 _ :=
            congrArg Over.Hom.left (congrArg (fun α => α.app x') m.base.hom_inv_id)
          have hinvm : (m.base.inv.app x').left ≫ (m.base.app x').hom.left = 𝟙 _ :=
            congrArg Over.Hom.left (congrArg (fun α => α.app x') m.base.inv_hom_id)
          have key : (tests.map (β x').hom).left ≫ (tests.map (β x').inv).left =
              𝟙 ((tests.obj (picard.obj x').base).left) := by
            rw [← Over.comp_left, ← Functor.map_comp, (β x').hom_inv_id,
              tests.map_id, Over.id_left]
          have key2' : ((eqToHom (testsχ (picard'.obj x').base)).left ≫
                (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                (m.base.app x').hom.left) ≫ (tests.map (β x').hom).left =
              𝟙 ((tests.obj ((Over.map j).obj (picard'.obj x').base)).left) := by
            rw [hβ x']
            simp only [Category.assoc]
            rw [← Category.assoc (m.base.app x').hom.left, happm_inv, Category.id_comp,
              ← Category.assoc (eqToHom (p.overTest x').symm),
              eqToHom_trans (p.overTest x').symm (p.overTest x'),
              show eqToHom ((p.overTest x').symm.trans (p.overTest x')) =
                𝟙 ((geom'.obj x').base.left) from rfl, Category.id_comp,
              ← Category.assoc (m'.base.inv.app x').left, hinvm', Category.id_comp,
              Over.eqToHom_left (testsχ (picard'.obj x').base), eqToHom_trans,
              show eqToHom _ = 𝟙 ((tests.obj ((Over.map j).obj (picard'.obj x').base)).left)
                from rfl]
          have hβinv : (tests.map (β x').inv).left =
              (eqToHom (testsχ (picard'.obj x').base)).left ≫
                (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                (m.base.app x').hom.left := by
            calc (tests.map (β x').inv).left
                = 𝟙 ((tests.obj ((Over.map j).obj (picard'.obj x').base)).left) ≫
                  (tests.map (β x').inv).left := (Category.id_comp _).symm
              _ = (((eqToHom (testsχ (picard'.obj x').base)).left ≫
                    (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                    (m.base.app x').hom.left) ≫ (tests.map (β x').hom).left) ≫
                  (tests.map (β x').inv).left := by
                rw [key2']
              _ = ((eqToHom (testsχ (picard'.obj x').base)).left ≫
                    (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                    (m.base.app x').hom.left) ≫
                  ((tests.map (β x').hom).left ≫ (tests.map (β x').inv).left) :=
                Category.assoc _ _ _
              _ = (eqToHom (testsχ (picard'.obj x').base)).left ≫
                    (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                    (m.base.app x').hom.left := by
                rw [key]
                exact Category.comp_id _
          refine ⟨?_, ?_⟩
          · show ((eqToHom (testsχ W₀.left)).left ≫
                e.left.left ≫ p.unit x') ≫
                (geom.obj x').fiber.E.hom =
              (tests.obj ((Over.map j).obj W₀.left)).hom
            calc ((eqToHom (testsχ W₀.left)).left ≫
                  e.left.left ≫ p.unit x') ≫
                  (geom.obj x').fiber.E.hom
                = (eqToHom (testsχ W₀.left)).left ≫
                  (e.left.left ≫
                    (p.unit x' ≫ (geom.obj x').fiber.π.left) ≫ (geom.obj x').base.hom) := by
                  rw [← Over.w (geom.obj x').fiber.π]
                  simp only [Category.assoc]
              _ = (eqToHom (testsχ W₀.left)).left ≫
                  (((tests'.map W₀.hom).left ≫ (m'.base.inv.app x').left ≫
                    eqToHom (p.overTest x').symm) ≫ (geom.obj x').base.hom) := by
                  have hstep : e.left.left ≫
                      ((geom'.obj x').fiber.π.left ≫ eqToHom (p.overTest x').symm) =
                    (tests'.map W₀.hom).left ≫ (m'.base.inv.app x').left ≫
                      eqToHom (p.overTest x').symm := by
                    rw [← Category.assoc, hew, Category.assoc]
                  rw [p.overProjection x',
                    ← Category.assoc e.left.left,
                    hstep]
              _ = (eqToHom (testsχ W₀.left)).left ≫
                  ((tests'.obj W₀.left).hom ≫ h) := by
                  simp only [Category.assoc]
                  rw [hEO, ← Category.assoc (m'.base.inv.app x').left,
                    hInvW, ← Category.assoc
                    ((tests'.map W₀.hom).left), Over.w (tests'.map W₀.hom)]
              _ = (tests.obj ((Over.map j).obj W₀.left)).hom := by
                  have h1 := Over.w (eqToHom (testsχ W₀.left))
                  rw [Over.map_obj_hom] at h1
                  exact h1
          · show ((eqToHom (testsχ W₀.left)).left ≫
                e.left.left ≫ p.unit x') ≫
                (geom.obj x').fiber.π.left =
              (tests.map ((Over.map j).map W₀.hom ≫ (β x').inv)).left ≫
                (m.base.inv.app x').left
            calc ((eqToHom (testsχ W₀.left)).left ≫
                  e.left.left ≫ p.unit x') ≫
                  (geom.obj x').fiber.π.left
                = (eqToHom (testsχ W₀.left)).left ≫
                  ((tests'.map W₀.hom).left ≫ (m'.base.inv.app x').left ≫
                    eqToHom (p.overTest x').symm) := by
                  simp only [Category.assoc]
                  rw [p.overProjection x',
                    ← Category.assoc
                      e.left.left, hew,
                    Category.assoc]
              _ = (tests.map ((Over.map j).map W₀.hom ≫ (β x').inv)).left ≫
                  (m.base.inv.app x').left := by
                  rw [Functor.map_comp, Over.comp_left, hβinv]
                  simp only [← Category.assoc]
                  rw [testsχnat W₀.hom,
                    Category.assoc ((((eqToHom (testsχ W₀.left)).left ≫
                      (tests'.map W₀.hom).left) ≫ (m'.base.inv.app x').left) ≫
                      eqToHom (p.overTest x').symm) ((m.base.app x').hom.left)
                      ((m.base.inv.app x').left),
                    happm_inv]
                  apply Eq.symm
                  exact Category.comp_id _
        have hnat := NatTrans.naturality_apply (m.sections x').hom
          ((Over.map (β x').inv).map
            ((overMapSliceForward j (picard'.obj x').base).map φ.unop)).op
          (ULift.up (Over.homMk (Over.homMk
            ((eqToHom (testsχ W.unop.left)).left ≫
              ((m'.sections x').inv.app (op W.unop) s).down.left.left ≫ p.unit x')
            ((hcompat W.unop ((m'.sections x').inv.app (op W.unop) s).down).1)) ((by apply Over.OverMorphism.ext; exact (hcompat W.unop ((m'.sections x').inv.app (op W.unop) s).down).2))) :
            ((Over.post tests ⋙ Over.map (m.base.inv.app x')).op ⋙
              yoneda.obj (Over.mk (geom.obj x').fiber.π) ⋙
              uliftFunctor.{1, 0}).obj
              (op ((Over.map (β x').inv).obj
                ((overMapSliceForward j (picard'.obj x').base).obj W.unop))))
        have hext : (Over.homMk (Over.homMk
              ((eqToHom (testsχ W'.unop.left)).left ≫
                ((tests'.map φ.unop.left).left ≫
                  ((m'.sections x').inv.app (op W.unop) s).down.left.left) ≫
                p.unit x') ((hcompat W'.unop (((Over.post tests' ⋙ Over.map (m'.base.inv.app x')).map φ.unop) ≫ ((m'.sections x').inv.app (op W.unop) s).down)).1)) ((by apply Over.OverMorphism.ext; exact (hcompat W'.unop (((Over.post tests' ⋙ Over.map (m'.base.inv.app x')).map φ.unop) ≫ ((m'.sections x').inv.app (op W.unop) s).down)).2)) :
              (Over.post tests ⋙ Over.map (m.base.inv.app x')).obj
                  (Over.mk ((Over.map j).map W'.unop.hom ≫ (β x').inv)) ⟶
                Over.mk (geom.obj x').fiber.π) =
            ((Over.post tests ⋙ Over.map (m.base.inv.app x')).map
              ((Over.map (β x').inv).map
                ((overMapSliceForward j (picard'.obj x').base).map φ.unop))) ≫
              (Over.homMk (Over.homMk
                ((eqToHom (testsχ W.unop.left)).left ≫
                  ((m'.sections x').inv.app (op W.unop) s).down.left.left ≫
                  p.unit x') ((hcompat W.unop ((m'.sections x').inv.app (op W.unop) s).down).1)) ((by apply Over.OverMorphism.ext; exact (hcompat W.unop ((m'.sections x').inv.app (op W.unop) s).down).2)) :
                (Over.post tests ⋙ Over.map (m.base.inv.app x')).obj
                    (Over.mk ((Over.map j).map W.unop.hom ≫ (β x').inv)) ⟶
                  Over.mk (geom.obj x').fiber.π) := by
          apply Over.OverMorphism.ext
          apply Over.OverMorphism.ext
          show (eqToHom (testsχ W'.unop.left)).left ≫
              (tests'.map φ.unop.left).left ≫
              ((m'.sections x').inv.app (op W.unop) s).down.left.left ≫ p.unit x' =
            (tests.map ((Over.map j).map φ.unop.left)).left ≫
              (eqToHom (testsχ W.unop.left)).left ≫
              ((m'.sections x').inv.app (op W.unop) s).down.left.left ≫ p.unit x'
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
            testsχnat φ.unop.left]
        exact (congrArg (fun t => (m.sections x').hom.app
            (op (Over.mk ((Over.map j).map W'.unop.hom ≫ (β x').inv))) t)
          (congrArg ULift.up hext)).trans hnat }

set_option backward.isDefEq.respectTransparency false in
/-- The value of the section map on a section coming from a geometric section
is the section-map of the corresponding geometric section transported along
the unit. -/
theorem NormalQuotientPushforward.sectionMap_apply {x' : K}
    (m' : NormalQuotientPointModel δ' d' tests' geom' picard')
    (m : NormalQuotientPointModel δ d tests geom picard)
    (p : NormalQuotientPushforward h a c geom' geom)
    (testsχ : ∀ T : Over q', tests.obj ((Over.map j).obj T) =
      (Over.map h).obj (tests'.obj T))
    (testsχnat : ∀ {T₁ T₂ : Over q'} (φ : T₁ ⟶ T₂),
      (tests.map ((Over.map j).map φ)).left ≫ (eqToHom (testsχ T₂)).left =
        (eqToHom (testsχ T₁)).left ≫ (tests'.map φ).left)
    (β : ∀ x' : K, (picard.obj x').base ≅ (Over.map j).obj (picard'.obj x').base)
    (hβ : ∀ x' : K, (tests.map (β x').hom).left =
      (m.base.inv.app x').left ≫ eqToHom (p.overTest x') ≫ (m'.base.app x').hom.left ≫
        eqToHom (congrArg Over.left (testsχ (picard'.obj x').base)).symm)
    (W : Over (picard'.obj x').base)
    (e : (Over.post tests' ⋙ Over.map (m'.base.inv.app x')).obj W ⟶
      Over.mk (geom'.obj x').fiber.π) :
    ∃ e₀ : (Over.post tests ⋙ Over.map (m.base.inv.app x')).obj
        (Over.mk ((Over.map j).map W.hom ≫ (β x').inv)) ⟶ Over.mk (geom.obj x').fiber.π,
      e₀.left.left = eqToHom (congrArg Over.left (testsχ W.left)) ≫ e.left.left ≫ p.unit x' ∧
      (NormalQuotientPushforward.sectionMap j m' m p testsχ testsχnat β hβ x').hom.app (op W)
          ((m'.sections x').hom.app (op W) (ULift.up e)) =
        overmapOfSection J₀ j B₀ B₁ d (picard'.obj x').base
          (((abelianQuotientStack (J₀.over q) B₀ B₁ d).map (β x').inv.op.toLoc).toFunctor.obj
            (picard.obj x').fiber) W
          ((m.sections x').hom.app
            (op (Over.mk ((Over.map j).map W.hom ≫ (β x').inv))) (ULift.up e₀)) := by
    refine ⟨Over.homMk (Over.homMk
    ((eqToHom (testsχ W.left)).left ≫ e.left.left ≫ p.unit x') (by
                have hew : e.left.left ≫
                    (geom'.obj x').fiber.π.left =
                  (tests'.map W.hom).left ≫ (m'.base.inv.app x').left :=
                  congrArg Over.Hom.left (Over.w
                    e)
                have hInvW : (m'.base.inv.app x').left ≫ (geom'.obj x').base.hom =
                    (tests'.obj (picard'.obj x').base).hom :=
                  Over.w (m'.base.inv.app x')
                have hEO : eqToHom (p.overTest x').symm ≫ (geom.obj x').base.hom =
                    (geom'.obj x').base.hom ≫ h := by
                  rw [p.overChart x', ← Category.assoc, eqToHom_trans,
                    show eqToHom ((p.overTest x').symm.trans (p.overTest x')) =
                      𝟙 ((geom'.obj x').base.left) from rfl, Category.id_comp]
                show ((eqToHom (testsχ W.left)).left ≫
                    e.left.left ≫ p.unit x') ≫
                    (geom.obj x').fiber.E.hom =
                  (tests.obj ((Over.map j).obj W.left)).hom
                calc ((eqToHom (testsχ W.left)).left ≫
                      e.left.left ≫ p.unit x') ≫
                      (geom.obj x').fiber.E.hom
                    = (eqToHom (testsχ W.left)).left ≫
                      (e.left.left ≫
                        (p.unit x' ≫ (geom.obj x').fiber.π.left) ≫ (geom.obj x').base.hom) := by
                      rw [← Over.w (geom.obj x').fiber.π]
                      simp only [Category.assoc]
                  _ = (eqToHom (testsχ W.left)).left ≫
                      (((tests'.map W.hom).left ≫ (m'.base.inv.app x').left ≫
                        eqToHom (p.overTest x').symm) ≫ (geom.obj x').base.hom) := by
                      have hstep : e.left.left ≫
                          ((geom'.obj x').fiber.π.left ≫ eqToHom (p.overTest x').symm) =
                        (tests'.map W.hom).left ≫ (m'.base.inv.app x').left ≫
                          eqToHom (p.overTest x').symm := by
                        show e.left.left ≫ ((geom'.obj x').fiber.π.left ≫ eqToHom (p.overTest x').symm) =
                          (tests'.map W.hom).left ≫ (m'.base.inv.app x').left ≫
                            eqToHom (p.overTest x').symm
                        rw [← Category.assoc, hew, Category.assoc]
                      rw [p.overProjection x',
                        ← Category.assoc e.left.left,
                        hstep]
                  _ = (eqToHom (testsχ W.left)).left ≫
                      ((tests'.obj W.left).hom ≫ h) := by
                      rw [Category.assoc ((tests'.map W.hom).left)
                          ((m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm)
                          ((geom.obj x').base.hom),
                        Category.assoc (m'.base.inv.app x').left
                          (eqToHom (p.overTest x').symm) ((geom.obj x').base.hom),
                        hEO, ← Category.assoc (m'.base.inv.app x').left, hInvW,
                        ← Category.assoc ((tests'.map W.hom).left),
                        Over.w (tests'.map W.hom)]
                  _ = (tests.obj ((Over.map j).obj W.left)).hom := by
                      have h1 := Over.w (eqToHom (testsχ W.left))
                      rw [Over.map_obj_hom] at h1
                      exact h1)) (by
                have hew : e.left.left ≫
                    (geom'.obj x').fiber.π.left =
                  (tests'.map W.hom).left ≫ (m'.base.inv.app x').left :=
                  congrArg Over.Hom.left (Over.w
                    e)
                have happ' : (m'.base.app x').hom.left ≫ (m'.base.inv.app x').left = 𝟙 _ :=
                  congrArg Over.Hom.left (congrArg (fun α => α.app x') m'.base.hom_inv_id)
                have hinvm' : (m'.base.inv.app x').left ≫ (m'.base.app x').hom.left = 𝟙 _ :=
                  congrArg Over.Hom.left (congrArg (fun α => α.app x') m'.base.inv_hom_id)
                have happm_inv : (m.base.app x').hom.left ≫ (m.base.inv.app x').left = 𝟙 _ :=
                  congrArg Over.Hom.left (congrArg (fun α => α.app x') m.base.hom_inv_id)
                have hinvm : (m.base.inv.app x').left ≫ (m.base.app x').hom.left = 𝟙 _ :=
                  congrArg Over.Hom.left (congrArg (fun α => α.app x') m.base.inv_hom_id)
                have key : (tests.map (β x').hom).left ≫ (tests.map (β x').inv).left =
                    𝟙 ((tests.obj (picard.obj x').base).left) := by
                  rw [← Over.comp_left, ← Functor.map_comp, (β x').hom_inv_id,
                    tests.map_id, Over.id_left]
                have key2' : ((eqToHom (testsχ (picard'.obj x').base)).left ≫
                      (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                      (m.base.app x').hom.left) ≫ (tests.map (β x').hom).left =
                    𝟙 ((tests.obj ((Over.map j).obj (picard'.obj x').base)).left) := by
                  rw [hβ x']
                  show ((eqToHom (testsχ (picard'.obj x').base)).left ≫
                      (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                      (m.base.app x').hom.left) ≫
                    ((m.base.inv.app x').left ≫ eqToHom (p.overTest x') ≫
                      (m'.base.app x').hom.left ≫
                      eqToHom (congrArg Over.left (testsχ (picard'.obj x').base)).symm) =
                    𝟙 ((tests.obj ((Over.map j).obj (picard'.obj x').base)).left)
                  simp only [Functor.comp_obj, Category.assoc]
                  rw [← Category.assoc (m.base.app x').hom.left, happm_inv, Category.id_comp,
                    ← Category.assoc (eqToHom (p.overTest x').symm),
                    eqToHom_trans (p.overTest x').symm (p.overTest x'),
                    show eqToHom ((p.overTest x').symm.trans (p.overTest x')) =
                      𝟙 ((geom'.obj x').base.left) from rfl, Category.id_comp,
                    ← Category.assoc (m'.base.inv.app x').left, hinvm', Category.id_comp,
                    Over.eqToHom_left (testsχ (picard'.obj x').base), eqToHom_trans,
                    show eqToHom _ = 𝟙 ((tests.obj ((Over.map j).obj (picard'.obj x').base)).left)
                      from rfl]
                have hβinv : (tests.map (β x').inv).left =
                    (eqToHom (testsχ (picard'.obj x').base)).left ≫
                      (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                      (m.base.app x').hom.left := by
                  calc (tests.map (β x').inv).left
                      = 𝟙 ((tests.obj ((Over.map j).obj (picard'.obj x').base)).left) ≫
                        (tests.map (β x').inv).left := (Category.id_comp _).symm
                    _ = (((eqToHom (testsχ (picard'.obj x').base)).left ≫
                          (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                          (m.base.app x').hom.left) ≫ (tests.map (β x').hom).left) ≫
                        (tests.map (β x').inv).left := by
                      rw [key2']
                    _ = ((eqToHom (testsχ (picard'.obj x').base)).left ≫
                          (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                          (m.base.app x').hom.left) ≫
                        ((tests.map (β x').hom).left ≫ (tests.map (β x').inv).left) :=
                      Category.assoc _ _ _
                    _ = (eqToHom (testsχ (picard'.obj x').base)).left ≫
                          (m'.base.inv.app x').left ≫ eqToHom (p.overTest x').symm ≫
                          (m.base.app x').hom.left := by
                      rw [key]
                      exact Category.comp_id _
                apply Over.OverMorphism.ext
                show ((eqToHom (testsχ W.left)).left ≫
                    e.left.left ≫ p.unit x') ≫
                    (geom.obj x').fiber.π.left =
                  (tests.map ((Over.map j).map W.hom ≫ (β x').inv)).left ≫
                    (m.base.inv.app x').left
                calc ((eqToHom (testsχ W.left)).left ≫
                      e.left.left ≫ p.unit x') ≫
                      (geom.obj x').fiber.π.left
                    = (eqToHom (testsχ W.left)).left ≫
                      ((tests'.map W.hom).left ≫ (m'.base.inv.app x').left ≫
                        eqToHom (p.overTest x').symm) := by
                      simp only [Category.assoc]
                      rw [p.overProjection x',
                        ← Category.assoc
                          e.left.left, hew,
                        Category.assoc]
                  _ = (tests.map ((Over.map j).map W.hom ≫ (β x').inv)).left ≫
                      (m.base.inv.app x').left := by
                      rw [Functor.map_comp, Over.comp_left, hβinv]
                      simp only [← Category.assoc]
                      rw [testsχnat W.hom,
                        Category.assoc ((((eqToHom (testsχ W.left)).left ≫
                          (tests'.map W.hom).left) ≫ (m'.base.inv.app x').left) ≫
                          eqToHom (p.overTest x').symm) ((m.base.app x').hom.left)
                          ((m.base.inv.app x').left),
                        happm_inv]
                      apply Eq.symm
                      exact Category.comp_id _),
      by
        show (eqToHom (testsχ W.left)).left ≫ e.left.left ≫ p.unit x' =
          eqToHom (congrArg Over.left (testsχ W.left)) ≫ e.left.left ≫ p.unit x'
        rw [Over.eqToHom_left], ?_⟩
    have hinv : ∀ s, (m'.sections x').inv.app (op W)
        ((m'.sections x').hom.app (op W) s) = s := fun s =>
      congrFun (congrArg (fun k => k.app (op W)) (m'.sections x').hom_inv_id) s
    simp only [NormalQuotientPushforward.sectionMap, TypeCat.ofHom_apply]
    simp only [hinv]

set_option backward.isDefEq.respectTransparency false in
/-- The section map of a geometric pushforward is equivariant along the group
map, read through the two point models and the point compatibility. -/
theorem NormalQuotientPushforward.sectionMap_equivariant
    (m' : NormalQuotientPointModel δ' d' tests' geom' picard')
    (m : NormalQuotientPointModel δ d tests geom picard)
    (p : NormalQuotientPushforward h a c geom' geom)
    (testsχ : ∀ T : Over q', tests.obj ((Over.map j).obj T) =
      (Over.map h).obj (tests'.obj T))
    (testsχnat : ∀ {T₁ T₂ : Over q'} (φ : T₁ ⟶ T₂),
      (tests.map ((Over.map j).map φ)).left ≫ (eqToHom (testsχ T₂)).left =
        (eqToHom (testsχ T₁)).left ≫ (tests'.map φ).left)
    (β : ∀ x' : K, (picard.obj x').base ≅ (Over.map j).obj (picard'.obj x').base)
    (hβ : ∀ x' : K, (tests.map (β x').hom).left =
      (m.base.inv.app x').left ≫ eqToHom (p.overTest x') ≫ (m'.base.app x').hom.left ≫
        eqToHom (congrArg Over.left (testsχ (picard'.obj x').base)).symm)
    (l : B₀' ⟶ (J₀.overMapPullback AddCommGrpCat j).obj B₀)
    (X : Over (picard'.obj x').base)
    (a' : (B₀'.over (picard'.obj x').base).obj.obj (op X))
    (p' : (picard'.obj x').fiber.torsor.sheaf.obj.obj (op X))
    (hl : ∀ (T : Over q') (x : tests'.obj T ⟶ A') (y : tests.obj ((Over.map j).obj T) ⟶ A),
      y.left = (eqToHom (testsχ T) :
          tests.obj ((Over.map j).obj T) ⟶ (Over.map h).obj (tests'.obj T)).left ≫
        x.left ≫ a →
      l.hom.app (op T) (m'.groupPoints.hom.app (op T) (ULift.up x)) =
        m.groupPoints.hom.app (op ((Over.map j).obj T)) (ULift.up y)) :
    (NormalQuotientPushforward.sectionMap j m' m p testsχ testsχnat β hβ x').hom.app (op X)
        (abelianSheafToGrpSheafObjEquiv (B₀'.over (picard'.obj x').base) (op X)
          (Multiplicative.ofAdd a') • p') =
      abelianSheafToGrpSheafObjEquiv
          (((J₀.overMapPullback AddCommGrpCat j).obj B₀).over (picard'.obj x').base) (op X)
          (Multiplicative.ofAdd
            ((((J₀.over q').overPullback AddCommGrpCat (picard'.obj x').base).map l).hom.app
              (op X) a')) •
        (NormalQuotientPushforward.sectionMap j m' m p testsχ testsχnat β hβ x').hom.app
          (op X) p' := by
  set v := ((m'.groupPoints.inv.app (op X.left)) a').down with hv_def
  have hv : m'.groupPoints.hom.app (op X.left) (ULift.up v) = a' :=
    congrFun (congrArg (fun k => k.app (op X.left)) m'.groupPoints.inv_hom_id) a'
  set e := ((m'.sections x').inv.app (op X) p').down with he_def
  have hp : (m'.sections x').hom.app (op X) (ULift.up e) = p' :=
    congrFun (congrArg (fun k => k.app (op X)) (m'.sections x').inv_hom_id) p'
  obtain ⟨ve, hve_left, hve⟩ := m'.equivariant x' X v e
  rw [hv, hp] at hve
  obtain ⟨s₁, hs₁left, hs₁app⟩ :=
    NormalQuotientPushforward.sectionMap_apply j m' m p testsχ testsχnat β hβ X ve
  obtain ⟨s₀, hs₀left, hs₀app⟩ :=
    NormalQuotientPushforward.sectionMap_apply j m' m p testsχ testsχnat β hβ X e
  obtain ⟨v₀, e₁, hv₀, he₁, hact⟩ := p.equivariant x' (tests'.obj X.left) v e.left
  set v₀' : tests.obj ((Over.map j).obj X.left) ⟶ A :=
    eqToHom (testsχ X.left) ≫ v₀ with hv₀'_def
  have hv₀'left : v₀'.left = Over.Hom.left (eqToHom (testsχ X.left)) ≫ v.left ≫ a := by
    rw [hv₀'_def, Over.comp_left, hv₀]
  have hlapp : l.hom.app (op X.left) a' =
      m.groupPoints.hom.app (op (Over.mk ((Over.map j).map X.hom ≫ (β x').inv)).left) (ULift.up v₀') := by
    rw [← hv]
    exact hl X.left v v₀' hv₀'left
  obtain ⟨ve', hve'left, hve'⟩ := m.equivariant x'
    (Over.mk ((Over.map j).map X.hom ≫ (β x').inv)) v₀' s₀
  have hs₀eq : s₀.left = eqToHom (testsχ X.left) ≫ e₁ := by
    apply Over.OverMorphism.ext
    rw [hs₀left, ← Over.eqToHom_left, Over.comp_left, he₁]
  have hliftcomp : ∀ {W Y : Over U} {f : W ⟶ A} {g : W ⟶ Y}
      {T : Over U} (h : T ⟶ W),
      CartesianMonoidalCategory.lift (h ≫ f) (h ≫ g) =
        h ≫ CartesianMonoidalCategory.lift f g := by
    intro W Y f g T h
    apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
  have hkeyO : (CartesianMonoidalCategory.lift v₀' s₀.left ≫
        γ[A, (geom.obj x').fiber.E]) =
      eqToHom (testsχ X.left) ≫
        (CartesianMonoidalCategory.lift v₀ e₁ ≫ γ[A, (geom.obj x').fiber.E]) := by
    rw [hs₀eq, hv₀'_def, hliftcomp]
    simp only [Category.assoc]
  have hkey : ve' = s₁ := by
    apply Over.OverMorphism.ext
    apply Over.OverMorphism.ext
    have h1 : ve'.left.left =
        (CartesianMonoidalCategory.lift v₀' s₀.left ≫
          γ[A, (geom.obj x').fiber.E]).left :=
      congrArg Over.Hom.left hve'left
    have h2 : ve.left.left = (CartesianMonoidalCategory.lift v e.left ≫
          γ[A', (geom'.obj x').fiber.E]).left :=
      congrArg Over.Hom.left hve_left
    calc ve'.left.left
        = (CartesianMonoidalCategory.lift v₀' s₀.left ≫
            γ[A, (geom.obj x').fiber.E]).left := h1
      _ = (eqToHom (testsχ X.left) ≫ (CartesianMonoidalCategory.lift v₀ e₁ ≫
            γ[A, (geom.obj x').fiber.E])).left :=
          congrArg Over.Hom.left hkeyO
      _ = Over.Hom.left (eqToHom (testsχ X.left)) ≫
            (CartesianMonoidalCategory.lift v₀ e₁ ≫
              γ[A, (geom.obj x').fiber.E]).left := rfl
      _ = Over.Hom.left (eqToHom (testsχ X.left)) ≫
            ((CartesianMonoidalCategory.lift v e.left ≫
              γ[A', (geom'.obj x').fiber.E]).left ≫ p.unit x') := by
          rw [hact]
      _ = s₁.left.left := by
          rw [hs₁left, ← Over.eqToHom_left, h2]
  have step1 : (NormalQuotientPushforward.sectionMap j m' m p testsχ testsχnat β hβ x').hom.app (op X)
        (abelianSheafToGrpSheafObjEquiv (B₀'.over (picard'.obj x').base) (op X)
          (Multiplicative.ofAdd a') • p') =
      (NormalQuotientPushforward.sectionMap j m' m p testsχ testsχnat β hβ x').hom.app (op X)
        ((m'.sections x').hom.app (op X) (ULift.up ve)) :=
    congrArg _ hve.symm
  rw [step1, hs₁app]
  congr 1
  rw [← hkey, hve', ← hp, hs₀app, overmapOfSection_smul]
  congr 1
  rw [← hlapp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The section map of a geometric pushforward is compatible with the maps to
the target sheaves, read through the two point models and the point
compatibility. -/
theorem NormalQuotientPushforward.sectionMap_toB
    (m' : NormalQuotientPointModel δ' d' tests' geom' picard')
    (m : NormalQuotientPointModel δ d tests geom picard)
    (p : NormalQuotientPushforward h a c geom' geom)
    (testsχ : ∀ T : Over q', tests.obj ((Over.map j).obj T) =
      (Over.map h).obj (tests'.obj T))
    (testsχnat : ∀ {T₁ T₂ : Over q'} (φ : T₁ ⟶ T₂),
      (tests.map ((Over.map j).map φ)).left ≫ (eqToHom (testsχ T₂)).left =
        (eqToHom (testsχ T₁)).left ≫ (tests'.map φ).left)
    (β : ∀ x' : K, (picard.obj x').base ≅ (Over.map j).obj (picard'.obj x').base)
    (hβ : ∀ x' : K, (tests.map (β x').hom).left =
      (m.base.inv.app x').left ≫ eqToHom (p.overTest x') ≫ (m'.base.app x').hom.left ≫
        eqToHom (congrArg Over.left (testsχ (picard'.obj x').base)).symm)
    (r : B₁' ⟶ (J₀.overMapPullback AddCommGrpCat j).obj B₁)
    (hr : ∀ (T : Over q') (x : tests'.obj T ⟶ C') (y : tests.obj ((Over.map j).obj T) ⟶ C),
      y.left = (eqToHom (testsχ T) :
          tests.obj ((Over.map j).obj T) ⟶ (Over.map h).obj (tests'.obj T)).left ≫
        x.left ≫ c →
      r.hom.app (op T) (m'.conePoints.hom.app (op T) (ULift.up x)) =
        m.conePoints.hom.app (op ((Over.map j).obj T)) (ULift.up y))
    (X : Over (picard'.obj x').base)
    (p' : (picard'.obj x').fiber.torsor.sheaf.obj.obj (op X)) :
    (((overmapFunctor J₀ j B₀ B₁ d (picard'.obj x').base).obj
        (((abelianQuotientStack (J₀.over q) B₀ B₁ d).map (β x').inv.op.toLoc).toFunctor.obj
          (picard.obj x').fiber)).toB X
        ((NormalQuotientPushforward.sectionMap j m' m p testsχ testsχnat β hβ x').hom.app
          (op X) p')) =
      ((((J₀.over q').overPullback AddCommGrpCat (picard'.obj x').base).map r).hom.app (op X))
        ((picard'.obj x').fiber.toB X p') := by
  set e := ((m'.sections x').inv.app (op X) p').down with he_def
  have hp : (m'.sections x').hom.app (op X) (ULift.up e) = p' :=
    congrFun (congrArg (fun k => k.app (op X)) (m'.sections x').inv_hom_id) p'
  obtain ⟨s₀, hs₀left, hs₀app⟩ :=
    NormalQuotientPushforward.sectionMap_apply j m' m p testsχ testsχnat β hβ X e
  have hy : (s₀.left ≫ (geom.obj x').fiber.eps).left =
      (eqToHom (testsχ X.left) :
          tests.obj ((Over.map j).obj X.left) ⟶ (Over.map h).obj (tests'.obj X.left)).left ≫
        (e.left ≫ (geom'.obj x').fiber.eps).left ≫ c := by
    rw [Over.comp_left, hs₀left, ← Over.eqToHom_left, Over.comp_left]
    simp only [Category.assoc]
    rw [p.overCone x']
  have htop : (picard.obj x').fiber.toB
        (Over.mk ((Over.map j).map X.hom ≫ (β x').inv))
        ((m.sections x').hom.app
          (op (Over.mk ((Over.map j).map X.hom ≫ (β x').inv))) (ULift.up s₀)) =
      m.conePoints.hom.app (op ((Over.map j).obj X.left))
        (ULift.up (s₀.left ≫ (geom.obj x').fiber.eps)) :=
    m.overCone x' _ s₀
  have hbot : (picard'.obj x').fiber.toB X
        ((m'.sections x').hom.app (op X) (ULift.up e)) =
      m'.conePoints.hom.app (op X.left)
        (ULift.up (e.left ≫ (geom'.obj x').fiber.eps)) :=
    m'.overCone x' X e
  have hrr : r.hom.app (op X.left)
        (m'.conePoints.hom.app (op X.left)
          (ULift.up (e.left ≫ (geom'.obj x').fiber.eps))) =
      m.conePoints.hom.app (op ((Over.map j).obj X.left))
        (ULift.up (s₀.left ≫ (geom.obj x').fiber.eps)) :=
    hr X.left _ _ hy
  rw [← hp, hs₀app, hbot, overmapFunctor_toB]
  exact htop.trans hrr.symm

set_option backward.isDefEq.respectTransparency false in
/-- The section map of a geometric pushforward induces an isomorphism from the
pushforward of the source quotient object to the overmap transport of the
target quotient object. -/
theorem NormalQuotientPushforward.exists_pushforwardIso
    (m' : NormalQuotientPointModel δ' d' tests' geom' picard')
    (m : NormalQuotientPointModel δ d tests geom picard)
    (p : NormalQuotientPushforward h a c geom' geom)
    (testsχ : ∀ T : Over q', tests.obj ((Over.map j).obj T) =
      (Over.map h).obj (tests'.obj T))
    (testsχnat : ∀ {T₁ T₂ : Over q'} (φ : T₁ ⟶ T₂),
      (tests.map ((Over.map j).map φ)).left ≫ (eqToHom (testsχ T₂)).left =
        (eqToHom (testsχ T₁)).left ≫ (tests'.map φ).left)
    (β : ∀ x' : K, (picard.obj x').base ≅ (Over.map j).obj (picard'.obj x').base)
    (hβ : ∀ x' : K, (tests.map (β x').hom).left =
      (m.base.inv.app x').left ≫ eqToHom (p.overTest x') ≫ (m'.base.app x').hom.left ≫
        eqToHom (congrArg Over.left (testsχ (picard'.obj x').base)).symm)
    [HasWeakSheafify ((J₀.over q').over (picard'.obj x').base) (Type 1)]
    [((J₀.over q').over (picard'.obj x').base).WEqualsLocallyBijective (Type 1)]
    (l : B₀' ⟶ (J₀.overMapPullback AddCommGrpCat j).obj B₀)
    (r : B₁' ⟶ (J₀.overMapPullback AddCommGrpCat j).obj B₁)
    (comm : ((J₀.over q').overPullback AddCommGrpCat (picard'.obj x').base).map d' ≫
        ((J₀.over q').overPullback AddCommGrpCat (picard'.obj x').base).map r =
      ((J₀.over q').overPullback AddCommGrpCat (picard'.obj x').base).map l ≫
        ((J₀.over q').overPullback AddCommGrpCat (picard'.obj x').base).map
          ((J₀.overMapPullback AddCommGrpCat j).map d))
    (hl : ∀ (T : Over q') (x : tests'.obj T ⟶ A') (y : tests.obj ((Over.map j).obj T) ⟶ A),
      y.left = (eqToHom (testsχ T) :
          tests.obj ((Over.map j).obj T) ⟶ (Over.map h).obj (tests'.obj T)).left ≫
        x.left ≫ a →
      l.hom.app (op T) (m'.groupPoints.hom.app (op T) (ULift.up x)) =
        m.groupPoints.hom.app (op ((Over.map j).obj T)) (ULift.up y))
    (hr : ∀ (T : Over q') (x : tests'.obj T ⟶ C') (y : tests.obj ((Over.map j).obj T) ⟶ C),
      y.left = (eqToHom (testsχ T) :
          tests.obj ((Over.map j).obj T) ⟶ (Over.map h).obj (tests'.obj T)).left ≫
        x.left ≫ c →
      r.hom.app (op T) (m'.conePoints.hom.app (op T) (ULift.up x)) =
        m.conePoints.hom.app (op ((Over.map j).obj T)) (ULift.up y)) :
    ∃ e : QuotientObject.pushforwardObj
        (((J₀.over q').overPullback AddCommGrpCat (picard'.obj x').base).map l)
        (((J₀.over q').overPullback AddCommGrpCat (picard'.obj x').base).map r) comm
        (picard'.obj x').fiber ≅
      (overmapFunctor J₀ j B₀ B₁ d (picard'.obj x').base).obj
        (((abelianQuotientStack (J₀.over q) B₀ B₁ d).map (β x').inv.op.toLoc).toFunctor.obj
          (picard.obj x').fiber),
      ∀ (X : Over (picard'.obj x').base)
        (p' : (picard'.obj x').fiber.torsor.sheaf.obj.obj (op X)),
      e.hom.toIso.hom.hom.hom.app (op X)
          (((picard'.obj x').fiber.torsor.toMap
            ((abelianSheafToGrpSheaf ((J₀.over q').over (picard'.obj x').base)).map
              (((J₀.over q').overPullback AddCommGrpCat (picard'.obj x').base).map l))).hom.app
            (op X) p') =
        (NormalQuotientPushforward.sectionMap j m' m p testsχ testsχnat β hβ x').hom.app
          (op X) p' :=
  QuotientObject.pushforwardIsoOfMap comm (picard'.obj x').fiber _
    (NormalQuotientPushforward.sectionMap j m' m p testsχ testsχnat β hβ x')
    (fun X a' p' => NormalQuotientPushforward.sectionMap_equivariant j m' m p testsχ
      testsχnat β hβ l X a' p' hl)
    (fun X p' => NormalQuotientPushforward.sectionMap_toB j m' m p testsχ testsχnat β hβ
      r hr X p')

end HodgeAtoms.Stack
