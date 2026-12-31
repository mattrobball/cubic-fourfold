module

public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.quotient_factorization_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy_public.IsDualLinearFormsMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.basic_setup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.total_space_helpers

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

universe u

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m
set_option quotPrecheck false in
local notation "RelativeLine" X:arg => Over.mk (𝔸(PUnit.{1}; X) ↘ X)

/-- Helper: naturality of scalar multiplication by a global section on `LinearForms`. -/
lemma linearForms_map_comp_globalSectionsSmul {X : Scheme.{u}} (M : X.Modules)
    {T T' : Over X} (u : T' ⟶ T)
    (s : (PB T).obj M ⟶ (PB T).obj (UnitModule X)) (r : Γ(T.left, ⊤)) :
    ((LinearForms M (UnitModule X)).map u.op
        (s ≫ Scheme.Modules.globalSectionsSmul ((PB T).obj (UnitModule X)) r) :
        (PB T').obj M ⟶ (PB T').obj (UnitModule X)) =
      ((LinearForms M (UnitModule X)).map u.op s :
          (PB T').obj M ⟶ (PB T').obj (UnitModule X)) ≫
        Scheme.Modules.globalSectionsSmul ((PB T').obj (UnitModule X)) (u.left.appTop r) := by
  let sm := Scheme.Modules.globalSectionsSmul ((PB T').obj (UnitModule X)) (u.left.appTop r)
  have h1 := totalSpace_linearForms_map_eq M u (s ≫ Scheme.Modules.globalSectionsSmul ((PB T).obj (UnitModule X)) r)
  have h2 := totalSpace_linearForms_map_eq M u s
  have hmid :
      (Scheme.Modules.pullbackCongr (Over.w u)).inv.app M ≫
          (Scheme.Modules.pullbackComp u.left T.hom).inv.app M ≫
            (Scheme.Modules.pullback u.left).map
              (s ≫ Scheme.Modules.globalSectionsSmul ((PB T).obj (UnitModule X)) r) ≫
              (Scheme.Modules.pullbackComp u.left T.hom).hom.app (UnitModule X) ≫
                (Scheme.Modules.pullbackCongr (Over.w u)).hom.app (UnitModule X) =
        ((Scheme.Modules.pullbackCongr (Over.w u)).inv.app M ≫
          (Scheme.Modules.pullbackComp u.left T.hom).inv.app M ≫
            (Scheme.Modules.pullback u.left).map s ≫
              (Scheme.Modules.pullbackComp u.left T.hom).hom.app (UnitModule X) ≫
                (Scheme.Modules.pullbackCongr (Over.w u)).hom.app (UnitModule X)) ≫ sm := by
    dsimp only [sm]
    rw [Functor.map_comp, Scheme.Modules.pullback_map_globalSectionsSmul]
    simp only [Category.assoc, Scheme.Modules.globalSectionsSmul_naturality]
  exact h1.trans (hmid.trans (congrArg (· ≫ sm) h2.symm))

/-- Helper: `LinearForms` map is additive on sections. -/
lemma linearForms_map_add {X : Scheme.{u}} (M : X.Modules)
    {T T' : Over X} (u : T' ⟶ T)
    (s₁ s₂ : (PB T).obj M ⟶ (PB T).obj (UnitModule X)) :
    let m (s : (PB T).obj M ⟶ (PB T).obj (UnitModule X)) :
        (PB T').obj M ⟶ (PB T').obj (UnitModule X) :=
      (LinearForms M (UnitModule X)).map u.op s
    m (s₁ + s₂) = m s₁ + m s₂ := by
  intro m
  have h1 := totalSpace_linearForms_map_eq M u (s₁ + s₂)
  have h2 := totalSpace_linearForms_map_eq M u s₁
  have h3 := totalSpace_linearForms_map_eq M u s₂
  refine h1.trans (Eq.trans ?_ (congrArg₂ (· + ·) h2.symm h3.symm))
  rw [Functor.map_add]
  simp only [Preadditive.comp_add, Preadditive.add_comp]
  rfl

/-- Scalar multiplication by `r : Γ(T.left, ⊤)` on a slice sheaf `G.over T` modelling
`LinearForms M (UnitModule X)`. -/
def linearFormsSliceScale {X : Scheme.{u}} {M : X.Modules}
    {G : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u}}
    (e : G.obj ⋙ forget AddCommGrpCat ≅ LinearForms M (UnitModule X))
    (hAdd : LinearFormsModelAdditive e)
    (T : Over X) (r : Γ(T.left, ⊤)) :
    ((Scheme.fppfTopology.over X).overPullback AddCommGrpCat.{u} T).obj G ⟶
      ((Scheme.fppfTopology.over X).overPullback AddCommGrpCat.{u} T).obj G :=
  ObjectProperty.homMk
    { app := fun L => AddCommGrpCat.ofHom
        { toFun := fun x =>
            e.inv.app (op L.unop.left)
              ((e.hom.app (op L.unop.left) x :
                  (PB L.unop.left).obj M ⟶ (PB L.unop.left).obj (UnitModule X)) ≫
                Scheme.Modules.globalSectionsSmul ((PB L.unop.left).obj (UnitModule X))
                  (L.unop.hom.left.appTop r))
          map_zero' := by
            let val (z : G.obj.obj (op L.unop.left)) :
                (PB L.unop.left).obj M ⟶ (PB L.unop.left).obj (UnitModule X) :=
              e.hom.app (op L.unop.left) z
            let sm := Scheme.Modules.globalSectionsSmul ((PB L.unop.left).obj (UnitModule X))
              (L.unop.hom.left.appTop r)
            have h0 : val 0 = 0 := LinearFormsModelAdditive_zero hAdd L.unop.left
            apply (e.app (op L.unop.left)).toEquiv.injective
            change val (e.inv.app (op L.unop.left) (val 0 ≫ sm)) = val 0
            have h1 : val (e.inv.app (op L.unop.left) (val 0 ≫ sm)) = val 0 ≫ sm :=
              (e.app (op L.unop.left)).toEquiv.apply_symm_apply (val 0 ≫ sm)
            exact h1.trans (by rw [h0, Limits.zero_comp])
          map_add' := fun x y => by
            let val (z : G.obj.obj (op L.unop.left)) :
                (PB L.unop.left).obj M ⟶ (PB L.unop.left).obj (UnitModule X) :=
              e.hom.app (op L.unop.left) z
            let sm := Scheme.Modules.globalSectionsSmul ((PB L.unop.left).obj (UnitModule X))
              (L.unop.hom.left.appTop r)
            let sx : G.obj.obj (op L.unop.left) := e.inv.app (op L.unop.left) (val x ≫ sm)
            let sy : G.obj.obj (op L.unop.left) := e.inv.app (op L.unop.left) (val y ≫ sm)
            let sxy : G.obj.obj (op L.unop.left) := e.inv.app (op L.unop.left) (val (x + y) ≫ sm)
            apply (e.app (op L.unop.left)).toEquiv.injective
            change val sxy = val (sx + sy)
            have h1 : val sxy = val (x + y) ≫ sm :=
              (e.app (op L.unop.left)).toEquiv.apply_symm_apply (val (x + y) ≫ sm)
            have h2 : val (x + y) = val x + val y :=
              LinearFormsModelAdditive_apply hAdd L.unop.left x y
            have h3 : val (sx + sy) = val sx + val sy :=
              LinearFormsModelAdditive_apply hAdd L.unop.left sx sy
            have h4 : val sx = val x ≫ sm :=
              (e.app (op L.unop.left)).toEquiv.apply_symm_apply (val x ≫ sm)
            have h5 : val sy = val y ≫ sm :=
              (e.app (op L.unop.left)).toEquiv.apply_symm_apply (val y ≫ sm)
            exact h1.trans ((congrArg (· ≫ sm) h2).trans
              ((Preadditive.add_comp _ _ _ _ _ _).trans
                ((congrArg₂ (· + ·) h4.symm h5.symm).trans h3.symm))) }
      naturality := fun {L₁ L₂} u => by
        ext x
        apply (e.app (op L₂.unop.left)).toEquiv.injective
        let val₁ (z : G.obj.obj (op L₁.unop.left)) :
            (PB L₁.unop.left).obj M ⟶ (PB L₁.unop.left).obj (UnitModule X) :=
          e.hom.app (op L₁.unop.left) z
        let val₂ (z : G.obj.obj (op L₂.unop.left)) :
            (PB L₂.unop.left).obj M ⟶ (PB L₂.unop.left).obj (UnitModule X) :=
          e.hom.app (op L₂.unop.left) z
        let sm₁ := Scheme.Modules.globalSectionsSmul ((PB L₁.unop.left).obj (UnitModule X))
          (L₁.unop.hom.left.appTop r)
        let sm₂ := Scheme.Modules.globalSectionsSmul ((PB L₂.unop.left).obj (UnitModule X))
          (L₂.unop.hom.left.appTop r)
        let y₁ : G.obj.obj (op L₁.unop.left) := e.inv.app (op L₁.unop.left) (val₁ x ≫ sm₁)
        let gx : G.obj.obj (op L₂.unop.left) := G.obj.map u.unop.left.op x
        change val₂ (e.inv.app (op L₂.unop.left) (val₂ gx ≫ sm₂)) =
          val₂ (G.obj.map u.unop.left.op y₁)
        have h1 : val₂ (e.inv.app (op L₂.unop.left) (val₂ gx ≫ sm₂)) = val₂ gx ≫ sm₂ :=
          (e.app (op L₂.unop.left)).toEquiv.apply_symm_apply (val₂ gx ≫ sm₂)
        have h2 : val₂ gx = (LinearForms M (UnitModule X)).map u.unop.left.op (val₁ x) :=
          congrArg
            (fun f : (G.obj ⋙ forget AddCommGrpCat).obj (op L₁.unop.left) ⟶
              (LinearForms M (UnitModule X)).obj (op L₂.unop.left) => f x)
            (e.hom.naturality u.unop.left.op)
        have h3 : val₂ (G.obj.map u.unop.left.op y₁) =
            (LinearForms M (UnitModule X)).map u.unop.left.op (val₁ y₁) :=
          congrArg
            (fun f : (G.obj ⋙ forget AddCommGrpCat).obj (op L₁.unop.left) ⟶
              (LinearForms M (UnitModule X)).obj (op L₂.unop.left) => f y₁)
            (e.hom.naturality u.unop.left.op)
        have h4 : val₁ y₁ = val₁ x ≫ sm₁ :=
          (e.app (op L₁.unop.left)).toEquiv.apply_symm_apply (val₁ x ≫ sm₁)
        have h5 : ((LinearForms M (UnitModule X)).map u.unop.left.op (val₁ x ≫ sm₁) :
              (PB L₂.unop.left).obj M ⟶ (PB L₂.unop.left).obj (UnitModule X)) =
            ((LinearForms M (UnitModule X)).map u.unop.left.op (val₁ x) :
              (PB L₂.unop.left).obj M ⟶ (PB L₂.unop.left).obj (UnitModule X)) ≫
              Scheme.Modules.globalSectionsSmul ((PB L₂.unop.left).obj (UnitModule X))
                (u.unop.left.left.appTop (L₁.unop.hom.left.appTop r)) :=
          linearForms_map_comp_globalSectionsSmul M u.unop.left (val₁ x) (L₁.unop.hom.left.appTop r)
        have hr : L₂.unop.hom.left.appTop r =
            u.unop.left.left.appTop (L₁.unop.hom.left.appTop r) := by
          have hw : u.unop.left.left ≫ L₁.unop.hom.left = L₂.unop.hom.left :=
            congrArg Over.Hom.left (Over.w u.unop)
          rw [← hw, Scheme.Hom.comp_appTop]
          rfl
        have hsm : sm₂ = Scheme.Modules.globalSectionsSmul ((PB L₂.unop.left).obj (UnitModule X))
            (u.unop.left.left.appTop (L₁.unop.hom.left.appTop r)) :=
          congrArg (Scheme.Modules.globalSectionsSmul ((PB L₂.unop.left).obj (UnitModule X))) hr
        exact h1.trans ((congrArg₂ (· ≫ ·) h2 hsm).trans
          (h5.symm.trans ((congrArg ((LinearForms M (UnitModule X)).map u.unop.left.op) h4.symm).trans
            h3.symm))) }

lemma linearFormsSliceScale_eval {X : Scheme.{u}} {M : X.Modules}
    {G : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u}}
    (e : G.obj ⋙ forget AddCommGrpCat ≅ LinearForms M (UnitModule X))
    (hAdd : LinearFormsModelAdditive e)
    (T : Over X) (r : Γ(T.left, ⊤)) (L : Over T)
    (x : (((Scheme.fppfTopology.over X).overPullback AddCommGrpCat.{u} T).obj G).obj.obj (op L)) :
    (e.hom.app (op L.left) ((linearFormsSliceScale e hAdd T r).hom.app (op L) x) :
        (PB L.left).obj M ⟶ (PB L.left).obj (UnitModule X)) =
      (e.hom.app (op L.left) x :
          (PB L.left).obj M ⟶ (PB L.left).obj (UnitModule X)) ≫
        Scheme.Modules.globalSectionsSmul ((PB L.left).obj (UnitModule X)) (L.hom.left.appTop r) := by
  change (e.hom.app (op L.left) (e.inv.app (op L.left) _) :
      (PB L.left).obj M ⟶ (PB L.left).obj (UnitModule X)) = _
  exact Iso.inv_hom_id_app_apply e (op L.left) _

lemma linearFormsSliceScale_one {X : Scheme.{u}} {M : X.Modules}
    {G : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u}}
    (e : G.obj ⋙ forget AddCommGrpCat ≅ LinearForms M (UnitModule X))
    (hAdd : LinearFormsModelAdditive e) (T : Over X) :
    linearFormsSliceScale e hAdd T 1 = 𝟙 _ := by
  ext ⟨L⟩ x
  apply (e.app (op L.left)).toEquiv.injective
  let vx : (PB L.left).obj M ⟶ (PB L.left).obj (UnitModule X) := e.hom.app (op L.left) x
  have hev : (e.hom.app (op L.left) ((linearFormsSliceScale e hAdd T 1).hom.app (op L) x) :
      (PB L.left).obj M ⟶ (PB L.left).obj (UnitModule X)) =
      vx ≫ Scheme.Modules.globalSectionsSmul ((PB L.left).obj (UnitModule X))
        (L.hom.left.appTop 1) :=
    linearFormsSliceScale_eval e hAdd T 1 L x
  exact hev.trans (by rw [map_one, Scheme.Modules.globalSectionsSmul_one, Category.comp_id]; rfl)

lemma linearFormsSliceScale_zero {X : Scheme.{u}} {M : X.Modules}
    {G : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u}}
    (e : G.obj ⋙ forget AddCommGrpCat ≅ LinearForms M (UnitModule X))
    (hAdd : LinearFormsModelAdditive e) (T : Over X) :
    linearFormsSliceScale e hAdd T 0 = 0 := by
  ext ⟨L⟩ x
  apply (e.app (op L.left)).toEquiv.injective
  let val (z : G.obj.obj (op L.left)) :
      (PB L.left).obj M ⟶ (PB L.left).obj (UnitModule X) := e.hom.app (op L.left) z
  have h0 : val 0 = 0 := LinearFormsModelAdditive_zero hAdd L.left
  change val ((linearFormsSliceScale e hAdd T 0).hom.app (op L) x) = val 0
  have hev : val ((linearFormsSliceScale e hAdd T 0).hom.app (op L) x) =
      val x ≫ Scheme.Modules.globalSectionsSmul ((PB L.left).obj (UnitModule X))
        (L.hom.left.appTop 0) :=
    linearFormsSliceScale_eval e hAdd T 0 L x
  exact hev.trans (by rw [map_zero, Scheme.Modules.globalSectionsSmul_zero, Limits.comp_zero, h0])

lemma linearFormsSliceScale_mul {X : Scheme.{u}} {M : X.Modules}
    {G : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u}}
    (e : G.obj ⋙ forget AddCommGrpCat ≅ LinearForms M (UnitModule X))
    (hAdd : LinearFormsModelAdditive e) (T : Over X) (r t : Γ(T.left, ⊤)) :
    linearFormsSliceScale e hAdd T (r * t) =
      linearFormsSliceScale e hAdd T t ≫ linearFormsSliceScale e hAdd T r := by
  ext ⟨L⟩ x
  apply (e.app (op L.left)).toEquiv.injective
  let vx : (PB L.left).obj M ⟶ (PB L.left).obj (UnitModule X) := e.hom.app (op L.left) x
  let sm (s : Γ(T.left, ⊤)) :=
    Scheme.Modules.globalSectionsSmul ((PB L.left).obj (UnitModule X)) (L.hom.left.appTop s)
  have h1 : (e.hom.app (op L.left) ((linearFormsSliceScale e hAdd T (r * t)).hom.app (op L) x) :
      (PB L.left).obj M ⟶ (PB L.left).obj (UnitModule X)) = vx ≫ sm (r * t) :=
    linearFormsSliceScale_eval e hAdd T (r * t) L x
  have h2 : (e.hom.app (op L.left) ((linearFormsSliceScale e hAdd T t).hom.app (op L) x) :
      (PB L.left).obj M ⟶ (PB L.left).obj (UnitModule X)) = vx ≫ sm t :=
    linearFormsSliceScale_eval e hAdd T t L x
  have h3 : (e.hom.app (op L.left) ((linearFormsSliceScale e hAdd T r).hom.app (op L)
      ((linearFormsSliceScale e hAdd T t).hom.app (op L) x)) :
      (PB L.left).obj M ⟶ (PB L.left).obj (UnitModule X)) =
      (e.hom.app (op L.left) ((linearFormsSliceScale e hAdd T t).hom.app (op L) x) :
        (PB L.left).obj M ⟶ (PB L.left).obj (UnitModule X)) ≫ sm r :=
    linearFormsSliceScale_eval e hAdd T r L ((linearFormsSliceScale e hAdd T t).hom.app (op L) x)
  have h4 : vx ≫ sm (r * t) = (vx ≫ sm t) ≫ sm r := by
    dsimp only [sm]
    rw [map_mul, Scheme.Modules.globalSectionsSmul_mul, Category.assoc]
  exact h1.trans (h4.trans ((congrArg (· ≫ sm r) h2.symm).trans h3.symm))

lemma linearFormsSliceScale_comm {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    {G₁ G₂ : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u}}
    (e₁ : G₁.obj ⋙ forget AddCommGrpCat ≅ LinearForms N (UnitModule X))
    (e₂ : G₂.obj ⋙ forget AddCommGrpCat ≅ LinearForms M (UnitModule X))
    (hAdd₁ : LinearFormsModelAdditive e₁) (hAdd₂ : LinearFormsModelAdditive e₂)
    (φ : G₁ ⟶ G₂) (hDual : IsDualLinearFormsMap f e₁ e₂ φ)
    (T : Over X) (r : Γ(T.left, ⊤)) :
    ((Scheme.fppfTopology.over X).overPullback AddCommGrpCat.{u} T).map φ ≫
        linearFormsSliceScale e₂ hAdd₂ T r =
      linearFormsSliceScale e₁ hAdd₁ T r ≫
        ((Scheme.fppfTopology.over X).overPullback AddCommGrpCat.{u} T).map φ := by
  ext ⟨L⟩ x
  apply (e₂.app (op L.left)).toEquiv.injective
  let sm := Scheme.Modules.globalSectionsSmul ((PB L.left).obj (UnitModule X)) (L.hom.left.appTop r)
  have h1 := linearFormsSliceScale_eval e₂ hAdd₂ T r L (φ.hom.app (op L.left) x)
  have h2 := IsDualLinearFormsMap_apply hDual L.left x
  have h3 := IsDualLinearFormsMap_apply hDual L.left
    ((linearFormsSliceScale e₁ hAdd₁ T r).hom.app (op L) x)
  have h4 := linearFormsSliceScale_eval e₁ hAdd₁ T r L x
  exact h1.trans ((congrArg (· ≫ sm) h2).trans
    ((Category.assoc _ _ _).trans ((congrArg ((PB L.left).map f ≫ ·) h4.symm).trans h3.symm)))

lemma linearFormsSliceScale_pull_app {X : Scheme.{u}} {M : X.Modules}
    {G : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u}}
    (e : G.obj ⋙ forget AddCommGrpCat ≅ LinearForms M (UnitModule X))
    (hAdd : LinearFormsModelAdditive e)
    {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤)) (W : Over T') :
    (linearFormsSliceScale e hAdd T' (f.left.appTop r)).hom.app (op W) =
      (linearFormsSliceScale e hAdd T r).hom.app (op ((Over.map f).obj W)) := by
  ext x
  apply (e.app (op W.left)).toEquiv.injective
  let vx : (PB W.left).obj M ⟶ (PB W.left).obj (UnitModule X) := e.hom.app (op W.left) x
  have h1 := linearFormsSliceScale_eval e hAdd T' (f.left.appTop r) W x
  have h2 := linearFormsSliceScale_eval e hAdd T r ((Over.map f).obj W) x
  have hr : W.hom.left.appTop (f.left.appTop r) = ((Over.map f).obj W).hom.left.appTop r := by
    change W.hom.left.appTop (f.left.appTop r) = (W.hom.left ≫ f.left).appTop r
    rw [Scheme.Hom.comp_appTop]
    rfl
  exact h1.trans ((congrArg (fun s =>
    vx ≫ Scheme.Modules.globalSectionsSmul ((PB W.left).obj (UnitModule X)) s) hr).trans h2.symm)

/-- One side of the smooth ambient cone quotient construction over a base scheme `X`. -/
structure ConeQuotientSetup (X : Scheme.{0}) where
  V : X.Modules
  I : X.Modules
  d : I ⟶ V
  A : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{0}
  B : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{0}
  eA : A.obj ⋙ forget AddCommGrpCat ≅ LinearForms V (UnitModule X)
  eB : B.obj ⋙ forget AddCommGrpCat ≅ LinearForms I (UnitModule X)
  addA : LinearFormsModelAdditive eA
  addB : LinearFormsModelAdditive eB
  δ : A ⟶ B
  dual_δ : IsDualLinearFormsMap d eA eB δ
  H : Over X
  E : Over X
  isAffineE : IsAffineHom E.hom
  isSmoothE : Smooth E.hom
  eval : yoneda.obj H ⟶ LinearForms I (UnitModule X)
  mono_eval : Mono eval
  tangent : yoneda.obj E ≅ LinearForms V (UnitModule X)
  act : E ⨯ H ⟶ H
  act_eval : ∀ (T : Over X) (v : T ⟶ E) (c : T ⟶ H),
    let ev (x : T ⟶ H) : (PB T).obj I ⟶ (PB T).obj (UnitModule X) := eval.app (op T) x
    let tg : (PB T).obj V ⟶ (PB T).obj (UnitModule X) := tangent.hom.app (op T) v
    ev (Act act v c) = (PB T).map d ≫ tg + ev c
  zero : Over.mk (𝟙 X) ⟶ H
  zero_eval :
    let ev : (PB (Over.mk (𝟙 X))).obj I ⟶ (PB (Over.mk (𝟙 X))).obj (UnitModule X) :=
      eval.app (op (Over.mk (𝟙 X))) zero
    ev = 0
  scale : RelativeLine X ⨯ H ⟶ H
  scale_eval : ∀ (T : Over X) (r : Γ(T.left, ⊤)) (c : T ⟶ H),
    let ev (x : T ⟶ H) : (PB T).obj I ⟶ (PB T).obj (UnitModule X) := eval.app (op T) x
    ev (Act scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
        (AffineSpace.homOfVector_over _ _)) c) =
      ev c ≫ Scheme.Modules.globalSectionsSmul ((PB T).obj (UnitModule X)) r

namespace ConeQuotientSetup

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

def jB (T : Over X) (c : T ⟶ S.H) : S.B.obj.obj (op T) :=
  S.eB.inv.app (op T) (S.eval.app (op T) c)

def jBNat : yoneda.obj S.H ⟶ S.B.obj ⋙ forget AddCommGrpCat :=
  S.eval ≫ S.eB.inv

lemma jBNat_app (T : Over X) (c : T ⟶ S.H) : S.jBNat.app (op T) c = S.jB T c := by rfl

lemma mono_jBNat : Mono S.jBNat := by
  have := S.mono_eval
  dsimp [jBNat]
  infer_instance

lemma jB_injective (T : Over X) : Function.Injective (S.jB T) := by
  have := S.mono_jBNat
  exact (CategoryTheory.mono_iff_injective (S.jBNat.app (op T))).1 inferInstance

lemma jB_comp {T' T : Over X} (u : T' ⟶ T) (c : T ⟶ S.H) :
    S.jB T' (u ≫ c) = S.B.obj.map u.op (S.jB T c) := by
  have h := congrArg
    (fun f : (yoneda.obj S.H).obj (op T) ⟶ (S.B.obj ⋙ forget AddCommGrpCat).obj (op T') => f c)
    (S.jBNat.naturality u.op)
  exact (S.jBNat_app T' (u ≫ c)).symm.trans (h.trans (congrArg (S.B.obj.map u.op) (S.jBNat_app T c)))

def aOfVec (T : Over X) (v : T ⟶ S.E) : S.A.obj.obj (op T) :=
  S.eA.inv.app (op T) (S.tangent.hom.app (op T) v)

def vecOfA (T : Over X) (a : S.A.obj.obj (op T)) : T ⟶ S.E :=
  S.tangent.inv.app (op T) (S.eA.hom.app (op T) a)

lemma aOfVec_vecOfA (T : Over X) (a : S.A.obj.obj (op T)) :
    S.aOfVec T (S.vecOfA T a) = a := by
  dsimp [aOfVec, vecOfA]
  rw [Iso.inv_hom_id_app_apply, Iso.hom_inv_id_app_apply]

lemma vecOfA_aOfVec (T : Over X) (v : T ⟶ S.E) :
    S.vecOfA T (S.aOfVec T v) = v := by
  dsimp [aOfVec, vecOfA]
  rw [Iso.inv_hom_id_app_apply, Iso.hom_inv_id_app_apply]

lemma jB_act (T : Over X) (v : T ⟶ S.E) (c : T ⟶ S.H) :
    S.jB T (Act S.act v c) = S.δ.hom.app (op T) (S.aOfVec T v) + S.jB T c := by
  apply (S.eB.app (op T)).toEquiv.injective
  let valB (z : S.B.obj.obj (op T)) : (PB T).obj S.I ⟶ (PB T).obj (UnitModule X) :=
    S.eB.hom.app (op T) z
  let valA (z : S.A.obj.obj (op T)) : (PB T).obj S.V ⟶ (PB T).obj (UnitModule X) :=
    S.eA.hom.app (op T) z
  change valB (S.jB T (Act S.act v c)) = valB (S.δ.hom.app (op T) (S.aOfVec T v) + S.jB T c)
  have h1 : valB (S.δ.hom.app (op T) (S.aOfVec T v) + S.jB T c) =
      valB (S.δ.hom.app (op T) (S.aOfVec T v)) + valB (S.jB T c) :=
    LinearFormsModelAdditive_apply S.addB T _ _
  have h2 : valB (S.δ.hom.app (op T) (S.aOfVec T v)) = (PB T).map S.d ≫ valA (S.aOfVec T v) :=
    IsDualLinearFormsMap_apply S.dual_δ T (S.aOfVec T v)
  have h3 : valA (S.aOfVec T v) = S.tangent.hom.app (op T) v :=
    Iso.inv_hom_id_app_apply S.eA (op T) (S.tangent.hom.app (op T) v)
  have h4 : valB (S.jB T (Act S.act v c)) = S.eval.app (op T) (Act S.act v c) :=
    Iso.inv_hom_id_app_apply S.eB (op T) (S.eval.app (op T) (Act S.act v c))
  have h5 : valB (S.jB T c) = S.eval.app (op T) c :=
    Iso.inv_hom_id_app_apply S.eB (op T) (S.eval.app (op T) c)
  rw [h1, h2, h3, h4, h5]
  exact S.act_eval T v c

lemma jB_zero_base (T : Over X) :
    S.jB T ((Over.mkIdTerminal (X := X)).from T ≫ S.zero) = 0 := by
  rw [S.jB_comp]
  have h0 : S.jB (Over.mk (𝟙 X)) S.zero = 0 := by
    apply (S.eB.app (op (Over.mk (𝟙 X)))).toEquiv.injective
    let valB (z : S.B.obj.obj (op (Over.mk (𝟙 X)))) :
        (PB (Over.mk (𝟙 X))).obj S.I ⟶ (PB (Over.mk (𝟙 X))).obj (UnitModule X) :=
      S.eB.hom.app (op (Over.mk (𝟙 X))) z
    have hz : valB 0 = 0 := LinearFormsModelAdditive_zero S.addB (Over.mk (𝟙 X))
    change valB (S.jB (Over.mk (𝟙 X)) S.zero) = valB 0
    have h1 : valB (S.jB (Over.mk (𝟙 X)) S.zero) = S.eval.app (op (Over.mk (𝟙 X))) S.zero :=
      Iso.inv_hom_id_app_apply S.eB (op (Over.mk (𝟙 X))) (S.eval.app (op (Over.mk (𝟙 X))) S.zero)
    rw [h1, hz]
    exact S.zero_eval
  rw [h0, map_zero]

lemma jB_scale (T : Over X) (r : Γ(T.left, ⊤)) (c : T ⟶ S.H) :
    S.jB T (Act S.scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
        (AffineSpace.homOfVector_over _ _)) c) =
      (linearFormsSliceScale S.eB S.addB T r).hom.app (op (Over.mk (𝟙 T))) (S.jB T c) := by
  apply (S.eB.app (op T)).toEquiv.injective
  let ec : (PB T).obj S.I ⟶ (PB T).obj (UnitModule X) := S.eval.app (op T) c
  have h1 : (S.eB.hom.app (op T) (S.jB T (Act S.scale
      (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
        (AffineSpace.homOfVector_over _ _)) c)) :
      (PB T).obj S.I ⟶ (PB T).obj (UnitModule X)) =
      S.eval.app (op T) (Act S.scale
        (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
          (AffineSpace.homOfVector_over _ _)) c) :=
    Iso.inv_hom_id_app_apply S.eB (op T) _
  have h2 := S.scale_eval T r c
  have h3 : (S.eB.hom.app (op T) (S.jB T c) : (PB T).obj S.I ⟶ (PB T).obj (UnitModule X)) = ec :=
    Iso.inv_hom_id_app_apply S.eB (op T) ec
  have h4 := linearFormsSliceScale_eval S.eB S.addB T r (Over.mk (𝟙 T)) (S.jB T c)
  have hr : r = (Over.mk (𝟙 T)).hom.left.appTop r := by
    change r = Scheme.Hom.appTop (𝟙 T.left) r
    rw [Scheme.Hom.id_appTop]
    rfl
  exact h1.trans (h2.trans ((congrArg (fun s =>
    ec ≫ Scheme.Modules.globalSectionsSmul ((PB T).obj (UnitModule X)) s) hr).trans
      ((congrArg (· ≫ _) h3.symm).trans h4.symm)))

lemma scale_one (T : Over X) (c : T ⟶ S.H) :
    Act S.scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => (1 : Γ(T.left, ⊤))))
      (AffineSpace.homOfVector_over _ _)) c = c := by
  apply S.jB_injective T
  rw [S.jB_scale, linearFormsSliceScale_one]
  rfl

lemma scale_zero (T : Over X) (c : T ⟶ S.H) :
    Act S.scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => (0 : Γ(T.left, ⊤))))
      (AffineSpace.homOfVector_over _ _)) c = (Over.mkIdTerminal (X := X)).from T ≫ S.zero := by
  apply S.jB_injective T
  rw [S.jB_scale, linearFormsSliceScale_zero, S.jB_zero_base]
  rfl

lemma scale_mul (T : Over X) (r t : Γ(T.left, ⊤)) (c : T ⟶ S.H) :
    Act S.scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r * t))
      (AffineSpace.homOfVector_over _ _)) c =
    Act S.scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
      (AffineSpace.homOfVector_over _ _))
      (Act S.scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => t))
        (AffineSpace.homOfVector_over _ _)) c) := by
  apply S.jB_injective T
  rw [S.jB_scale, S.jB_scale, S.jB_scale, linearFormsSliceScale_mul]
  rfl

/-- Transparent abbreviation for the normal-cone quotient substack of `S`. -/
abbrev Q : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{1, 1} :=
  normalConeQuotientSubstack (Scheme.fppfTopology.over X) S.A S.B S.δ (yoneda.obj S.H) S.jB

/-- Transparent abbreviation for the canonical inclusion `S.Q ⟶ [B/A]`. -/
abbrev incl : Pseudofunctor.StrongTrans S.Q (abelianQuotientStack (Scheme.fppfTopology.over X) S.A S.B S.δ) :=
  letI : (normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
      (yoneda.obj S.H) S.jB).IsClosedUnderMapObj :=
    ⟨fun {_ _ x} hx m =>
      (normalConeObjectProperty_prop (Scheme.fppfTopology.over X) S.A S.B S.δ
        (yoneda.obj S.H) S.jB _ _).mpr
        (NormalConeFactors_pullback (Scheme.fppfTopology.over X) S.A S.B S.δ
          (yoneda.obj S.H) S.jB m.as.unop x
          ((normalConeObjectProperty_prop (Scheme.fppfTopology.over X) S.A S.B S.δ
            (yoneda.obj S.H) S.jB _ _).mp hx))⟩
  (normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ (yoneda.obj S.H) S.jB).ι

theorem Q_isStack : S.Q.IsStack (Scheme.fppfTopology.over X) := by
  have := S.mono_jBNat
  let Hsheaf : Sheaf (Scheme.fppfTopology.over X) (Type 0) :=
    ⟨yoneda.obj S.H, (isSheaf_iff_isSheaf_of_type _ _).mpr
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj S.H))⟩
  exact quotientFactorization_isStack (Scheme.fppfTopology.over X) S.A S.B S.δ Hsheaf S.jBNat

theorem Q_locallySmall (T : LocallyDiscrete (Over X)ᵒᵖ) : LocallySmall.{0} (S.Q.obj T) :=
  normalConeQuotientSubstack_locallySmall (Scheme.fppfTopology.over X) S.A S.B S.δ (yoneda.obj S.H) S.jB T

/-- Transparent abbreviation for the small-hom shrinkage of `S.Q`. -/
abbrev Q₀ : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{0, 1} :=
  letI := S.Q_locallySmall
  Pseudofunctor.shrinkHoms.{0} S.Q

theorem Q₀_isGroupoid (T : (Over X)ᵒᵖ) : IsGroupoid (S.Q₀.obj ⟨T⟩) :=
  normalConeQuotientSubstack_shrinkHoms_isGroupoid (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB T

theorem Q₀_isStack : S.Q₀.IsStack (Scheme.fppfTopology.over X) := by
  let := S.Q_locallySmall
  exact shrinkHoms_isStack_of_isStack (Scheme.fppfTopology.over X) S.Q S.Q_isStack

/-- Transparent abbreviation for the stack over `X` extended from the slice `S.Q₀`. -/
abbrev Z : StackOver X := StackOver.ofSlice S.Q₀ S.Q₀_isGroupoid S.Q₀_isStack

local instance instSheafifyConeSetup (T : Over X) :
    HasWeakSheafify ((Scheme.fppfTopology.over X).over T) (Type 0) :=
  (fppfOver_sheafify_and_locallyBijective X).1 T

local instance instLocallyBijectiveConeSetup (T : Over X) :
    ((Scheme.fppfTopology.over X).over T).WEqualsLocallyBijective (Type 0) :=
  (fppfOver_sheafify_and_locallyBijective X).2 T

/-- Pushforward of a quotient object satisfying `NormalConeFactors` still satisfies
`NormalConeFactors` whenever the map on `B` carries `jB₁`-images into `jB₂`-images. -/
theorem normalConeFactors_pushforward {S₁ S₂ : ConeQuotientSetup X} (T : Over X)
    (φ₀ : S₁.A.over T ⟶ S₂.A.over T) (φ₁ : S₁.B.over T ⟶ S₂.B.over T)
    (comm : ((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S₁.δ ≫ φ₁ =
      φ₀ ≫ ((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S₂.δ)
    (hmap : ∀ (W : Over T) (c : W.left ⟶ S₁.H),
      ∃ c₂ : W.left ⟶ S₂.H, S₂.jB W.left c₂ = φ₁.hom.app (op W) (S₁.jB W.left c))
    (x : sliceQuotientObjects (Scheme.fppfTopology.over X) S₁.A S₁.B S₁.δ T)
    (hx : NormalConeFactors (Scheme.fppfTopology.over X) S₁.A S₁.B S₁.δ (yoneda.obj S₁.H) S₁.jB T x) :
    NormalConeFactors (Scheme.fppfTopology.over X) S₂.A S₂.B S₂.δ (yoneda.obj S₂.H) S₂.jB T
      ((QuotientObject.pushforward (J := (Scheme.fppfTopology.over X).over T) φ₀ φ₁ comm).obj x) := by
  let J := Scheme.fppfTopology.over X
  let y := (QuotientObject.pushforward (J := J.over T) φ₀ φ₁ comm).obj x
  have := S₂.mono_jBNat
  have hB : Presieve.IsSheaf J (S₂.B.obj ⋙ forget AddCommGrpCat) :=
    Presieve.isSheaf_iso J (Functor.isoWhiskerLeft S₂.B.obj AddCommGrpCat.coyonedaObjIsoForget)
      (S₂.B.2 (AddCommGrpCat.of (ULift.{0} ℤ)))
  have hH : Presieve.IsSheaf J (yoneda.obj S₂.H) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj S₂.H)
  have hImage : Presieve.IsSheaf J (Subfunctor.range S₂.jBNat).toFunctor :=
    Presieve.isSheaf_iso J (asIso (Subfunctor.toRange S₂.jBNat)) hH
  rcases hx with ⟨lift₁, fac₁, _⟩
  have sectionLifts (W : Over T) (q : y.torsor.sheaf.obj.obj (op W)) :
      ∃ c₂ : W.left ⟶ S₂.H, S₂.jB W.left c₂ = y.toB W q := by
    suffices hmem : y.toB W q ∈ (Subfunctor.range S₂.jBNat).obj (op W.left) by
      rcases hmem with ⟨c₂, hc₂⟩
      exact ⟨c₂, (S₂.jBNat_app W.left c₂).symm.trans hc₂⟩
    apply ((Subfunctor.range S₂.jBNat).isSheaf_iff hB).mp hImage
    have hcov : Sieve.ofObjects (fun (V : {V : Over T // Nonempty (x.torsor.sheaf.obj.obj (op V))}) => V.val) W ∈
        (J.over T) W := x.torsor.coversTop W
    have hcov' : (Sieve.overEquiv W) (Sieve.ofObjects
        (fun (V : {V : Over T // Nonempty (x.torsor.sheaf.obj.obj (op V))}) => V.val) W) ∈ J W.left :=
      (GrothendieckTopology.mem_over_iff _ _).mp hcov
    refine J.superset_covering ?_ hcov'
    intro V g hg
    rcases hg with ⟨U, g₁, k, ⟨Z, hZ⟩, rfl⟩
    let W' : Over T := Over.mk ((k ≫ g₁.left) ≫ W.hom)
    let gOver : W' ⟶ W := Over.homMk (k ≫ g₁.left) rfl
    let kOver : W' ⟶ U := Over.homMk k (by
      change k ≫ U.hom = (k ≫ g₁.left) ≫ W.hom
      rw [Category.assoc, Over.w g₁])
    let p : x.torsor.sheaf.obj.obj (op W') :=
      x.torsor.sheaf.obj.map (kOver ≫ Classical.choice hZ).op (Classical.choice Z.2)
    let q' := y.torsor.sheaf.obj.map gOver.op q
    let φGrp := (abelianSheafToGrpSheaf (J.over T)).map φ₀
    obtain ⟨grpEl, hgrp⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over T)).obj (S₂.A.over T)).obj.obj (op W'))
      ((x.torsor.toMap φGrp).hom.app (op W') p) q'
    obtain ⟨ν, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (S₂.A.over T) (op W')).surjective grpEl
    have hq' : y.torsor.sheaf.obj.map gOver.op q =
        abelianSheafToGrpSheafObjEquiv (S₂.A.over T) (op W') (Multiplicative.ofAdd ν.toAdd) •
          (x.torsor.toMap φGrp).hom.app (op W') p :=
      hgrp.symm
    have htoB : (S₂.B.over T).obj.map gOver.op (y.toB W q) =
        φ₁.hom.app (op W') (x.toB W' p) +
          ((J.overPullback AddCommGrpCat T).map S₂.δ).hom.app (op W') ν.toAdd := by
      have h1 := (Classical.choose_spec (x.exists_unique_pushforward_toB φ₀ φ₁ comm W q)).1 gOver p ν.toAdd hq'
      exact (congrArg _ (QuotientObject.pushforwardToB_def φ₀ φ₁ comm x W q)).trans h1
    obtain ⟨c₂, hc₂⟩ := hmap W' (lift₁ W' p)
    let a : S₂.A.obj.obj (op W'.left) := ν.toAdd
    refine ⟨Act S₂.act (S₂.vecOfA W'.left a) c₂, ?_⟩
    refine (S₂.jBNat_app W'.left _).trans ?_
    change S₂.jB W'.left (Act S₂.act (S₂.vecOfA W'.left a) c₂) =
      S₂.B.obj.map (k ≫ g₁.left).op (y.toB W q)
    refine (S₂.jB_act W'.left (S₂.vecOfA W'.left a) c₂).trans ?_
    rw [S₂.aOfVec_vecOfA W'.left a, hc₂, fac₁ W' p]
    exact (add_comm (S₂.δ.hom.app (op W'.left) a) (φ₁.hom.app (op W') (x.toB W' p))).trans htoB.symm
  choose lift₂ fac₂ using sectionLifts
  refine ⟨lift₂, fac₂, ?_⟩
  intro W W' h q
  apply S₂.jB_injective W'.left
  refine (fac₂ W' (y.torsor.sheaf.obj.map h.op q)).trans ?_
  refine (y.toB_natural h q).symm.trans ?_
  refine (congrArg (S₂.B.obj.map h.left.op) (fac₂ W q).symm).trans ?_
  exact (S₂.jB_comp h.left (lift₂ W q)).symm

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
