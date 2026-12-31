module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy_public.IsDualLinearFormsMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy_public.IsDualLinearFormsMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_action_and_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.vector_bundle_dual_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sheaf_of_modules.sections_is_sheaf.finite_locally_free_morphism_descent
import StacksFrontier.AlgebraicGeometry.Modules.LocallySplitShortExact
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.SiteEnlargementExtension
import StacksFrontier.CategoryTheory.Sites.FibreSheaf
import StacksFrontier.CategoryTheory.Sites.Modules.InverseImage.AbelianSheaf
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Sites.Abelian
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.PullbackHom

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- Concrete pullback formula for restriction maps of `LinearForms M (UnitModule X)`. -/
private theorem linearForms_map_eq {X : Scheme.{u}} (M : X.Modules)
    {T₁ T₂ : (Over X)ᵒᵖ} (p : T₁ ⟶ T₂)
    (φ : (PB T₁.unop).obj M ⟶ (PB T₁.unop).obj (UnitModule X)) :
    (show (PB T₂.unop).obj M ⟶ (PB T₂.unop).obj (UnitModule X) from
      (LinearForms M (UnitModule X)).map p φ) =
    (Scheme.Modules.pullbackCongr p.unop.w).inv.app M ≫
      (Scheme.Modules.pullbackComp p.unop.left T₁.unop.hom).inv.app M ≫
      (Scheme.Modules.pullback p.unop.left).map φ ≫
      (Scheme.Modules.pullbackComp p.unop.left T₁.unop.hom).hom.app (UnitModule X) ≫
      (Scheme.Modules.pullbackCongr p.unop.w).hom.app (UnitModule X) :=
  TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_pullHom
    φ p.unop.left T₂.unop.hom T₂.unop.hom p.unop.w p.unop.w

/-- The `AddCommGrpCat`-valued presheaf of linear forms `T ↦ Hom_{𝒪_T}(T^* M, T^* 𝒪_X)`. -/
private def linearFormsAddCommGrpPresheaf {X : Scheme.{u}} (M : X.Modules) :
    (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj T := AddCommGrpCat.of ((PB T.unop).obj M ⟶ (PB T.unop).obj (UnitModule X))
  map {T₁ T₂} p :=
    AddCommGrpCat.ofHom
      { toFun := (LinearForms M (UnitModule X)).map p
        map_zero' := (linearForms_map_eq M p 0).trans (by
          simp only [Functor.map_zero, Limits.zero_comp, Limits.comp_zero])
        map_add' := fun a b => (linearForms_map_eq M p (a + b)).trans (Eq.trans
          (by simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add])
          (congrArg₂ (· + ·) (linearForms_map_eq M p a).symm
            (linearForms_map_eq M p b).symm)) }
  map_id T := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    change ConcreteCategory.hom ((LinearForms M (UnitModule X)).map (𝟙 T)) a =
      ConcreteCategory.hom (𝟙 ((LinearForms M (UnitModule X)).obj T)) a
    rw [(LinearForms M (UnitModule X)).map_id T]
  map_comp p q := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    change ConcreteCategory.hom ((LinearForms M (UnitModule X)).map (p ≫ q)) a =
      ConcreteCategory.hom ((LinearForms M (UnitModule X)).map p ≫
        (LinearForms M (UnitModule X)).map q) a
    rw [(LinearForms M (UnitModule X)).map_comp p q]

/-- Turn a `LinearForms M (UnitModule X)` fppf sheaf into an `AddCommGrpCat` fppf sheaf
with `Iso.refl _` identification and trivial additivity. -/
private def linearFormsSheaf {X : Scheme.{u}} (M : X.Modules)
    (hM : Presheaf.IsSheaf (Scheme.fppfTopology.over X) (LinearForms M (UnitModule X))) :
    Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u} :=
  ⟨linearFormsAddCommGrpPresheaf M,
    Stacks.CategoryTheory.Sites.AbelianSheaf.isSheaf_of_forget _ _ hM⟩

set_option backward.isDefEq.respectTransparency false in
/-- Canonical identification of `linearFormsSheaf M hM` with `LinearForms M (UnitModule X)`. -/
private def linearFormsSheafIso {X : Scheme.{u}} (M : X.Modules)
    (hM : Presheaf.IsSheaf (Scheme.fppfTopology.over X) (LinearForms M (UnitModule X))) :
    (linearFormsSheaf M hM).obj ⋙ forget AddCommGrpCat.{u} ≅ LinearForms M (UnitModule X) :=
  Iso.refl _

set_option backward.isDefEq.respectTransparency false in
private theorem linearFormsSheaf_additive {X : Scheme.{u}} (M : X.Modules)
    (hM : Presheaf.IsSheaf (Scheme.fppfTopology.over X) (LinearForms M (UnitModule X))) :
    LinearFormsModelAdditive (L := linearFormsSheaf M hM) (linearFormsSheafIso M hM) := by
  rw [LinearFormsModelAdditive_def]
  exact fun _ _ _ => rfl

/-- The dual morphism between `linearFormsSheaf` induced by `f : M ⟶ N`. -/
private def linearFormsDualMap {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    (hM : Presheaf.IsSheaf (Scheme.fppfTopology.over X) (LinearForms M (UnitModule X)))
    (hN : Presheaf.IsSheaf (Scheme.fppfTopology.over X) (LinearForms N (UnitModule X))) :
    linearFormsSheaf N hN ⟶ linearFormsSheaf M hM :=
  ⟨{ app := fun T => AddCommGrpCat.ofHom
      { toFun := fun a => (PB T.unop).map f ≫ a
        map_zero' := Limits.comp_zero
        map_add' := fun a b => Preadditive.comp_add _ _ _ _ _ _ }
     naturality := fun {T₁ T₂} p => by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro (a : (PB T₁.unop).obj N ⟶ (PB T₁.unop).obj (UnitModule X))
      change (PB T₂.unop).map f ≫
          (show (PB T₂.unop).obj N ⟶ (PB T₂.unop).obj (UnitModule X) from
            (LinearForms N (UnitModule X)).map p a) =
        (show (PB T₂.unop).obj M ⟶ (PB T₂.unop).obj (UnitModule X) from
          (LinearForms M (UnitModule X)).map p ((PB T₁.unop).map f ≫ a))
      have h1 := linearForms_map_eq N p a
      have h2 := linearForms_map_eq M p ((PB T₁.unop).map f ≫ a)
      refine (congrArg ((PB T₂.unop).map f ≫ ·) h1).trans (Eq.trans ?_ h2.symm)
      simp only [Functor.map_comp, Category.assoc]
      have hn1 := (Scheme.Modules.pullbackCongr p.unop.w).inv.naturality f
      have hn2 := (Scheme.Modules.pullbackComp p.unop.left T₁.unop.hom).inv.naturality f
      simp only [Functor.comp_map] at hn1 hn2
      rw [← Category.assoc ((PB T₂.unop).map f), hn1, Category.assoc,
        ← Category.assoc ((Scheme.Modules.pullback (p.unop.left ≫ T₁.unop.hom)).map f), hn2,
        Category.assoc] }⟩

set_option backward.isDefEq.respectTransparency false in
private theorem linearFormsDualMap_isDual {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    (hM : Presheaf.IsSheaf (Scheme.fppfTopology.over X) (LinearForms M (UnitModule X)))
    (hN : Presheaf.IsSheaf (Scheme.fppfTopology.over X) (LinearForms N (UnitModule X))) :
    IsDualLinearFormsMap f (linearFormsSheafIso N hN) (linearFormsSheafIso M hM)
      (linearFormsDualMap f hM hN) := by
  rw [IsDualLinearFormsMap_def]
  exact fun _ _ => rfl

/-- Inverse of `transportMap h T M`, typed directly on `LinearForms` sections. -/
private def linearFormsPullbackInvT {U U' : Scheme.{u}} (h : U' ⟶ U) (M : U.Modules)
    (T : Over U')
    (x : (LinearForms ((Scheme.Modules.pullback h).obj M) (UnitModule U')).obj (op T)) :
    (LinearForms M (UnitModule U)).obj (op ((Over.map h).obj T)) :=
  show (PB ((Over.map h).obj T)).obj M ⟶ (PB ((Over.map h).obj T)).obj (UnitModule U) from
    (Scheme.Modules.pullbackComp T.hom h).inv.app M ≫
      (x : (PB T).obj ((Scheme.Modules.pullback h).obj M) ⟶ (PB T).obj (UnitModule U')) ≫
      (PB T).map (Scheme.Modules.pullbackObjUnitIso h).inv ≫
      (Scheme.Modules.pullbackComp T.hom h).hom.app (UnitModule U)

/-- Forward map `transportMap h T M`, typed directly on `LinearForms` sections. -/
private def linearFormsPullbackFwdT {U U' : Scheme.{u}} (h : U' ⟶ U) (M : U.Modules)
    (T : Over U')
    (y : (LinearForms M (UnitModule U)).obj (op ((Over.map h).obj T))) :
    (LinearForms ((Scheme.Modules.pullback h).obj M) (UnitModule U')).obj (op T) :=
  transportMap h T M (y : (PB ((Over.map h).obj T)).obj M ⟶
    (PB ((Over.map h).obj T)).obj (UnitModule U))

/-- Transport `Presheaf.IsSheaf` of `LinearForms M (UnitModule U)` along `h : U' ⟶ U`
to `LinearForms (h^* M) (UnitModule U')`. -/
private theorem linearForms_isSheaf_pullback {U U' : Scheme.{u}} (h : U' ⟶ U) (M : U.Modules)
    (hM : Presheaf.IsSheaf (Scheme.fppfTopology.over U) (LinearForms M (UnitModule U))) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over U')
      (LinearForms ((Scheme.Modules.pullback h).obj M) (UnitModule U')) := by
  let invT := linearFormsPullbackInvT h M
  let fwdT := linearFormsPullbackFwdT h M
  have hinv_fwd : ∀ (T : Over U')
      (x : (LinearForms ((Scheme.Modules.pullback h).obj M) (UnitModule U')).obj (op T)),
      fwdT T (invT T x) = x := fun T x => by
    let x' : (PB T).obj ((Scheme.Modules.pullback h).obj M) ⟶ (PB T).obj (UnitModule U') := x
    change transportMap h T M ((Scheme.Modules.pullbackComp T.hom h).inv.app M ≫ x' ≫
      (PB T).map (Scheme.Modules.pullbackObjUnitIso h).inv ≫
      (Scheme.Modules.pullbackComp T.hom h).hom.app (UnitModule U)) = x'
    rw [transportMap_eq]
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp T.hom h).hom.app M), Iso.hom_inv_id_app,
      Category.id_comp, ← Category.assoc ((Scheme.Modules.pullbackComp T.hom h).hom.app _),
      Iso.hom_inv_id_app, Category.id_comp, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hfwd_inv : ∀ (T : Over U')
      (y : (LinearForms M (UnitModule U)).obj (op ((Over.map h).obj T))),
      invT T (fwdT T y) = y := fun T y => by
    let y' : (PB ((Over.map h).obj T)).obj M ⟶
        (PB ((Over.map h).obj T)).obj (UnitModule U) := y
    change (Scheme.Modules.pullbackComp T.hom h).inv.app M ≫ transportMap h T M y' ≫
      (PB T).map (Scheme.Modules.pullbackObjUnitIso h).inv ≫
      (Scheme.Modules.pullbackComp T.hom h).hom.app (UnitModule U) = y'
    rw [transportMap_eq]
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp T.hom h).inv.app M), Iso.inv_hom_id_app,
      Category.id_comp, ← Category.assoc ((PB T).map _), ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
    exact Category.comp_id y'
  -- Prove the sheaf condition directly via `isSheaf_iff_isSheaf_of_type`.
  rw [isSheaf_iff_isSheaf_of_type]
  intro T S hS
  have hMapS : Sieve.functorPushforward (Over.map h) S ∈
      (Scheme.fppfTopology.over U) ((Over.map h).obj T) := by
    have heq : Sieve.functorPushforward (Over.map h) S =
        (Sieve.overEquiv ((Over.map h).obj T)).symm (Sieve.overEquiv T S) := by
      simpa only [OrderIso.symm_apply_apply] using
        Sieve.functorPushforward_over_map h T (Sieve.overEquiv T S)
    rw [heq]
    change (Sieve.overEquiv ((Over.map h).obj T))
      ((Sieve.overEquiv ((Over.map h).obj T)).symm (Sieve.overEquiv T S)) ∈
      Scheme.fppfTopology T.left
    rw [OrderIso.apply_symm_apply]
    exact hS
  have hT := (isSheaf_iff_isSheaf_of_type _ _).mp hM _ hMapS
  have hnat_inv : ∀ {T₁ T₂ : Over U'} (u : T₂ ⟶ T₁)
      (x : (LinearForms ((Scheme.Modules.pullback h).obj M) (UnitModule U')).obj (op T₁)),
      invT T₂ ((LinearForms ((Scheme.Modules.pullback h).obj M) (UnitModule U')).map u.op x) =
      (LinearForms M (UnitModule U)).map ((Over.map h).map u).op (invT T₁ x) := by
    intro T₁ T₂ u x
    let x' : (PB T₁).obj ((Scheme.Modules.pullback h).obj M) ⟶ (PB T₁).obj (UnitModule U') := x
    let y1 : (PB ((Over.map h).obj T₁)).obj M ⟶ (PB ((Over.map h).obj T₁)).obj (UnitModule U) :=
      (Scheme.Modules.pullbackComp T₁.hom h).inv.app M ≫ x' ≫
        (PB T₁).map (Scheme.Modules.pullbackObjUnitIso h).inv ≫
        (Scheme.Modules.pullbackComp T₁.hom h).hom.app (UnitModule U)
    have hL := linearForms_map_eq ((Scheme.Modules.pullback h).obj M) u.op x'
    have hR := linearForms_map_eq M ((Over.map h).map u).op y1
    refine (congrArg (invT T₂) hL).trans (Eq.trans ?_ hR.symm)
    clear hL hR
    dsimp only [invT, linearFormsPullbackInvT, y1]
    have hcore : ∀ (k : T₂.left ⟶ U') (hk : u.left ≫ T₁.hom = k)
        (hk' : u.left ≫ (T₁.hom ≫ h) = k ≫ h),
        (Scheme.Modules.pullbackComp k h).inv.app M ≫
          ((Scheme.Modules.pullbackCongr hk).inv.app ((Scheme.Modules.pullback h).obj M) ≫
            (Scheme.Modules.pullbackComp u.left T₁.hom).inv.app ((Scheme.Modules.pullback h).obj M) ≫
            (Scheme.Modules.pullback u.left).map x' ≫
            (Scheme.Modules.pullbackComp u.left T₁.hom).hom.app (UnitModule U') ≫
            (Scheme.Modules.pullbackCongr hk).hom.app (UnitModule U')) ≫
          (Scheme.Modules.pullback k).map (Scheme.Modules.pullbackObjUnitIso h).inv ≫
          (Scheme.Modules.pullbackComp k h).hom.app (UnitModule U) =
        (Scheme.Modules.pullbackCongr hk').inv.app M ≫
          (Scheme.Modules.pullbackComp u.left (T₁.hom ≫ h)).inv.app M ≫
          (Scheme.Modules.pullback u.left).map
            ((Scheme.Modules.pullbackComp T₁.hom h).inv.app M ≫ x' ≫
              (PB T₁).map (Scheme.Modules.pullbackObjUnitIso h).inv ≫
              (Scheme.Modules.pullbackComp T₁.hom h).hom.app (UnitModule U)) ≫
          (Scheme.Modules.pullbackComp u.left (T₁.hom ≫ h)).hom.app (UnitModule U) ≫
          (Scheme.Modules.pullbackCongr hk').hom.app (UnitModule U) := by
      intro k hk hk'
      subst hk
      have hpr : Scheme.Modules.pullbackCongr (rfl : u.left ≫ T₁.hom = u.left ≫ T₁.hom) = Iso.refl _ :=
        Iso.ext (by ext N; simp [Scheme.Modules.pullbackCongr])
      rw [hpr]
      simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.comp_id,
        Functor.map_comp, Category.assoc]
      have hassoc : ∀ (N : U.Modules),
          (Scheme.Modules.pullbackComp u.left (T₁.hom ≫ h)).inv.app N ≫
            (Scheme.Modules.pullback u.left).map ((Scheme.Modules.pullbackComp T₁.hom h).inv.app N) =
          (Scheme.Modules.pullbackCongr (Category.assoc u.left T₁.hom h).symm).hom.app N ≫
            (Scheme.Modules.pullbackComp (u.left ≫ T₁.hom) h).inv.app N ≫
            (Scheme.Modules.pullbackComp u.left T₁.hom).inv.app ((Scheme.Modules.pullback h).obj N) := by
        intro N
        have ha := congrArg (fun η => η.app N)
          (Scheme.Modules.pseudofunctor_associativity u.left T₁.hom h)
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          Functor.associator_hom_app, Category.id_comp] at ha
        have h1 := congrArg (fun k => k ≫ (Scheme.Modules.pullbackComp (u.left ≫ T₁.hom) h).inv.app N ≫
          (Scheme.Modules.pullbackComp u.left T₁.hom).inv.app ((Scheme.Modules.pullback h).obj N)) ha
        simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app] at h1
        simpa [Scheme.Modules.pullbackCongr] using h1
      have hassoc_hom : ∀ (N : U.Modules),
          (Scheme.Modules.pullback u.left).map ((Scheme.Modules.pullbackComp T₁.hom h).hom.app N) ≫
            (Scheme.Modules.pullbackComp u.left (T₁.hom ≫ h)).hom.app N =
          (Scheme.Modules.pullbackComp u.left T₁.hom).hom.app ((Scheme.Modules.pullback h).obj N) ≫
            (Scheme.Modules.pullbackComp (u.left ≫ T₁.hom) h).hom.app N ≫
            (Scheme.Modules.pullbackCongr (Category.assoc u.left T₁.hom h).symm).inv.app N := by
        intro N
        have hi := hassoc N
        have h1 := (Iso.inv_comp_eq ((Scheme.Modules.pullbackComp u.left (T₁.hom ≫ h)).app N)).mp hi
        have h2 := congrArg (fun k => (Scheme.Modules.pullback u.left).map
          ((Scheme.Modules.pullbackComp T₁.hom h).hom.app N) ≫ k) h1
        simp only [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
          CategoryTheory.Functor.map_id] at h2
        have h3 := congrArg (fun k => k ≫ (Scheme.Modules.pullbackComp u.left T₁.hom).hom.app
          ((Scheme.Modules.pullback h).obj N) ≫ (Scheme.Modules.pullbackComp (u.left ≫ T₁.hom) h).hom.app N ≫
          (Scheme.Modules.pullbackCongr (Category.assoc u.left T₁.hom h).symm).inv.app N) h2
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app, Category.comp_id] at h3
        exact h3.symm
      have hnat_u := (Scheme.Modules.pullbackComp u.left T₁.hom).hom.naturality
        (Scheme.Modules.pullbackObjUnitIso h).inv
      simp only [Functor.comp_map] at hnat_u
      symm
      rw [← Category.assoc ((Scheme.Modules.pullbackComp u.left (T₁.hom ≫ h)).inv.app M),
        hassoc M]
      simp only [Category.assoc]
      rw [← Category.assoc ((Scheme.Modules.pullbackCongr hk').inv.app M),
        Iso.inv_hom_id_app, Category.id_comp]
      rw [← Category.assoc ((Scheme.Modules.pullback u.left).map ((Scheme.Modules.pullbackComp T₁.hom h).hom.app _)),
        hassoc_hom (UnitModule U)]
      simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
      rw [← Category.assoc ((Scheme.Modules.pullback u.left).map ((PB T₁).map _)), hnat_u]
      simp only [Category.assoc]
      symm
      congr 1
    exact hcore T₂.hom u.w ((Over.map h).map u).w
  intro x hx
  -- Lift the compatible family `x` on `S` to `Sieve.functorPushforward (Over.map h) S`.
  have hlift : ∀ {Y : Over U} (g : Y ⟶ (Over.map h).obj T)
      (hg : Sieve.functorPushforward (Over.map h) S g),
      ∃! y : (LinearForms M (UnitModule U)).obj (op Y),
        ∀ (Z : Over U') (f : Z ⟶ T) (hf : S f) (k : Y ⟶ (Over.map h).obj Z),
          k ≫ (Over.map h).map f = g →
          y = (LinearForms M (UnitModule U)).map k.op (invT Z (x f hf)) := by
    intro Y g hg
    obtain ⟨Z₀, f₀, k₀, hf₀, hk₀⟩ := hg
    refine ⟨(LinearForms M (UnitModule U)).map k₀.op (invT Z₀ (x f₀ hf₀)), ?_, ?_⟩
    · intro Z f hf k hk
      let Y' : Over U' := Over.mk (g.left ≫ T.hom)
      let g' : Y' ⟶ T := Over.homMk g.left rfl
      have hS_g' : S g' := by
        have hk0_left : k₀.left ≫ f₀.left = g.left := (congrArg Over.Hom.left hk₀).symm
        have hk0 : (Over.homMk k₀.left (by
          change k₀.left ≫ Z₀.hom = g.left ≫ T.hom
          rw [← f₀.w, ← Category.assoc, hk0_left]) : Y' ⟶ Z₀) ≫ f₀ = g' := by
          apply Over.OverMorphism.ext; exact hk0_left
        rw [← hk0]
        exact S.downward_closed hf₀ _
      let eY : Y ⟶ (Over.map h).obj Y' := Over.homMk (𝟙 Y.left) (by simpa [Y'] using g.w)
      have h1 : (LinearForms M (UnitModule U)).map k₀.op (invT Z₀ (x f₀ hf₀)) =
          (LinearForms M (UnitModule U)).map eY.op (invT Y' (x g' hS_g')) := by
        have hk0_left : k₀.left ≫ f₀.left = g.left := (congrArg Over.Hom.left hk₀).symm
        let k0' : Y' ⟶ Z₀ := Over.homMk k₀.left (by
          change k₀.left ≫ Z₀.hom = g.left ≫ T.hom
          rw [← f₀.w, ← Category.assoc, hk0_left])
        have hcomp : k0' ≫ f₀ = g' := by
          apply Over.OverMorphism.ext; exact hk0_left
        have hx0 := hx k0' (𝟙 Y') hf₀ hS_g' (by simpa using hcomp)
        rw [op_id, CategoryTheory.Functor.map_id] at hx0
        change (LinearForms _ _).map k0'.op (x f₀ hf₀) = x g' hS_g' at hx0
        rw [← hx0, hnat_inv k0' (x f₀ hf₀)]
        have hk0_fac : k₀ = eY ≫ (Over.map h).map k0' := by
          apply Over.OverMorphism.ext
          simp [eY, k0']
        rw [hk0_fac, op_comp, Functor.map_comp, types_comp_apply]
      have h2 : (LinearForms M (UnitModule U)).map k.op (invT Z (x f hf)) =
          (LinearForms M (UnitModule U)).map eY.op (invT Y' (x g' hS_g')) := by
        have hk_left : k.left ≫ f.left = g.left := congrArg Over.Hom.left hk
        let k' : Y' ⟶ Z := Over.homMk k.left (by
          change k.left ≫ Z.hom = g.left ≫ T.hom
          rw [← f.w, ← Category.assoc, hk_left])
        have hcomp : k' ≫ f = g' := by
          apply Over.OverMorphism.ext; exact hk_left
        have hx1 := hx k' (𝟙 Y') hf hS_g' (by simpa using hcomp)
        rw [op_id, CategoryTheory.Functor.map_id] at hx1
        change (LinearForms _ _).map k'.op (x f hf) = x g' hS_g' at hx1
        rw [← hx1, hnat_inv k' (x f hf)]
        have hk_fac : k = eY ≫ (Over.map h).map k' := by
          apply Over.OverMorphism.ext
          simp [eY, k']
        rw [hk_fac, op_comp, Functor.map_comp, types_comp_apply]
      exact h1.trans h2.symm
    · intro y hy
      exact hy Z₀ f₀ hf₀ k₀ hk₀.symm
  let yFam : Presieve.FamilyOfElements (LinearForms M (UnitModule U))
      (Sieve.functorPushforward (Over.map h) S).arrows :=
    fun Y g hg => (hlift g hg).choose
  have hyComp : yFam.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ heq
    have ⟨W₁, u₁, k₁, hu₁, hk₁⟩ := hf₁
    have ⟨W₂, u₂, k₂, hu₂, hk₂⟩ := hf₂
    have h1 := (hlift f₁ hf₁).choose_spec.1 W₁ u₁ hu₁ k₁ hk₁.symm
    have h2 := (hlift f₂ hf₂).choose_spec.1 W₂ u₂ hu₂ k₂ hk₂.symm
    have hf12 : Sieve.functorPushforward (Over.map h) S (g₁ ≫ f₁) :=
      ⟨W₁, u₁, g₁ ≫ k₁, hu₁, by rw [Category.assoc, ← hk₁]⟩
    have h1' := (hlift (g₁ ≫ f₁) hf12).choose_spec.1 W₁ u₁ hu₁ (g₁ ≫ k₁) (by rw [Category.assoc, ← hk₁])
    have h2' := (hlift (g₁ ≫ f₁) hf12).choose_spec.1 W₂ u₂ hu₂ (g₂ ≫ k₂)
      (by rw [Category.assoc, ← hk₂, heq])
    dsimp only [yFam]
    rw [h1, h2, ← types_comp_apply, ← types_comp_apply,
      ← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← op_comp]
    exact h1'.symm.trans h2'
  obtain ⟨y₀, hy₀, hy₀_uniq⟩ := hT yFam hyComp
  refine ⟨fwdT T y₀, fun Y f hf => ?_, fun z hz => ?_⟩
  · suffices h : invT Y ((LinearForms ((Scheme.Modules.pullback h).obj M) (UnitModule U')).map f.op
        (fwdT T y₀)) = invT Y (x f hf) by
      have := congrArg (fwdT Y) h
      simpa only [hinv_fwd] using this
    rw [hnat_inv f (fwdT T y₀), hfwd_inv]
    have hS' : Sieve.functorPushforward (Over.map h) S ((Over.map h).map f) :=
      ⟨Y, f, 𝟙 _, hf, (Category.id_comp _).symm⟩
    have h1 := hy₀ ((Over.map h).map f) hS'
    have h2 := (hlift ((Over.map h).map f) hS').choose_spec.1 Y f hf (𝟙 _) (Category.id_comp _)
    rw [op_id, CategoryTheory.Functor.map_id] at h2
    exact h1.trans h2
  · have hz' : invT T z = y₀ := by
      apply hy₀_uniq
      intro Y g hg
      have ⟨Z, f, k, hf, hk⟩ := hg
      have h1 := (hlift g hg).choose_spec.1 Z f hf k hk.symm
      have hlhs : (LinearForms M (UnitModule U)).map g.op (invT T z) =
          (LinearForms M (UnitModule U)).map k.op
            ((LinearForms M (UnitModule U)).map ((Over.map h).map f).op (invT T z)) := by
        rw [hk, op_comp, Functor.map_comp, types_comp_apply]
      rw [hlhs, ← hnat_inv f z, hz f hf]
      exact h1.symm
    rw [← hinv_fwd T z, hz']

/-- Kernel property for `linearFormsDualMap rq` with respect to `linearFormsDualMap dq`. -/
private theorem linearFormsDualMap_isKernel {U' : Scheme.{u}} {Vh V' Vq : U'.Modules}
    (dq : Vh ⟶ V') (rq : V' ⟶ Vq) (w : dq ≫ rq = 0)
    (hEx : (ShortComplex.mk dq rq w).ShortExact)
    (hSheafVh : Presheaf.IsSheaf (Scheme.fppfTopology.over U') (LinearForms Vh (UnitModule U')))
    (hSheafV' : Presheaf.IsSheaf (Scheme.fppfTopology.over U') (LinearForms V' (UnitModule U')))
    (hSheafVq : Presheaf.IsSheaf (Scheme.fppfTopology.over U') (LinearForms Vq (UnitModule U')))
    (zero : linearFormsDualMap rq hSheafV' hSheafVq ≫
      linearFormsDualMap dq hSheafVh hSheafV' = 0) :
    Nonempty (IsLimit (KernelFork.ofι (linearFormsDualMap rq hSheafV' hSheafVq) zero)) := by
  let O := UnitModule U'
  let sourceA := linearFormsSheaf V' hSheafV'
  let targetA := linearFormsSheaf Vh hSheafVh
  let AK := linearFormsSheaf Vq hSheafVq
  let φ₀ : sourceA ⟶ targetA := linearFormsDualMap dq hSheafVh hSheafV'
  let ν : AK ⟶ sourceA := linearFormsDualMap rq hSheafV' hSheafVq
  let descCok (T : Over U') (φ : (PB T).obj V' ⟶ (PB T).obj O)
      (hφ : (PB T).map dq ≫ φ = 0) :
      { l : (PB T).obj Vq ⟶ (PB T).obj O // (PB T).map rq ≫ l = φ } :=
    let hc := CokernelCofork.isColimitMapCoconeEquiv _ (PB T)
      (isColimitOfPreserves (PB T) hEx.gIsCokernel)
    CokernelCofork.IsColimit.desc' hc φ hφ
  have cok_hom_ext : ∀ (T : Over U') (l₁ l₂ : (PB T).obj Vq ⟶ (PB T).obj O),
      (PB T).map rq ≫ l₁ = (PB T).map rq ≫ l₂ → l₁ = l₂ := fun T l₁ l₂ h => by
    let hc := CokernelCofork.isColimitMapCoconeEquiv _ (PB T)
      (isColimitOfPreserves (PB T) hEx.gIsCokernel)
    exact Cofork.IsColimit.hom_ext hc h
  refine ⟨KernelFork.IsLimit.ofι _ _ (fun {G} ψ hψ => ?_) (fun {G} ψ hψ => ?_)
    (fun {G} ψ hψ m hm => ?_)⟩
  · refine ⟨{
      app := fun T => AddCommGrpCat.ofHom
        { toFun := fun g =>
            (descCok T.unop (ψ.hom.app T g) (by
              exact congrArg (fun k : G ⟶ targetA => k.hom.app T g) hψ)).1
          map_zero' := by
            apply cok_hom_ext T.unop
            have hψ0 : (PB T.unop).map dq ≫
                (ψ.hom.app T 0 : (PB T.unop).obj V' ⟶ (PB T.unop).obj O) = 0 :=
              congrArg (fun k : G ⟶ targetA => k.hom.app T 0) hψ
            have h0 : (PB T.unop).map rq ≫ (descCok T.unop (ψ.hom.app T 0) hψ0).1 =
                (ψ.hom.app T 0 : (PB T.unop).obj V' ⟶ (PB T.unop).obj O) :=
              (descCok T.unop (ψ.hom.app T 0) hψ0).2
            rw [h0, Limits.comp_zero]
            exact (ψ.hom.app T).hom.map_zero
          map_add' := fun g₁ g₂ => by
            apply cok_hom_ext T.unop
            have hψ12 : (PB T.unop).map dq ≫
                (ψ.hom.app T (g₁ + g₂) : (PB T.unop).obj V' ⟶ (PB T.unop).obj O) = 0 :=
              congrArg (fun k : G ⟶ targetA => k.hom.app T (g₁ + g₂)) hψ
            have hψ1 : (PB T.unop).map dq ≫
                (ψ.hom.app T g₁ : (PB T.unop).obj V' ⟶ (PB T.unop).obj O) = 0 :=
              congrArg (fun k : G ⟶ targetA => k.hom.app T g₁) hψ
            have hψ2 : (PB T.unop).map dq ≫
                (ψ.hom.app T g₂ : (PB T.unop).obj V' ⟶ (PB T.unop).obj O) = 0 :=
              congrArg (fun k : G ⟶ targetA => k.hom.app T g₂) hψ
            have h12 : (PB T.unop).map rq ≫ (descCok T.unop (ψ.hom.app T (g₁ + g₂)) hψ12).1 =
                (ψ.hom.app T (g₁ + g₂) : (PB T.unop).obj V' ⟶ (PB T.unop).obj O) :=
              (descCok T.unop (ψ.hom.app T (g₁ + g₂)) hψ12).2
            have h1 : (PB T.unop).map rq ≫ (descCok T.unop (ψ.hom.app T g₁) hψ1).1 =
                (ψ.hom.app T g₁ : (PB T.unop).obj V' ⟶ (PB T.unop).obj O) :=
              (descCok T.unop (ψ.hom.app T g₁) hψ1).2
            have h2 : (PB T.unop).map rq ≫ (descCok T.unop (ψ.hom.app T g₂) hψ2).1 =
                (ψ.hom.app T g₂ : (PB T.unop).obj V' ⟶ (PB T.unop).obj O) :=
              (descCok T.unop (ψ.hom.app T g₂) hψ2).2
            rw [h12, Preadditive.comp_add, h1, h2]
            exact (ψ.hom.app T).hom.map_add g₁ g₂ }
      naturality := fun {T₁ T₂} p => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro g
        let hψ1 : (PB T₁.unop).map dq ≫
            (ψ.hom.app T₁ g : (PB T₁.unop).obj V' ⟶ (PB T₁.unop).obj O) = 0 :=
          congrArg (fun k : G ⟶ targetA => k.hom.app T₁ g) hψ
        let hψ2 : (PB T₂.unop).map dq ≫
            (ψ.hom.app T₂ (G.obj.map p g) : (PB T₂.unop).obj V' ⟶ (PB T₂.unop).obj O) = 0 :=
          congrArg (fun k : G ⟶ targetA => k.hom.app T₂ (G.obj.map p g)) hψ
        let d1 : (PB T₁.unop).obj Vq ⟶ (PB T₁.unop).obj O := (descCok T₁.unop _ hψ1).1
        let d2 : (PB T₂.unop).obj Vq ⟶ (PB T₂.unop).obj O := (descCok T₂.unop _ hψ2).1
        change d2 = (AK.obj.map p d1 : (PB T₂.unop).obj Vq ⟶ (PB T₂.unop).obj O)
        symm
        apply cok_hom_ext T₂.unop (AK.obj.map p d1) d2
        rw [(descCok T₂.unop _ hψ2).2]
        have hnatν : (PB T₂.unop).map rq ≫
            (AK.obj.map p d1 : (PB T₂.unop).obj Vq ⟶ (PB T₂.unop).obj O) =
            sourceA.obj.map p ((PB T₁.unop).map rq ≫ d1) :=
          congrArg (fun k => k d1) (ν.hom.naturality p)
        rw [hnatν, (descCok T₁.unop _ hψ1).2]
        have hnatψ := congrArg (fun k => k g) (ψ.hom.naturality p)
        exact hnatψ.symm }⟩
  · apply Sheaf.hom_ext
    apply NatTrans.ext
    funext T
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro g
    exact (descCok T.unop (ψ.hom.app T g)
      (congrArg (fun k : G ⟶ targetA => k.hom.app T g) hψ)).2
  · apply Sheaf.hom_ext
    apply NatTrans.ext
    funext T
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro g
    let hψT : (PB T.unop).map dq ≫
        (ψ.hom.app T g : (PB T.unop).obj V' ⟶ (PB T.unop).obj O) = 0 :=
      congrArg (fun k : G ⟶ targetA => k.hom.app T g) hψ
    apply cok_hom_ext T.unop (m.hom.app T g) (descCok T.unop _ hψT).1
    have hmT : (PB T.unop).map rq ≫
        (m.hom.app T g : (PB T.unop).obj Vq ⟶ (PB T.unop).obj O) =
        ψ.hom.app T g :=
      congrArg (fun k : G ⟶ sourceA => k.hom.app T g) hm
    exact hmT.trans (descCok T.unop _ hψT).2.symm

/-- Local lifting along `linearFormsDualMap dq` over a Zariski covering sieve. -/
private theorem linearFormsDualMap_hlifts {U' : Scheme.{u}} {Vh V' Vq : U'.Modules}
    (dq : Vh ⟶ V') (rq : V' ⟶ Vq) (w : dq ≫ rq = 0)
    (hEx : (ShortComplex.mk dq rq w).ShortExact)
    (hVq : Scheme.Modules.isFiniteLocallyFree U' Vq)
    (hSheafVh : Presheaf.IsSheaf (Scheme.fppfTopology.over U') (LinearForms Vh (UnitModule U')))
    (hSheafV' : Presheaf.IsSheaf (Scheme.fppfTopology.over U') (LinearForms V' (UnitModule U')))
    (T : Over U') :
    ∃ S : Sieve T, S ∈ (Scheme.fppfTopology.over U') T ∧
      ∀ {T' : Over U'} (u : T' ⟶ T), S u →
        ∀ b : (linearFormsSheaf Vh hSheafVh).obj.obj (op T'),
          ∃ a : (linearFormsSheaf V' hSheafV').obj.obj (op T'),
            (linearFormsDualMap dq hSheafVh hSheafV').hom.app (op T') a = b := by
  let O := UnitModule U'
  have hsplit : ∀ x : U', ∃ Wopen : U'.Opens, x ∈ Wopen ∧
      Nonempty (((ShortComplex.mk dq rq w).map (Scheme.Modules.pullback Wopen.ι)).Splitting) := by
    intro x
    obtain ⟨Wopen, hx, ⟨sp⟩⟩ := Stacks.AlgebraicGeometry.Scheme.Modules.exists_nonempty_splitting_restrict
      (ShortComplex.mk dq rq w) hEx (isFiniteLocallyFree_stacks_of_tauCeti hVq) x
    exact ⟨Wopen, hx, ⟨sp.ofIso ((ShortComplex.mk dq rq w).mapNatIso
      (Scheme.Modules.restrictFunctorIsoPullback Wopen.ι))⟩⟩
  let 𝒰 : T.left.OpenCover := Scheme.Cover.mkOfCovers U'
    (fun x => (T.hom ⁻¹ᵁ (hsplit x).choose).toScheme)
    (fun x => (T.hom ⁻¹ᵁ (hsplit x).choose).ι)
    (fun z => ⟨T.hom.base z, ⟨z, (hsplit (T.hom.base z)).choose_spec.1⟩, rfl⟩)
    (fun x => inferInstance)
  let S : Sieve T := Sieve.ofArrows (fun x => Over.mk (𝒰.f x ≫ T.hom))
    (fun x => Over.homMk (𝒰.f x) rfl)
  refine ⟨S, ?_, ?_⟩
  · change S.overEquiv T ∈ Scheme.fppfTopology T.left
    apply Scheme.zariskiTopology_le_fppfTopology T.left
    dsimp only [S]
    rw [Sieve.overEquiv_ofArrows]
    exact 𝒰.mem_grothendieckTopology
  · intro T' u hu b
    obtain ⟨x, k, hk⟩ := Sieve.ofArrows.exists hu
    let Wopen := (hsplit x).choose
    obtain ⟨sp⟩ := (hsplit x).choose_spec.2
    let kleft : T'.left ⟶ (T.hom ⁻¹ᵁ Wopen).toScheme := k.left
    have hw : T'.hom = kleft ≫ (T.hom ⁻¹ᵁ Wopen).ι ≫ T.hom := by
      have := congrArg Over.Hom.left hk
      rw [← u.w, this, Over.comp_left]
      change (kleft ≫ (T.hom ⁻¹ᵁ Wopen).ι) ≫ T.hom =
        kleft ≫ (T.hom ⁻¹ᵁ Wopen).ι ≫ T.hom
      exact Category.assoc _ _ _
    let g : T'.left ⟶ Wopen.toScheme := kleft ≫ (T.hom ∣_ Wopen)
    have hg : g ≫ Wopen.ι = T'.hom := by
      dsimp only [g]
      rw [Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← hw]
    let e : Scheme.Modules.pullback Wopen.ι ⋙ Scheme.Modules.pullback g ≅ PB T' :=
      Scheme.Modules.pullbackComp g Wopen.ι ≪≫ Scheme.Modules.pullbackCongr hg
    let ret : (PB T').obj V' ⟶ (PB T').obj Vh :=
      e.inv.app V' ≫ (Scheme.Modules.pullback g).map sp.r ≫ e.hom.app Vh
    let b' : (PB T').obj Vh ⟶ (PB T').obj O := b
    refine ⟨ret ≫ b', ?_⟩
    change (PB T').map dq ≫ ret ≫ b' = b'
    have hret : (PB T').map dq ≫ ret = 𝟙 ((PB T').obj Vh) := by
      dsimp only [ret]
      have hnat := e.inv.naturality dq
      simp only [Functor.comp_map] at hnat
      rw [← Category.assoc, ← Category.assoc, hnat, Category.assoc, Category.assoc,
        ← Category.assoc ((Scheme.Modules.pullback g).map _), ← Functor.map_comp]
      have hfr : (Scheme.Modules.pullback Wopen.ι).map dq ≫ sp.r = 𝟙 _ := sp.f_r
      rw [hfr, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
    rw [← Category.assoc, hret, Category.id_comp]

/-- Well-definedness on fibers of `linearFormsDualMap dq` for morphisms killing `linearFormsDualMap rq`. -/
private theorem linearFormsDualMap_hwell {U' : Scheme.{u}} {Vh V' Vq : U'.Modules}
    (dq : Vh ⟶ V') (rq : V' ⟶ Vq) (w : dq ≫ rq = 0)
    (hEx : (ShortComplex.mk dq rq w).ShortExact)
    (hSheafVh : Presheaf.IsSheaf (Scheme.fppfTopology.over U') (LinearForms Vh (UnitModule U')))
    (hSheafV' : Presheaf.IsSheaf (Scheme.fppfTopology.over U') (LinearForms V' (UnitModule U')))
    (hSheafVq : Presheaf.IsSheaf (Scheme.fppfTopology.over U') (LinearForms Vq (UnitModule U')))
    {G : Sheaf (Scheme.fppfTopology.over U') AddCommGrpCat.{u}}
    (ψ : linearFormsSheaf V' hSheafV' ⟶ G)
    (hψ : linearFormsDualMap rq hSheafV' hSheafVq ≫ ψ = 0)
    (T' : Over U') (a₁ a₂ : (linearFormsSheaf V' hSheafV').obj.obj (op T'))
    (ha : (linearFormsDualMap dq hSheafVh hSheafV').hom.app (op T') a₁ =
      (linearFormsDualMap dq hSheafVh hSheafV').hom.app (op T') a₂) :
    ψ.hom.app (op T') a₁ = ψ.hom.app (op T') a₂ := by
  let hc := CokernelCofork.isColimitMapCoconeEquiv _ (PB T')
    (isColimitOfPreserves (PB T') hEx.gIsCokernel)
  have hdiff : (PB T').map dq ≫
      (a₁ - a₂ : (PB T').obj V' ⟶ (PB T').obj (UnitModule U')) = 0 := by
    change (linearFormsDualMap dq hSheafVh hSheafV').hom.app (op T') (a₁ - a₂) = 0
    rw [map_sub, ha, sub_self]
  let k : (linearFormsSheaf Vq hSheafVq).obj.obj (op T') :=
    (CokernelCofork.IsColimit.desc' hc (a₁ - a₂ : (PB T').obj V' ⟶ (PB T').obj (UnitModule U')) hdiff).1
  have hk : (linearFormsDualMap rq hSheafV' hSheafVq).hom.app (op T') k = a₁ - a₂ :=
    (CokernelCofork.IsColimit.desc' hc (a₁ - a₂ : (PB T').obj V' ⟶ (PB T').obj (UnitModule U')) hdiff).2
  have hkill : ψ.hom.app (op T') (a₁ - a₂) = 0 := by
    rw [← hk]
    exact congrArg (fun f : linearFormsSheaf Vq hSheafVq ⟶ G => f.hom.app (op T') k) hψ
  rw [map_sub, sub_eq_zero] at hkill
  exact hkill

/-- Unique glued descent of a section in `Sheaf J AddCommGrpCat` from local lifts and fiber
well-definedness. -/
private theorem desc_pt_of_local_lifts {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {AK sourceA targetA : Sheaf J AddCommGrpCat.{u}}
    {ν : AK ⟶ sourceA} {φ₀ : sourceA ⟶ targetA}
    (hlifts : ∀ (T : C), ∃ S : Sieve T, S ∈ J T ∧
      ∀ {T' : C} (u : T' ⟶ T), S u →
        ∀ b : targetA.obj.obj (op T'), ∃ a : sourceA.obj.obj (op T'),
          φ₀.hom.app (op T') a = b)
    (hwell : ∀ {G : Sheaf J AddCommGrpCat.{u}} (ψ : sourceA ⟶ G) (_ : ν ≫ ψ = 0)
      (T' : C) (a₁ a₂ : sourceA.obj.obj (op T')),
      φ₀.hom.app (op T') a₁ = φ₀.hom.app (op T') a₂ →
      ψ.hom.app (op T') a₁ = ψ.hom.app (op T') a₂)
    {G : Sheaf J AddCommGrpCat.{u}} (ψ : sourceA ⟶ G) (hψ : ν ≫ ψ = 0)
    (T : C) (b : targetA.obj.obj (op T)) :
    ∃! y : G.obj.obj (op T),
      ∀ {T' : C} (u : T' ⟶ T) (a : sourceA.obj.obj (op T')),
        φ₀.hom.app (op T') a = targetA.obj.map u.op b →
        G.obj.map u.op y = ψ.hom.app (op T') a := by
  obtain ⟨S, hS, hSlift⟩ := hlifts T
  haveI := Stacks.AlgebraicGeometry.SiteEnlargement.hasSheafCompose_forget_addCommGrpCat.{u} J
  have hG := Stacks.FibreSheaf.isSheaf_forget G S hS
  let fam : Presieve.FamilyOfElements (G.obj ⋙ forget AddCommGrpCat.{u}) S.arrows :=
    fun T' u hu => ψ.hom.app (op T') (hSlift u hu (targetA.obj.map u.op b)).choose
  have hcomp : fam.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ heq
    dsimp only [fam]
    let a₁ := (hSlift f₁ hf₁ (targetA.obj.map f₁.op b)).choose
    let a₂ := (hSlift f₂ hf₂ (targetA.obj.map f₂.op b)).choose
    have h1 : G.obj.map g₁.op (ψ.hom.app (op Y₁) a₁) =
        ψ.hom.app (op Z) (sourceA.obj.map g₁.op a₁) :=
      (congrArg (fun k => k a₁) (ψ.hom.naturality g₁.op)).symm
    have h2 : G.obj.map g₂.op (ψ.hom.app (op Y₂) a₂) =
        ψ.hom.app (op Z) (sourceA.obj.map g₂.op a₂) :=
      (congrArg (fun k => k a₂) (ψ.hom.naturality g₂.op)).symm
    change G.obj.map g₁.op (ψ.hom.app (op Y₁) a₁) = G.obj.map g₂.op (ψ.hom.app (op Y₂) a₂)
    rw [h1, h2]
    apply hwell ψ hψ Z
    have hn1 : φ₀.hom.app (op Z) (sourceA.obj.map g₁.op a₁) =
        targetA.obj.map g₁.op (φ₀.hom.app (op Y₁) a₁) :=
      congrArg (fun k => k a₁) (φ₀.hom.naturality g₁.op)
    have hn2 : φ₀.hom.app (op Z) (sourceA.obj.map g₂.op a₂) =
        targetA.obj.map g₂.op (φ₀.hom.app (op Y₂) a₂) :=
      congrArg (fun k => k a₂) (φ₀.hom.naturality g₂.op)
    rw [hn1, hn2, (hSlift f₁ hf₁ _).choose_spec, (hSlift f₂ hf₂ _).choose_spec]
    change (targetA.obj.map f₁.op ≫ targetA.obj.map g₁.op) b =
      (targetA.obj.map f₂.op ≫ targetA.obj.map g₂.op) b
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← op_comp, heq]
  obtain ⟨y, hy, hy_uniq⟩ := hG fam hcomp
  refine ⟨y, fun {T'} u a ha => ?_, fun y' hy' => ?_⟩
  · have hSu : S.pullback u ∈ J T' := J.pullback_stable u hS
    haveI := Stacks.AlgebraicGeometry.SiteEnlargement.hasSheafCompose_forget_addCommGrpCat.{u} J
    have hGT' := Stacks.FibreSheaf.isSheaf_forget G (S.pullback u) hSu
    let fam' : Presieve.FamilyOfElements (G.obj ⋙ forget AddCommGrpCat.{u})
        (S.pullback u).arrows :=
      fun Z v _ => G.obj.map v.op (ψ.hom.app (op T') a)
    have hEq : fam'.IsAmalgamation (G.obj.map u.op y) := by
      intro Z v hv
      dsimp only [fam']
      have h1 : G.obj.map v.op (G.obj.map u.op y) = fam (v ≫ u) hv := by
        change (G.obj.map u.op ≫ G.obj.map v.op) y = _
        rw [← Functor.map_comp, ← op_comp]
        exact hy (v ≫ u) hv
      change G.obj.map v.op (G.obj.map u.op y) = _
      rw [h1]
      dsimp only [fam]
      have hv' : S.arrows (v ≫ u) := hv
      have hnatψ : G.obj.map v.op (ψ.hom.app (op T') a) =
          ψ.hom.app (op Z) (sourceA.obj.map v.op a) :=
        (congrArg (fun k => k a) (ψ.hom.naturality v.op)).symm
      rw [hnatψ]
      apply hwell ψ hψ Z
      rw [(hSlift (v ≫ u) hv' _).choose_spec]
      have hnatφ : φ₀.hom.app (op Z) (sourceA.obj.map v.op a) =
          targetA.obj.map v.op (φ₀.hom.app (op T') a) :=
        congrArg (fun k => k a) (φ₀.hom.naturality v.op)
      rw [hnatφ, ha]
      change targetA.obj.map (v ≫ u).op b = (targetA.obj.map u.op ≫ targetA.obj.map v.op) b
      rw [← Functor.map_comp, ← op_comp]
    exact hGT'.isSeparatedFor fam' _ _ hEq (fun _ _ _ => rfl)
  · apply hy_uniq
    intro T' u hu
    exact hy' u _ (hSlift u hu (targetA.obj.map u.op b)).choose_spec

/-- Additivity of the glued descent map in `Sheaf J AddCommGrpCat`. -/
private theorem desc_pt_map_add {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {AK sourceA targetA : Sheaf J AddCommGrpCat.{u}}
    {ν : AK ⟶ sourceA} {φ₀ : sourceA ⟶ targetA}
    (hlifts : ∀ (T : C), ∃ S : Sieve T, S ∈ J T ∧
      ∀ {T' : C} (u : T' ⟶ T), S u →
        ∀ b : targetA.obj.obj (op T'), ∃ a : sourceA.obj.obj (op T'),
          φ₀.hom.app (op T') a = b)
    (hwell : ∀ {G : Sheaf J AddCommGrpCat.{u}} (ψ : sourceA ⟶ G) (_ : ν ≫ ψ = 0)
      (T' : C) (a₁ a₂ : sourceA.obj.obj (op T')),
      φ₀.hom.app (op T') a₁ = φ₀.hom.app (op T') a₂ →
      ψ.hom.app (op T') a₁ = ψ.hom.app (op T') a₂)
    {G : Sheaf J AddCommGrpCat.{u}} (ψ : sourceA ⟶ G) (hψ : ν ≫ ψ = 0)
    (T : C) (b₁ b₂ : targetA.obj.obj (op T)) :
    (desc_pt_of_local_lifts hlifts hwell ψ hψ T (b₁ + b₂)).choose =
      (desc_pt_of_local_lifts hlifts hwell ψ hψ T b₁).choose +
        (desc_pt_of_local_lifts hlifts hwell ψ hψ T b₂).choose := by
  symm
  refine (desc_pt_of_local_lifts hlifts hwell ψ hψ T (b₁ + b₂)).choose_spec.2 _ fun {T'} u a ha => ?_
  obtain ⟨S, hS, hSlift⟩ := hlifts T'
  haveI := Stacks.AlgebraicGeometry.SiteEnlargement.hasSheafCompose_forget_addCommGrpCat.{u} J
  have hG := Stacks.FibreSheaf.isSheaf_forget G S hS
  let fam' : Presieve.FamilyOfElements (G.obj ⋙ forget AddCommGrpCat.{u}) S.arrows :=
    fun Z v _ => G.obj.map v.op (ψ.hom.app (op T') a)
  apply hG.isSeparatedFor fam'
  · intro Z v hv
    dsimp only [fam']
    change G.obj.map v.op (G.obj.map u.op
      ((desc_pt_of_local_lifts hlifts hwell ψ hψ T b₁).choose +
        (desc_pt_of_local_lifts hlifts hwell ψ hψ T b₂).choose)) = _
    rw [map_add, map_add]
    let a₁ := (hSlift v hv (targetA.obj.map (v ≫ u).op b₁)).choose
    let a₂ := (hSlift v hv (targetA.obj.map (v ≫ u).op b₂)).choose
    have ha₁ : φ₀.hom.app (op Z) a₁ = targetA.obj.map (v ≫ u).op b₁ :=
      (hSlift v hv _).choose_spec
    have ha₂ : φ₀.hom.app (op Z) a₂ = targetA.obj.map (v ≫ u).op b₂ :=
      (hSlift v hv _).choose_spec
    have h1 : G.obj.map v.op (G.obj.map u.op
        (desc_pt_of_local_lifts hlifts hwell ψ hψ T b₁).choose) = ψ.hom.app (op Z) a₁ := by
      change (G.obj.map u.op ≫ G.obj.map v.op) _ = _
      rw [← Functor.map_comp, ← op_comp]
      exact (desc_pt_of_local_lifts hlifts hwell ψ hψ T b₁).choose_spec.1 (v ≫ u) a₁ ha₁
    have h2 : G.obj.map v.op (G.obj.map u.op
        (desc_pt_of_local_lifts hlifts hwell ψ hψ T b₂).choose) = ψ.hom.app (op Z) a₂ := by
      change (G.obj.map u.op ≫ G.obj.map v.op) _ = _
      rw [← Functor.map_comp, ← op_comp]
      exact (desc_pt_of_local_lifts hlifts hwell ψ hψ T b₂).choose_spec.1 (v ≫ u) a₂ ha₂
    rw [h1, h2, ← map_add]
    have hnatψ : G.obj.map v.op (ψ.hom.app (op T') a) =
        ψ.hom.app (op Z) (sourceA.obj.map v.op a) :=
      (congrArg (fun k => k a) (ψ.hom.naturality v.op)).symm
    rw [hnatψ]
    apply hwell ψ hψ Z
    rw [map_add, ha₁, ha₂, ← (targetA.obj.map (v ≫ u).op).hom.map_add b₁ b₂]
    have hnatφ : φ₀.hom.app (op Z) (sourceA.obj.map v.op a) =
        targetA.obj.map v.op (φ₀.hom.app (op T') a) :=
      congrArg (fun k => k a) (φ₀.hom.naturality v.op)
    rw [hnatφ, ha]
    change targetA.obj.map (v ≫ u).op (b₁ + b₂) =
      (targetA.obj.map u.op ≫ targetA.obj.map v.op) (b₁ + b₂)
    rw [← Functor.map_comp, ← op_comp]
  · intro _ _ _; rfl

/-- Abstract cokernel criterion in `Sheaf J AddCommGrpCat` from local lifts and fiber
well-definedness. -/
private theorem isCokernel_of_local_lifts {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {AK sourceA targetA : Sheaf J AddCommGrpCat.{u}}
    {ν : AK ⟶ sourceA} {φ₀ : sourceA ⟶ targetA} (zero : ν ≫ φ₀ = 0)
    (hlifts : ∀ (T : C), ∃ S : Sieve T, S ∈ J T ∧
      ∀ {T' : C} (u : T' ⟶ T), S u →
        ∀ b : targetA.obj.obj (op T'), ∃ a : sourceA.obj.obj (op T'),
          φ₀.hom.app (op T') a = b)
    (hwell : ∀ {G : Sheaf J AddCommGrpCat.{u}} (ψ : sourceA ⟶ G) (_ : ν ≫ ψ = 0)
      (T' : C) (a₁ a₂ : sourceA.obj.obj (op T')),
      φ₀.hom.app (op T') a₁ = φ₀.hom.app (op T') a₂ →
      ψ.hom.app (op T') a₁ = ψ.hom.app (op T') a₂) :
    Nonempty (IsColimit (CokernelCofork.ofπ φ₀ zero)) := by
  refine ⟨CokernelCofork.IsColimit.ofπ _ _ (fun {G} ψ hψ => ?_) (fun {G} ψ hψ => ?_)
    (fun {G} ψ hψ m hm => ?_)⟩
  · refine ⟨{
      app := fun T => AddCommGrpCat.ofHom
        { toFun := fun b => (desc_pt_of_local_lifts hlifts hwell ψ hψ T.unop b).choose
          map_zero' := ((desc_pt_of_local_lifts hlifts hwell ψ hψ T.unop 0).choose_spec.2 0
            fun u a ha => by
              rw [map_zero] at ha ⊢
              exact ((hwell ψ hψ _ a 0 (by simpa using ha)).trans (map_zero _)).symm).symm
          map_add' := fun b₁ b₂ => desc_pt_map_add hlifts hwell ψ hψ T.unop b₁ b₂ }
      naturality := fun {T₁ T₂} p => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro b
        exact ((desc_pt_of_local_lifts hlifts hwell ψ hψ T₂.unop (targetA.obj.map p b)).choose_spec.2
          (G.obj.map p (desc_pt_of_local_lifts hlifts hwell ψ hψ T₁.unop b).choose)
          (fun u a ha => by
            have hpu : p ≫ u.op = (u ≫ p.unop).op := by rw [op_comp]; rfl
            change (G.obj.map p ≫ G.obj.map u.op) _ = _
            rw [← Functor.map_comp, hpu]
            exact (desc_pt_of_local_lifts hlifts hwell ψ hψ T₁.unop b).choose_spec.1 (u ≫ p.unop) a (by
              rw [ha]
              change (targetA.obj.map p ≫ targetA.obj.map u.op) b =
                targetA.obj.map (u ≫ p.unop).op b
              rw [← Functor.map_comp, hpu]))).symm }⟩
  · apply Sheaf.hom_ext
    apply NatTrans.ext
    funext T
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    exact ((desc_pt_of_local_lifts hlifts hwell ψ hψ T.unop (φ₀.hom.app T a)).choose_spec.2
      (ψ.hom.app T a) fun u a' ha' => by
        have hnatψ : G.obj.map u.op (ψ.hom.app T a) =
            ψ.hom.app (op _) (sourceA.obj.map u.op a) :=
          (congrArg (fun k => k a) (ψ.hom.naturality u.op)).symm
        rw [hnatψ]
        apply hwell ψ hψ _
        have hnatφ : φ₀.hom.app (op _) (sourceA.obj.map u.op a) =
            targetA.obj.map u.op (φ₀.hom.app T a) :=
          congrArg (fun k => k a) (φ₀.hom.naturality u.op)
        rw [hnatφ, ha']).symm
  · apply Sheaf.hom_ext
    apply NatTrans.ext
    funext T
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro b
    exact (desc_pt_of_local_lifts hlifts hwell ψ hψ T.unop b).choose_spec.2 (m.hom.app T b)
      fun u a ha => by
        have hnatm : G.obj.map u.op (m.hom.app T b) =
            m.hom.app (op _) (targetA.obj.map u.op b) :=
          (congrArg (fun k => k b) (m.hom.naturality u.op)).symm
        rw [hnatm, ← ha]
        exact congrArg (fun k : sourceA ⟶ G => k.hom.app (op _) a) hm

/-- A kernel-cokernel pair in `Sheaf J AddCommGrpCat` is short exact. -/
private theorem shortExact_of_isKernel_isCokernel {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {AK sourceA targetA : Sheaf J AddCommGrpCat.{u}}
    {ν : AK ⟶ sourceA} {φ₀ : sourceA ⟶ targetA} (zero : ν ≫ φ₀ = 0)
    (hKer : IsLimit (KernelFork.ofι ν zero))
    (hCok : IsColimit (CokernelCofork.ofπ φ₀ zero)) :
    (ShortComplex.mk ν φ₀ zero).ShortExact := by
  have hMono : Mono ν := ⟨fun {_} _ _ h => Fork.IsLimit.hom_ext hKer h⟩
  have hEpi : Epi φ₀ := ⟨fun {_} _ _ h => Cofork.IsColimit.hom_ext hCok h⟩
  have hExact : (ShortComplex.mk ν φ₀ zero).Exact := by
    let S := ShortComplex.mk ν φ₀ zero
    let Z : Sheaf J AddCommGrpCat.{u} :=
      ⟨(Functor.const Cᵒᵖ).obj (AddCommGrpCat.of PUnit.{u + 1}), by
        intro E X T _ _ _
        refine ⟨(0 : E ⟶ AddCommGrpCat.of PUnit.{u + 1}), ?_, ?_⟩
        · intro _ _ _
          exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => PUnit.ext _ _)
        · intro _ _
          exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => PUnit.ext _ _)⟩
    have hZ : IsZero Z := by
      rw [IsZero.iff_id_eq_zero]
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext T
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro _
      exact PUnit.ext _ _
    let hLeft : S.LeftHomologyData :=
      { K := AK
        H := Z
        i := ν
        π := 0
        wi := zero
        hi := hKer
        wπ := by simp
        hπ := CokernelCofork.IsColimit.ofπ _ _ (fun {G} s hs =>
          (hZ.to_ G : Z ⟶ G)) (fun {G} s hs => by
            have hf' : hKer.lift (KernelFork.ofι S.f S.zero) = 𝟙 AK := by
              apply (cancel_mono ν).mp
              exact (Fork.IsLimit.lift_ι hKer).trans (Category.id_comp ν).symm
            rw [hf'] at hs
            exact Limits.zero_comp.trans ((Category.id_comp s).symm.trans hs).symm)
          (fun _ _ _ _ => hZ.eq_of_src _ _) }
    let hRight : S.RightHomologyData :=
      { Q := targetA
        H := Z
        p := φ₀
        ι := 0
        wp := zero
        hp := hCok
        wι := by simp
        hι := KernelFork.IsLimit.ofι _ _ (fun {G} s hs =>
          (hZ.from_ G : G ⟶ Z)) (fun {G} s hs => by
            have hg' : hCok.desc (CokernelCofork.ofπ S.g S.zero) = 𝟙 targetA := by
              apply (cancel_epi φ₀).mp
              exact (Cofork.IsColimit.π_desc hCok).trans (Category.comp_id φ₀).symm
            rw [hg'] at hs
            exact Limits.comp_zero.trans ((Category.comp_id s).symm.trans hs).symm)
          (fun _ _ _ _ => hZ.eq_of_tgt _ _) }
    let hHom : S.HomologyData :=
      { left := hLeft
        right := hRight
        iso := Iso.refl Z
        comm := by
          change (0 : AK ⟶ Z) ≫ 𝟙 Z ≫ (0 : Z ⟶ targetA) = ν ≫ φ₀
          simp [zero] }
    exact ⟨⟨hHom, hZ⟩⟩
  exact ShortComplex.ShortExact.mk' hExact hMono hEpi

/-- Construct the five abelian fppf sheaves of linear forms on `V'`, `I'`, `h^* V`, `h^* I`,
and `Vq`, with additive identifications, dual morphisms, commutativity `δ' ≫ φ₁ = φ₀ ≫ δ`,
and short exactness of `0 → AK → A' → A → 0`. -/
@[blueprint "linear_forms_dual_exact"]
theorem linearFormsDualExact {U U' : Scheme.{u}} (h : U' ⟶ U)
    (I : U.Modules) (I' : U'.Modules)
    (W : FiniteLocallyFreeSheaf U) (W' Wq : FiniteLocallyFreeSheaf U')
    (d : I ⟶ W.obj) (d' : I' ⟶ W'.obj)
    (f : (Scheme.Modules.pullback h).obj I ⟶ I')
    (dq : (Scheme.Modules.pullback h).obj W.obj ⟶ W'.obj)
    (rq : W'.obj ⟶ Wq.obj)
    (hAL1 : f ≫ d' = (Scheme.Modules.pullback h).map d ≫ dq)
    (w : dq ≫ rq = 0)
    (hEx : (ShortComplex.mk dq rq w).ShortExact)
    (hSheafI : Presheaf.IsSheaf (Scheme.fppfTopology.over U) (LinearForms I (UnitModule U)))
    (hSheafI' : Presheaf.IsSheaf (Scheme.fppfTopology.over U') (LinearForms I' (UnitModule U'))) :
    let J := Scheme.fppfTopology.over U'
    let O := UnitModule U'
    let V' := W'.obj
    let Vh := (Scheme.Modules.pullback h).obj W.obj
    let Ih := (Scheme.Modules.pullback h).obj I
    let Vq := Wq.obj
    ∃ (sourceA sourceB targetA targetB AK : Sheaf J AddCommGrpCat.{u})
      (eA' : sourceA.obj ⋙ forget AddCommGrpCat ≅ LinearForms V' O)
      (eB' : sourceB.obj ⋙ forget AddCommGrpCat ≅ LinearForms I' O)
      (eA : targetA.obj ⋙ forget AddCommGrpCat ≅ LinearForms Vh O)
      (eB : targetB.obj ⋙ forget AddCommGrpCat ≅ LinearForms Ih O)
      (eK : AK.obj ⋙ forget AddCommGrpCat ≅ LinearForms Vq O),
      (LinearFormsModelAdditive eA' ∧ LinearFormsModelAdditive eB' ∧
        LinearFormsModelAdditive eA ∧ LinearFormsModelAdditive eB ∧
        LinearFormsModelAdditive eK) ∧
      ∃ (δ' : sourceA ⟶ sourceB) (δ : targetA ⟶ targetB)
        (φ₀ : sourceA ⟶ targetA) (φ₁ : sourceB ⟶ targetB) (ν : AK ⟶ sourceA)
        (comm : δ' ≫ φ₁ = φ₀ ≫ δ) (zero : ν ≫ φ₀ = 0),
        (ShortComplex.mk ν φ₀ zero).ShortExact ∧
        IsDualLinearFormsMap dq eA' eA φ₀ ∧
        IsDualLinearFormsMap rq eK eA' ν ∧
        IsDualLinearFormsMap f eB' eB φ₁ ∧
        IsDualLinearFormsMap d' eA' eB' δ' ∧
        IsDualLinearFormsMap ((Scheme.Modules.pullback h).map d) eA eB δ := by
  intro J O V' Vh Ih Vq
  have hO : Scheme.Modules.isFiniteLocallyFree U' O := (𝟙_ (FiniteLocallyFreeSheaf U')).2
  have hVh : Scheme.Modules.isFiniteLocallyFree U' Vh := by
    have hflf := ((FiniteLocallyFreeSheaf.pullback h).obj W).2
    rwa [FiniteLocallyFreeSheaf.pullback_obj_obj] at hflf
  have hSheafV' : Presheaf.IsSheaf J (LinearForms V' O) :=
    HodgeAtoms.VectorGroupScheme.finiteLocallyFree_presheafHom_isSheaf U' V' O W'.2 hO
  have hSheafVh : Presheaf.IsSheaf J (LinearForms Vh O) :=
    HodgeAtoms.VectorGroupScheme.finiteLocallyFree_presheafHom_isSheaf U' Vh O hVh hO
  have hSheafVq : Presheaf.IsSheaf J (LinearForms Vq O) :=
    HodgeAtoms.VectorGroupScheme.finiteLocallyFree_presheafHom_isSheaf U' Vq O Wq.2 hO
  have hSheafIh : Presheaf.IsSheaf J (LinearForms Ih O) :=
    linearForms_isSheaf_pullback h I hSheafI
  let sourceA := linearFormsSheaf V' hSheafV'
  let sourceB := linearFormsSheaf I' hSheafI'
  let targetA := linearFormsSheaf Vh hSheafVh
  let targetB := linearFormsSheaf Ih hSheafIh
  let AK := linearFormsSheaf Vq hSheafVq
  let δ' : sourceA ⟶ sourceB := linearFormsDualMap d' hSheafI' hSheafV'
  let δ : targetA ⟶ targetB := linearFormsDualMap ((Scheme.Modules.pullback h).map d) hSheafIh hSheafVh
  let φ₀ : sourceA ⟶ targetA := linearFormsDualMap dq hSheafVh hSheafV'
  let φ₁ : sourceB ⟶ targetB := linearFormsDualMap f hSheafIh hSheafI'
  let ν : AK ⟶ sourceA := linearFormsDualMap rq hSheafV' hSheafVq
  have comm : δ' ≫ φ₁ = φ₀ ≫ δ := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext T
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    let a' : (PB T.unop).obj V' ⟶ (PB T.unop).obj O := a
    change (PB T.unop).map f ≫ (PB T.unop).map d' ≫ a' =
      (PB T.unop).map ((Scheme.Modules.pullback h).map d) ≫ (PB T.unop).map dq ≫ a'
    rw [← Category.assoc, ← Functor.map_comp, hAL1, Functor.map_comp, Category.assoc]
  have zero : ν ≫ φ₀ = 0 := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext T
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    let a' : (PB T.unop).obj Vq ⟶ (PB T.unop).obj O := a
    change (PB T.unop).map dq ≫ (PB T.unop).map rq ≫ a' = 0
    rw [← Category.assoc, ← Functor.map_comp, w, Functor.map_zero, Limits.zero_comp]
  obtain ⟨hKer⟩ := linearFormsDualMap_isKernel dq rq w hEx hSheafVh hSheafV' hSheafVq zero
  obtain ⟨hCok⟩ := isCokernel_of_local_lifts zero
    (linearFormsDualMap_hlifts dq rq w hEx Wq.2 hSheafVh hSheafV')
    (fun ψ hψ => linearFormsDualMap_hwell dq rq w hEx hSheafVh hSheafV' hSheafVq ψ hψ)
  have hSE := shortExact_of_isKernel_isCokernel zero hKer hCok
  refine ⟨sourceA, sourceB, targetA, targetB, AK,
    linearFormsSheafIso V' hSheafV', linearFormsSheafIso I' hSheafI',
    linearFormsSheafIso Vh hSheafVh, linearFormsSheafIso Ih hSheafIh,
    linearFormsSheafIso Vq hSheafVq,
    ⟨linearFormsSheaf_additive _ _, linearFormsSheaf_additive _ _,
      linearFormsSheaf_additive _ _, linearFormsSheaf_additive _ _,
      linearFormsSheaf_additive _ _⟩,
    δ', δ, φ₀, φ₁, ν, comm, zero,
    hSE,
    linearFormsDualMap_isDual _ _ _,
    linearFormsDualMap_isDual _ _ _,
    linearFormsDualMap_isDual _ _ _,
    linearFormsDualMap_isDual _ _ _,
    linearFormsDualMap_isDual _ _ _⟩

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
