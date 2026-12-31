module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.section_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.comp_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.mate_comp
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TopologicalSpace TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
set_option quotPrecheck false in
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X
set_option quotPrecheck false in
local notation "DM" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)

section Sections

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Two module maps satisfying the same short section equation are equal. -/
private theorem unique_of_sections {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r) (DM X) (DM Y)).obj K ⟶ L)
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) (DM X) (DM Y)))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) (DM X) (DM Y)))]
    (e e' : (Scheme.Modules.pullback r).obj A ⟶ B)
    (H : ∀ (U : X.Opens) (x : A.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
        b.inv.app (op ((Opens.map r.base).obj U))
          (mateSection r (degreeZeroMate r K L μ) U (a.hom.app (op U) (ULift.up x))))
    (H' : ∀ (U : X.Opens) (x : A.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e').app U x) =
        b.inv.app (op ((Opens.map r.base).obj U))
          (mateSection r (degreeZeroMate r K L μ) U (a.hom.app (op U) (ULift.up x)))) : e = e' := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv A B).injective
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ULift.up_inj.mp ((H U.unop x).trans (H' U.unop x).symm)

/-- If `y` is the value of the inverse of an isomorphism of presheaves of modules at `z`,
then the isomorphism sends `y` to `z`. -/
private theorem modulePresheafIso_hom_app_eq {C : Type u} [Category.{u} C]
    {R : Cᵒᵖ ⥤ RingCat.{u}} {F G : PresheafOfModules.{u + 1} R} (b : F ≅ G) (U : Cᵒᵖ)
    (y : F.obj U) (z : G.obj U) (h : y = b.inv.app U z) : b.hom.app U y = z := by
  rw [h]
  exact ConcreteCategory.congr_hom (congrArg (fun φ : G ⟶ G => φ.app U) b.inv_hom_id) z

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The composite of two module maps satisfying the short section equation satisfies it
for the composite of the morphisms and the composite derived map. -/
private theorem comp_of_sections {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) [Flat f] [Flat g]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))) (A : X.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))) (B : Y.Modules)
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Z)))]
    (M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Z)))) (C : Z.Modules)
    (c : (uliftModulePresheaf.{u + 1} Z.ringCatSheaf.obj C.val) ≅
      schemeEtaleZariskiModulePresheaf Z ((H₀).obj M))
    (μ : (dmStackDerivedPullback (schemeStackMap f) (DM X) (DM Y)).obj K ⟶ L)
    (ν : (dmStackDerivedPullback (schemeStackMap g) (DM Y) (DM Z)).obj L ⟶ M)
    (e₁ : (Scheme.Modules.pullback f).obj A ⟶ B) (e₂ : (Scheme.Modules.pullback g).obj B ⟶ C)
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM X) (DM Y)))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM X) (DM Y)))]
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing Y) (SmallRing Z)
      (inducedEtaleRingedToposMorphism (schemeStackMap g) (DM Y) (DM Z)))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing Y) (SmallRing Z)
      (inducedEtaleRingedToposMorphism (schemeStackMap g) (DM Y) (DM Z)))]
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Z)
      (inducedEtaleRingedToposMorphism (schemeStackMap (g ≫ f)) (DM X) (DM Z)))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Z)
      (inducedEtaleRingedToposMorphism (schemeStackMap (g ≫ f)) (DM X) (DM Z)))]
    (h₁ : ∀ (U : X.Opens) (x : A.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ e₁).app U x) =
        b.inv.app (op ((Opens.map f.base).obj U))
          (mateSection f (degreeZeroMate f K L μ) U (a.hom.app (op U) (ULift.up x))))
    (h₂ : ∀ (U : Y.Opens) (x : B.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ e₂).app U x) =
        c.inv.app (op ((Opens.map g.base).obj U))
          (mateSection g (degreeZeroMate g L M ν) U (b.hom.app (op U) (ULift.up x))))
    : ∀ (U : X.Opens) (x : A.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).homEquiv _ _ ((Scheme.Modules.pullbackComp g f).inv.app A ≫ (Scheme.Modules.pullback g).map e₁ ≫ e₂)).app U x) =
        c.inv.app (op ((Opens.map (g ≫ f).base).obj U))
          (mateSection (g ≫ f) (degreeZeroMate (g ≫ f) K M (((dmEtaleDerivedTwoMorphism (X := schemeStack X) (Y := schemeStack Z) (DM X) (DM Z)
          (eqToIso (schemeStackMap_comp_eq g f))).app K).hom ≫
        (dmDerivedPullbackCompIso (schemeStackMap f) (schemeStackMap g) (DM X) (DM Y) (DM Z)).hom.app K ≫
        (dmStackDerivedPullback (schemeStackMap g) (DM Y) (DM Z)).map μ ≫ ν)) U (a.hom.app (op U) (ULift.up x))) := by
  intro U x
  have hLHS : ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).homEquiv _ _
        ((Scheme.Modules.pullbackComp g f).inv.app A ≫ (Scheme.Modules.pullback g).map e₁ ≫ e₂)).app U x
      = ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ e₂).app
          ((Opens.map f.base).obj U)
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ e₁).app U x) := by
    refine (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply _ _ _ _).trans ?_
    refine (Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections g f e₁ e₂ U x).trans ?_
    rw [Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply,
      Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply]
  have h2 := h₂ ((Opens.map f.base).obj U)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ e₁).app U x)
  have hx0g := modulePresheafIso_hom_app_eq b (op ((Opens.map f.base).obj U)) _ _ (h₁ U x)
  have KEY := degreeZero_comp_sections f g (DM X) (DM Y) (DM Z) _ _ _ _ _ _
    (degreeZeroMate_comp f g K L M μ ν) U (a.hom.app (op U) (ULift.up x))
  rw [hLHS]
  refine h2.trans ?_
  rw [hx0g]
  exact congrArg _ KEY

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- `comp_of_sections` for a morphism equal to the composite. -/
private theorem comp_of_sections_eq {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) [Flat f] [Flat g]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))) (A : X.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))) (B : Y.Modules)
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Z)))]
    (M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Z)))) (C : Z.Modules)
    (c : (uliftModulePresheaf.{u + 1} Z.ringCatSheaf.obj C.val) ≅
      schemeEtaleZariskiModulePresheaf Z ((H₀).obj M))
    (μ : (dmStackDerivedPullback (schemeStackMap f) (DM X) (DM Y)).obj K ⟶ L)
    (ν : (dmStackDerivedPullback (schemeStackMap g) (DM Y) (DM Z)).obj L ⟶ M)
    (e₁ : (Scheme.Modules.pullback f).obj A ⟶ B) (e₂ : (Scheme.Modules.pullback g).obj B ⟶ C)
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM X) (DM Y)))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM X) (DM Y)))]
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing Y) (SmallRing Z)
      (inducedEtaleRingedToposMorphism (schemeStackMap g) (DM Y) (DM Z)))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing Y) (SmallRing Z)
      (inducedEtaleRingedToposMorphism (schemeStackMap g) (DM Y) (DM Z)))]
    (t : Z ⟶ X) [Flat t] (ht : t = g ≫ f)
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Z)
      (inducedEtaleRingedToposMorphism (schemeStackMap t) (DM X) (DM Z)))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Z)
      (inducedEtaleRingedToposMorphism (schemeStackMap t) (DM X) (DM Z)))]
    (h₁ : ∀ (U : X.Opens) (x : A.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ e₁).app U x) =
        b.inv.app (op ((Opens.map f.base).obj U))
          (mateSection f (degreeZeroMate f K L μ) U (a.hom.app (op U) (ULift.up x))))
    (h₂ : ∀ (U : Y.Opens) (x : B.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ e₂).app U x) =
        c.inv.app (op ((Opens.map g.base).obj U))
          (mateSection g (degreeZeroMate g L M ν) U (b.hom.app (op U) (ULift.up x))))
    : ∀ (U : X.Opens) (x : A.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction t).homEquiv _ _ ((Scheme.Modules.pullbackCongr ht).hom.app A ≫ (Scheme.Modules.pullbackComp g f).inv.app A ≫ (Scheme.Modules.pullback g).map e₁ ≫ e₂)).app U x) =
        c.inv.app (op ((Opens.map t.base).obj U))
          (mateSection t (degreeZeroMate t K M (((dmEtaleDerivedTwoMorphism (X := schemeStack X) (Y := schemeStack Z) (DM X) (DM Z)
          (eqToIso ((congrArg schemeStackMap ht).trans (schemeStackMap_comp_eq g f)))).app K).hom ≫
        (dmDerivedPullbackCompIso (schemeStackMap f) (schemeStackMap g) (DM X) (DM Y) (DM Z)).hom.app K ≫
        (dmStackDerivedPullback (schemeStackMap g) (DM Y) (DM Z)).map μ ≫ ν)) U (a.hom.app (op U) (ULift.up x))) := by
  subst ht
  have e : (Scheme.Modules.pullbackCongr (rfl : g ≫ f = g ≫ f)).hom.app A ≫
      ((Scheme.Modules.pullbackComp g f).inv.app A ≫ (Scheme.Modules.pullback g).map e₁ ≫ e₂) =
      (Scheme.Modules.pullbackComp g f).inv.app A ≫ (Scheme.Modules.pullback g).map e₁ ≫ e₂ := by
    simp [Scheme.Modules.pullbackCongr]
  rw [e]
  exact comp_of_sections f g K A a L B b M C c μ ν e₁ e₂ h₁ h₂

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- A commutative square of flat morphisms whose two composite derived maps agree gives a
commutative square of module maps satisfying the short section equations. -/
theorem square_of_sections {P P' W W' : Scheme.{u}} (q : P' ⟶ P) (r' : W' ⟶ P') (r : W ⟶ P) (f : W' ⟶ W)
    [Flat q] [Flat r'] [Flat r] [Flat f] (hfr : r' ≫ q = f ≫ r)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))) (A : P.Modules)
    (a : (uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf P ((H₀).obj K))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P')))]
    (K' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P')))) (A' : P'.Modules)
    (a' : (uliftModulePresheaf.{u + 1} P'.ringCatSheaf.obj A'.val) ≅
      schemeEtaleZariskiModulePresheaf P' ((H₀).obj K'))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W)))]
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W)))) (B : W.Modules)
    (b : (uliftModulePresheaf.{u + 1} W.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf W ((H₀).obj L))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W')))]
    (L' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W')))) (B' : W'.Modules)
    (b' : (uliftModulePresheaf.{u + 1} W'.ringCatSheaf.obj B'.val) ≅
      schemeEtaleZariskiModulePresheaf W' ((H₀).obj L'))
    (μq : (dmStackDerivedPullback (schemeStackMap q) (DM P) (DM P')).obj K ⟶ K')
    (μr' : (dmStackDerivedPullback (schemeStackMap r') (DM P') (DM W')).obj K' ⟶ L')
    (μr : (dmStackDerivedPullback (schemeStackMap r) (DM P) (DM W)).obj K ⟶ L)
    (μf : (dmStackDerivedPullback (schemeStackMap f) (DM W) (DM W')).obj L ⟶ L')
    (eq : (Scheme.Modules.pullback q).obj A ⟶ A') (er' : (Scheme.Modules.pullback r').obj A' ⟶ B')
    (er : (Scheme.Modules.pullback r).obj A ⟶ B) (ef : (Scheme.Modules.pullback f).obj B ⟶ B')
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing P) (SmallRing P')
      (inducedEtaleRingedToposMorphism (schemeStackMap q) (DM P) (DM P')))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing P) (SmallRing P')
      (inducedEtaleRingedToposMorphism (schemeStackMap q) (DM P) (DM P')))]
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing P') (SmallRing W')
      (inducedEtaleRingedToposMorphism (schemeStackMap r') (DM P') (DM W')))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing P') (SmallRing W')
      (inducedEtaleRingedToposMorphism (schemeStackMap r') (DM P') (DM W')))]
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing P) (SmallRing W)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) (DM P) (DM W)))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing P) (SmallRing W)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) (DM P) (DM W)))]
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing W) (SmallRing W')
      (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM W) (DM W')))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing W) (SmallRing W')
      (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM W) (DM W')))]
    (hq : ∀ (U : P.Opens) (x : A.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _ eq).app U x) =
        a'.inv.app (op ((Opens.map q.base).obj U))
          (mateSection q (degreeZeroMate q K K' μq) U (a.hom.app (op U) (ULift.up x))))
    (hr' : ∀ (U : P'.Opens) (x : A'.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r').homEquiv _ _ er').app U x) =
        b'.inv.app (op ((Opens.map r'.base).obj U))
          (mateSection r' (degreeZeroMate r' K' L' μr') U (a'.hom.app (op U) (ULift.up x))))
    (hr : ∀ (U : P.Opens) (x : A.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ er).app U x) =
        b.inv.app (op ((Opens.map r.base).obj U))
          (mateSection r (degreeZeroMate r K L μr) U (a.hom.app (op U) (ULift.up x))))
    (hf : ∀ (U : W.Opens) (x : B.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ ef).app U x) =
        b'.inv.app (op ((Opens.map f.base).obj U))
          (mateSection f (degreeZeroMate f L L' μf) U (b.hom.app (op U) (ULift.up x))))
    (hμ : (((dmEtaleDerivedTwoMorphism (X := schemeStack P) (Y := schemeStack W') (DM P) (DM W')
          (eqToIso (schemeStackMap_comp_eq r' q))).app K).hom ≫
        (dmDerivedPullbackCompIso (schemeStackMap q) (schemeStackMap r') (DM P) (DM P') (DM W')).hom.app K ≫
        (dmStackDerivedPullback (schemeStackMap r') (DM P') (DM W')).map μq ≫ μr') =
      (((dmEtaleDerivedTwoMorphism (X := schemeStack P) (Y := schemeStack W') (DM P) (DM W')
          (eqToIso ((congrArg schemeStackMap hfr).trans (schemeStackMap_comp_eq f r)))).app K).hom ≫
        (dmDerivedPullbackCompIso (schemeStackMap r) (schemeStackMap f) (DM P) (DM W) (DM W')).hom.app K ≫
        (dmStackDerivedPullback (schemeStackMap f) (DM W) (DM W')).map μr ≫ μf)) :
    (Scheme.Modules.pullbackComp r' q).inv.app A ≫ (Scheme.Modules.pullback r').map eq ≫ er' =
      (Scheme.Modules.pullbackCongr hfr).hom.app A ≫ (Scheme.Modules.pullbackComp f r).inv.app A ≫
        (Scheme.Modules.pullback f).map er ≫ ef := by
  let : PreservesFiniteLimits (Sheaf.modulePullback (SmallRing P) (SmallRing W')
      (inducedEtaleRingedToposMorphism (schemeStackMap (r' ≫ q)) (DM P) (DM W'))) :=
    (flatSchemeDegreeZeroComparison (r' ≫ q) K L' A B' a b').choose
  let : PreservesFiniteColimits (Sheaf.modulePullback (SmallRing P) (SmallRing W')
      (inducedEtaleRingedToposMorphism (schemeStackMap (r' ≫ q)) (DM P) (DM W'))) :=
    (flatSchemeDegreeZeroComparison (r' ≫ q) K L' A B' a b').choose_spec.choose
  have h1 := comp_of_sections q r' K A a K' A' a' L' B' b' μq μr' eq er' hq hr'
  have h2 := comp_of_sections_eq r f K A a L B b L' B' b' μr μf er ef (r' ≫ q) hfr hr hf
  rw [← hμ] at h2
  exact unique_of_sections (r' ≫ q) K L' A B' a b' _ _ _ h1 h2

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- A module map along a flat morphism `t` equal to the composite `g ≫ f` that satisfies the
short section equation for the composite derived map equals the composite module map preceded
by the comparison of pullbacks along `t` and `g ≫ f`. -/
theorem flatDegreeZeroMap_comp_of_sections {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) [Flat f] [Flat g]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))) (A : X.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))) (B : Y.Modules)
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Z)))]
    (M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Z)))) (C : Z.Modules)
    (c : (uliftModulePresheaf.{u + 1} Z.ringCatSheaf.obj C.val) ≅
      schemeEtaleZariskiModulePresheaf Z ((H₀).obj M))
    (μ : (dmStackDerivedPullback (schemeStackMap f) (DM X) (DM Y)).obj K ⟶ L)
    (ν : (dmStackDerivedPullback (schemeStackMap g) (DM Y) (DM Z)).obj L ⟶ M)
    (e₁ : (Scheme.Modules.pullback f).obj A ⟶ B) (e₂ : (Scheme.Modules.pullback g).obj B ⟶ C)
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM X) (DM Y)))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap f) (DM X) (DM Y)))]
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing Y) (SmallRing Z)
      (inducedEtaleRingedToposMorphism (schemeStackMap g) (DM Y) (DM Z)))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing Y) (SmallRing Z)
      (inducedEtaleRingedToposMorphism (schemeStackMap g) (DM Y) (DM Z)))]
    (t : Z ⟶ X) [Flat t] (ht : t = g ≫ f)
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Z)
      (inducedEtaleRingedToposMorphism (schemeStackMap t) (DM X) (DM Z)))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Z)
      (inducedEtaleRingedToposMorphism (schemeStackMap t) (DM X) (DM Z)))]
    (h₁ : ∀ (U : X.Opens) (x : A.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ e₁).app U x) =
        b.inv.app (op ((Opens.map f.base).obj U))
          (mateSection f (degreeZeroMate f K L μ) U (a.hom.app (op U) (ULift.up x))))
    (h₂ : ∀ (U : Y.Opens) (x : B.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ e₂).app U x) =
        c.inv.app (op ((Opens.map g.base).obj U))
          (mateSection g (degreeZeroMate g L M ν) U (b.hom.app (op U) (ULift.up x))))
    (e₃ : (Scheme.Modules.pullback t).obj A ⟶ C)
    (h₃ : ∀ (U : X.Opens) (x : A.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction t).homEquiv _ _ e₃).app U x) =
        c.inv.app (op ((Opens.map t.base).obj U))
          (mateSection t (degreeZeroMate t K M (((dmEtaleDerivedTwoMorphism (X := schemeStack X) (Y := schemeStack Z) (DM X) (DM Z)
          (eqToIso ((congrArg schemeStackMap ht).trans (schemeStackMap_comp_eq g f)))).app K).hom ≫
        (dmDerivedPullbackCompIso (schemeStackMap f) (schemeStackMap g) (DM X) (DM Y) (DM Z)).hom.app K ≫
        (dmStackDerivedPullback (schemeStackMap g) (DM Y) (DM Z)).map μ ≫ ν)) U (a.hom.app (op U) (ULift.up x)))) :
    e₃ = (Scheme.Modules.pullbackCongr ht).hom.app A ≫ (Scheme.Modules.pullbackComp g f).inv.app A ≫ (Scheme.Modules.pullback g).map e₁ ≫ e₂ := by
  have hcomp := comp_of_sections_eq f g K A a L B b M C c μ ν e₁ e₂ t ht h₁ h₂
  exact unique_of_sections t K M A C a c _ e₃ _ h₃ hcomp

end Sections

end HodgeAtoms.Stack
