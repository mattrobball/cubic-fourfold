module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.scaled_zero
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}

open TauCeti.SheafOfModules (ringCatSheaf)
local notation "dm" => schemeStack_isDeligneMumford
set_option quotPrecheck false
local notation "top(" a "," T ")" =>
  Prefunctor.obj (Functor.toPrefunctor (CoGrothendieck.map a)) (CoGrothendieck.mk T
    (⟨⟨𝟙 T⟩⟩ : (StackInGroupoids.toSchPseudofunctor (schemeStack T)).obj ⟨op T⟩))

/-- Vanishing of a map of modules can be tested on families carrying
a normalized pole on the whole base. -/
theorem crossVanishing_local_test {s : ℕ} (hM : IsDeligneMumford M(Y,(s + 3),β).X)
    {L N : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing M(Y,(s + 3),β).X.toSchPseudofunctor))}
    (f : L ⟶ N) (hk : (2 : Fin (s + 3)) ≠ 0)
    (test : ∀ (V : Scheme.{0}) (q : StackInGroupoids.Hom (schemeStack V) M(Y,(s + 3),β).X)
      (F : NormalPole (stableMapPointedFamily (Y := Y) (β := β) top(q,V)) 0 1 ⊤),
      (dmModulePullback q hM (dm V)).map f = 0 ↔ F.at hk = 0) :
    ∀ (T : Scheme.{0}) (x : M(Y,(s + 3),β).X.toSchPseudofunctor.obj ⟨op T⟩),
      (dmModulePullback (projectiveBundlePoint (⟨T,x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck))
        hM (dm T)).map f = 0 ↔
      crossVanishing (stableMapPointedFamily (Y := Y) (β := β) (CoGrothendieck.mk T x)) := by
  intro T x
  have hij : (1 : Fin (s + 3)) ≠ 0 := by
    intro h
    have h2 := congrArg Fin.val h
    simp at h2
  have hBof : ∀ B : T.Opens, ⊤ ≤ B.ι ⁻¹ᵁ B := fun B x _ => x.2
  have pb_inj : ∀ (B : T.Opens) (hB : ⊤ ≤ B.ι ⁻¹ᵁ B) (a : Γ(T, B)),
      (Scheme.Hom.appLE B.ι B ⊤ hB).hom a = 0 ↔ a = 0 := fun B hB a =>
    map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.Hom.appLE B.ι B ⊤ hB)).1
  have comp_iff : ∀ B : T.Opens,
      (dmModulePullback (schemeStackMap B.ι) (dm T) (dm B.toScheme)).map
          ((dmModulePullback (projectiveBundlePoint
              (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck)) hM (dm T)).map f) = 0 ↔
        (dmModulePullback ((schemeStackMap B.ι).vcomp (projectiveBundlePoint
            (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck))) hM (dm B.toScheme)).map f = 0 := by
    intro B
    let eMod : dmModulePullback (projectiveBundlePoint
          (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck)) hM (dm T) ⋙
          dmModulePullback (schemeStackMap B.ι) (dm T) (dm B.toScheme) ≅
        dmModulePullback ((schemeStackMap B.ι).vcomp (projectiveBundlePoint
            (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck))) hM (dm B.toScheme) :=
      dmModulePullbackComp (schemeStackMap B.ι) (projectiveBundlePoint
          (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck)) (dm B.toScheme) (dm T) hM
    have hnat := eMod.hom.naturality f
    constructor
    · intro h0
      have h1 : eMod.hom.app L ≫
          (dmModulePullback ((schemeStackMap B.ι).vcomp (projectiveBundlePoint
              (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck)))
            hM (dm B.toScheme)).map f = 0 := by
        rw [← hnat]
        change (dmModulePullback (schemeStackMap B.ι) (dm T) (dm B.toScheme)).map
            ((dmModulePullback (projectiveBundlePoint
                (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck)) hM (dm T)).map f) ≫
          eMod.hom.app N = 0
        rw [h0, Limits.zero_comp]
      have h2 := congrArg (eMod.inv.app L ≫ ·) h1
      simpa [Category.assoc] using h2
    · intro h0
      have h1 : (dmModulePullback (schemeStackMap B.ι) (dm T) (dm B.toScheme)).map
            ((dmModulePullback (projectiveBundlePoint
                (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck)) hM (dm T)).map f) ≫
          eMod.hom.app N = 0 := by
        change (dmModulePullback (projectiveBundlePoint
              (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck)) hM (dm T) ⋙
            dmModulePullback (schemeStackMap B.ι) (dm T) (dm B.toScheme)).map f ≫ eMod.hom.app N = 0
        rw [hnat, h0, Limits.comp_zero]
      have h2 := congrArg (· ≫ eMod.inv.app N) h1
      simpa [Category.assoc] using h2
  have key : ∀ (B : T.Opens) (F : NormalPole (stableMapPointedFamily (Y := Y) (β := β)
        (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck)) 0 1 B),
      (dmModulePullback ((schemeStackMap B.ι).vcomp (projectiveBundlePoint
          (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck))) hM (dm B.toScheme)).map f = 0 ↔
        F.at hk = 0 := by
    intro B F
    obtain ⟨a, ha⟩ : ∃ a : top((schemeStackMap B.ι).vcomp (projectiveBundlePoint
          (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck)), B.toScheme) ⟶
        (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck), a.base = B.ι :=
      ⟨⟨B.ι, 𝟙 _⟩, rfl⟩
    have hB : ⊤ ≤ a.base ⁻¹ᵁ B := by
      intro y _
      rw [ha]
      exact y.2
    obtain ⟨F', -, -, -, hat⟩ := F.exists_baseChange
      (P' := stableMapPointedFamily (Y := Y) (β := β)
        top((schemeStackMap B.ι).vcomp (projectiveBundlePoint
            (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck)), B.toScheme))
      (P := stableMapPointedFamily (Y := Y) (β := β)
        (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck))
      (stableMapCurve_isPullback a) (fun m => stableMapCurveMark_natural m a) (B' := ⊤) hB
    have hat' : F'.at hk = (Scheme.Hom.appLE B.ι B ⊤ (hBof B)).hom (F.at hk) :=
      (hat hk).trans (appLE_apply_congr ha _ _ _)
    refine (test B.toScheme _ F').trans ?_
    rw [hat']
    exact pb_inj B _ _
  constructor
  · intro hpb
    rw [crossVanishing_iff _ hk]
    intro t
    obtain ⟨B, htB, ⟨F⟩⟩ := exists_normalPole (stableMapPointedFamily (Y := Y) (β := β)
      (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck))
      (stableMapPointedFamily_genusZero _) hij t
    refine ⟨B, htB, F, ?_⟩
    have h0 : (dmModulePullback (schemeStackMap B.ι) (dm T) (dm B.toScheme)).map
        ((dmModulePullback (projectiveBundlePoint
            (⟨T, x⟩ : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck)) hM (dm T)).map f) = 0 := by
      have := dmModulePullback_additive (schemeStackMap B.ι) (dm T) (dm B.toScheme)
      rw [hpb, Functor.map_zero]
    exact (key B F).mp ((comp_iff B).mp h0)
  · intro hcv
    apply moduleMap_eq_zero_of_etale
    intro t
    obtain ⟨B, htB, F, hF0⟩ := (crossVanishing_iff _ hk).mp hcv t
    refine ⟨B.toScheme, B.ι, inferInstance, ⟨⟨t, htB⟩, rfl⟩, ?_⟩
    exact (comp_iff B).mpr ((key B F).mpr hF0)
end HodgeAtoms
