module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.fine_sections
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)

open Pseudofunctor.CoGrothendieck
open Stacks.AlgebraicGeometry (freeSectionsBasis)
open Stacks.AlgebraicGeometry.Scheme.Modules
attribute [local instance] CategoryTheory.uliftCategory

/-- Sections on the stack identify with sections on each test scheme. A tuple is a frame exactly when the corresponding free sheaf map is invertible, also after arbitrary pullback. -/
theorem isBundleFrame_iff_isIso {X : StackInGroupoids.{0}} (E : StackFiniteLocallyFreeModule X)
    (r : ℕ) :
    ∃ e : ∀ x : X.toSchPseudofunctor.CoGrothendieck,
        Γ((E.pullback x).obj, ⊤) ≃ₗ[Γ(x.base, ⊤)] E.carrier.val.obj (op x),
      ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (s : Fin r → Γ((E.pullback x).obj, ⊤)),
        (IsBundleFrame E x (fun i => e x (s i)) ↔ IsIso (freeHomOfSections (E.pullback x).obj s)) ∧
        ∀ (y : X.toSchPseudofunctor.CoGrothendieck) (f : y ⟶ x),
          IsBundleFrame E y (fun i => (E.carrier.val.map f.op).hom (e x (s i))) ↔
            IsIso ((Scheme.Modules.pullback f.base).map (freeHomOfSections (E.pullback x).obj s)) := by
  let e (x : X.toSchPseudofunctor.CoGrothendieck) :
      Γ((E.pullback x).obj, ⊤) ≃ₗ[Γ(x.base, ⊤)] E.carrier.val.obj (op x) :=
    let a := (Scheme.Modules.pullbackId x.base).inv.app (E.pullback x).obj
    let b := ((PresheafOfModules.evaluation _ (op (Over.mk (𝟙 x)))).mapIso (E.pullbackIso x)).inv
    let L : Γ((E.pullback x).obj, ⊤) →ₗ[Γ(x.base, ⊤)] E.carrier.val.obj (op x) :=
      { toFun := fun v => b (a.app ⊤ v)
        map_add' := by intro v w; rw [map_add, map_add]
        map_smul' := by intro k v; rw [Scheme.Modules.Hom.app_smul, map_smul]; rfl }
    LinearEquiv.ofBijective L ((ConcreteCategory.bijective_of_isIso b).comp
      (ConcreteCategory.bijective_of_isIso (a.app ⊤)))
  let tr {x y : X.toSchPseudofunctor.CoGrothendieck} (f : y ⟶ x) :
      (Scheme.Modules.pullback f.base).obj (E.pullback x).obj ≅ (E.pullback y).obj :=
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (E.pullback x))).symm ≪≫
      (ObjectProperty.ι _).mapIso (stackFiniteLocallyFree_trans E f)
  let res {x y : X.toSchPseudofunctor.CoGrothendieck} (f : y ⟶ x)
      (s : Fin r → Γ((E.pullback x).obj, ⊤)) (i : Fin r) :=
    (tr f).hom.app ⊤ (f.base.pullbackSections (E.pullback x).obj ⊤ (s i))
  have rest {x y : X.toSchPseudofunctor.CoGrothendieck} (f : y ⟶ x)
      (s : Fin r → Γ((E.pullback x).obj, ⊤)) :
      (fun i => (E.carrier.val.map f.op).hom (e x (s i))) = fun i => e y (res f s i) := by
    funext i
    exact (stackFiniteLocallyFree_carrierProjection_naturality E f.op (s i)).symm
  have hm {x y : X.toSchPseudofunctor.CoGrothendieck} (f : y ⟶ x)
      (s : Fin r → Γ((E.pullback x).obj, ⊤)) :
      (SheafOfModules.pullbackObjFreeIso f.base.toRingCatSheafHom (ULift.{0} (Fin r))).inv ≫
        (Scheme.Modules.pullback f.base).map (freeHomOfSections (E.pullback x).obj s) ≫
          (tr f).hom = freeHomOfSections (E.pullback y).obj (res f s) := by
    apply free_hom_ext
    intro i
    rw [freeHomOfSections_transition, freeHomOfSections_app_freeSectionsBasis,
      freeHomOfSections_app_freeSectionsBasis]
  have test (x : X.toSchPseudofunctor.CoGrothendieck) (s : Fin r → Γ((E.pullback x).obj, ⊤)) :
      IsBundleFrame E x (fun i => e x (s i)) ↔ IsIso (freeHomOfSections (E.pullback x).obj s) := by
    rw [isBundleFrame_iff]
    constructor
    · intro h
      apply freeHomOfSections_isIso_of_pullbacks
      intro U
      let y := domainCartesianLift x.fiber U.ι
      let f : y ⟶ x := cartesianLift x.fiber U.ι
      have h' := h y f
      rw [rest] at h'
      let b := (Module.Basis.mk h'.1 h'.2.ge).map (e y).symm
      have hb : ⇑b = res f s := by
        ext i
        simp [b, Module.Basis.coe_mk]
      have bij := bijective_app_top_freeHomOfSections (E.pullback y).obj (res f s)
        (hb ▸ b.linearIndependent) (hb ▸ b.span_eq)
      rw [← hm f s] at bij
      have hu := ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app (X := U.toScheme)
        (SheafOfModules.pullbackObjFreeIso U.ι.toRingCatSheafHom (ULift.{0} (Fin r))).inv ⊤)
      have ht := ConcreteCategory.bijective_of_isIso ((tr f).hom.app ⊤)
      exact (Function.Bijective.of_comp_iff' ht _).mp
        ((Function.Bijective.of_comp_iff _ hu).mp bij)
    · intro h y f
      rw [rest]
      have hi : IsIso (freeHomOfSections (E.pullback y).obj (res f s)) := by
        rw [← hm f s]
        infer_instance
      have h' := freeSectionsBasis_of_iso (asIso (freeHomOfSections (E.pullback y).obj (res f s)))
      simp only [asIso_hom, freeHomOfSections_app_freeSectionsBasis] at h'
      let b := (Module.Basis.mk h'.1 h'.2.ge).map (e y)
      have hb : ⇑b = fun i => e y (res f s i) := by
        funext i
        rw [Module.Basis.map_apply, Module.Basis.coe_mk]
      exact ⟨hb ▸ b.linearIndependent, hb ▸ b.span_eq⟩
  refine ⟨e,fun x s => ⟨test x s, ?_⟩⟩
  intro y f
  rw [rest, test, ← hm f s, isIso_comp_left_iff, isIso_comp_right_iff]

end HodgeAtoms.Stack
