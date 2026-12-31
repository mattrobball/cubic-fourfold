module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_first_section.api

public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option backward.isDefEq.respectTransparency false in
/-- Unique comparisons over a common system of projected families assemble
into an isomorphism of slice transformations, retaining the projection equation. -/
theorem forgettingComparisonIsoOfProjections {n : ℕ} {S : Scheme.{0}}
    {M : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0,1}}
    (P D : M ⟶ prestableCurveStack n S)
    (hB : ∀ T : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack n S).obj ⟨T⟩))
    (W : ∀ T : Over S, M.obj ⟨op T⟩ → Scheme.{0}ᵒᵖ ⥤ Type)
    (q : ∀ T a, W T a ⟶ yoneda.obj T.left) :
    let X (T : Over S) := (P.app ⟨op T⟩).toFunctor
    let Y (T : Over S) := (D.app ⟨op T⟩).toFunctor
    ∀ (r : ∀ T a, (familyOf ((X T).obj a)).space.left.obj ⟶ W T a)
      (c : ∀ T a, (familyOf ((Y T).obj a)).space.left.obj ⟶ W T a),
    (∀ T a, r T a ≫ q T a = (familyOf ((X T).obj a)).space.hom.hom) →
    (∀ T a, c T a ≫ q T a = (familyOf ((Y T).obj a)).space.hom.hom) →
    (∀ T a, ∃! m : (X T).obj a ⟶ (Y T).obj a, (familyHom m).left.hom ≫ c T a = r T a) →
    (∀ T a b (φ : a ⟶ b), ∃ w : W T a ⟶ W T b, Mono w ∧
      (familyHom ((X T).map φ)).left.hom ≫ r T b = r T a ≫ w ∧
      (familyHom ((Y T).map φ)).left.hom ≫ c T b = c T a ≫ w) →
    (∀ T U (f : U ⟶ T) (a : M.obj ⟨op T⟩),
      let a' := (M.map f.op.toLoc).toFunctor.obj a
      ∃ w : W U a' ⟶ W T a, IsPullback w (q U a') (q T a) (yoneda.map f.left) ∧
      (familyHom ((P.naturality f.op.toLoc).hom.toNatTrans.app a)).left.hom ≫
        pullback.fst (familyOf ((X T).obj a)).space.hom.hom (yoneda.map f.left) ≫ r T a =
          r U a' ≫ w ∧
      (familyHom ((D.naturality f.op.toLoc).hom.toNatTrans.app a)).left.hom ≫
        pullback.fst (familyOf ((Y T).obj a)).space.hom.hom (yoneda.map f.left) ≫ c T a =
          c U a' ≫ w) →
    ∃ e : P ≅ D, ∀ T a,
      (familyHom ((e.hom.as.app ⟨op T⟩).toNatTrans.app a)).left.hom ≫ c T a = r T a := by
  intro X Y r c hr hc h hv hp
  let m (T : Over S) (a : M.obj ⟨op T⟩) := (h T a).choose
  have hm (T : Over S) (a : M.obj ⟨op T⟩) := (h T a).choose_spec
  let e (T : Over S) : X T ≅ Y T := by
    letI : IsGroupoid (Family n T.left) := hB (op T)
    letI := hB (op T)
    refine NatIso.ofComponents (fun a => asIso (m T a)) ?_
    intro a b φ
    obtain ⟨w, hw, h₁, h₂⟩ := hv T a b φ
    have : IsIso ((Y T).map φ) := IsGroupoid.all_isIso _
    exact forgettingInsertionVertical _ _ _ _ ((X T).map φ) (asIso ((Y T).map φ))
      w h₁ h₂ _ _ (hm T a).2 (hm T b).1
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun T => Cat.Hom.isoMk (e T.as.unop)) ?_,
    fun T a => (hm T a).1⟩
  intro T U f
  apply Cat.Hom₂.ext
  ext a
  obtain ⟨w, hw, h₁, h₂⟩ := hp T.as.unop U.as.unop f.as.unop a
  exact (forgettingInsertionPullback f.as.unop.left _ _ _ _ w _ _ hw (hr _ _) (hc _ _)
    ((P.naturality f).hom.toNatTrans.app a) ((Cat.Hom.toNatIso (D.naturality f)).app a)
    h₁ h₂ _ _ (hm _ a).1 (hm _ _).2).symm

end HodgeAtoms.Stack
