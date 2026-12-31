module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.GlueIdealSheaf

public section

universe u v

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace HodgeAtoms.FppfClosedSchemeDescent

/-- Gluing compatible native ideal sheaves along an open cover. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_effectivity.ideal_sheaf_zariski_glue"]
theorem ideal_sheaf_zariski_glue
    {A : Type v} {X : Scheme.{u}} {U : A → Scheme.{u}}
    (f : ∀ a, U a ⟶ X) [∀ a, IsOpenImmersion (f a)]
    (hcover : ∀ x : X, ∃ a y, f a y = x)
    (I : ∀ a, (U a).IdealSheafData)
    (hcompat : ∀ a b,
      (I a).comap (pullback.fst (f a) (f b)) =
        (I b).comap (pullback.snd (f a) (f b))) :
    ∃ J : X.IdealSheafData, ∀ a, J.comap (f a) = I a := by
  classical
  let idx : X → A := fun x => (hcover x).choose
  have hidx (x : X) : ∃ y, f (idx x) y = x := (hcover x).choose_spec
  let 𝒰 : X.OpenCover.{u} := Scheme.Cover.mkOfCovers X
    (fun x => U (idx x)) (fun x => f (idx x)) (fun x => ⟨x, hidx x⟩)
  let K : ∀ x, (𝒰.X x).IdealSheafData := fun x => I (idx x)
  have hc : GlueCompat 𝒰 K := fun x y => hcompat (idx x) (idx y)
  refine ⟨hironakaGlue K hc, fun a => ?_⟩
  apply ext_of_openCover (𝒰.pullback₁ (f a))
  intro x
  change ((hironakaGlue K hc).comap (f a)).comap (pullback.fst (f a) (f (idx x))) =
    (I a).comap (pullback.fst (f a) (f (idx x)))
  rw [← comap_comp, pullback.condition, comap_comp]
  rw [show (hironakaGlue K hc).comap (f (idx x)) = I (idx x) from glue_comap K hc x]
  exact (hcompat a (idx x)).symm

end HodgeAtoms.FppfClosedSchemeDescent
