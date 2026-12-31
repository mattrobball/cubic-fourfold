module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.«def».gm_weight_function.equivariant_on_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point

/-!
# The action pullback of a weight function

On the product of the multiplicative group with an affine scheme `V`, the pullback of a function of
weight `d` along the action is a unit, depending only on `d`, times its pullback along the
projection.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- Let the multiplicative group act on an affine scheme `V` over a field. For every integer `d`
there is an invertible function `w` on `G_m × V` such that the pullback of any function of weight
`d` along the action is `w` times its pullback along the projection. -/
@[blueprint "gm_weight_function.unit_of_action"]
theorem exists_unit_smul_appTop (K : Type u) [Field K] (V : Over (Spec (CommRingCat.of K)))
    [IsAffine V.left] [ModObj (multiplicativeGroupScheme K).X V] (d : ℤ) :
    ∃ w : Γ(((multiplicativeGroupScheme K).X ⊗ V).left, ⊤)ˣ,
      ∀ a : Γ(V.left, ⊤), IsWeightFunction K V d a →
        (γ[(multiplicativeGroupScheme K).X, V]).left.appTop a =
          (w : Γ(((multiplicativeGroupScheme K).X ⊗ V).left, ⊤)) *
            (snd (multiplicativeGroupScheme K).X V).left.appTop a := by
  have := isAffine_multiplicativeGroupScheme_tensor K V
  obtain ⟨C, _, _, ⟨e⟩⟩ := exists_specOver_iso K ((multiplicativeGroupScheme K).X ⊗ V)
  let t := e.hom ≫ fst (multiplicativeGroupScheme K).X V
  let v := e.hom ≫ snd (multiplicativeGroupScheme K).X V
  have h1 : t • v = e.hom ≫ γ[(multiplicativeGroupScheme K).X, V] := by
    change lift (e.hom ≫ fst (multiplicativeGroupScheme K).X V)
      (e.hom ≫ snd (multiplicativeGroupScheme K).X V) ≫ γ[(multiplicativeGroupScheme K).X, V] = _
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  let ε : C →+* Γ(Spec (CommRingCat.of C), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom
  let back : Γ(Spec (CommRingCat.of C), ⊤) →+*
    Γ(((multiplicativeGroupScheme K).X ⊗ V).left, ⊤) := e.inv.left.appTop.hom
  have hback : ∀ f, back (e.hom.left.appTop f) = f := by
    intro f
    have h2 : e.hom.left.appTop ≫ e.inv.left.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, ← Over.comp_left, e.inv_hom_id]
      exact Scheme.Hom.id_appTop
    exact ConcreteCategory.congr_hom h2 f
  have hread : ∀ s : Γ(Spec (CommRingCat.of C), ⊤), ∃ c, s = ε c := fun s =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of C)).hom s,
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of C)).hom_inv_id s).symm⟩
  let τ : Cˣ := multiplicativeGroupSchemePointsMulEquiv (R := K) (A := C) t ^ d
  refine ⟨Units.map ((back.comp ε : C →+* _) : C →* _) τ, fun a ha => ?_⟩
  obtain ⟨c, hc⟩ := hread (v.left.appTop a)
  have h2 : (t • v).left.appTop a = ε ((τ : C) * c) := isWeightFunction_iff.mp ha C t v c hc
  have h3 : (t • v).left.appTop a =
      e.hom.left.appTop ((γ[(multiplicativeGroupScheme K).X, V]).left.appTop a) := by
    rw [h1, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have h4 : v.left.appTop a =
      e.hom.left.appTop ((snd (multiplicativeGroupScheme K).X V).left.appTop a) := by
    rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  calc (γ[(multiplicativeGroupScheme K).X, V]).left.appTop a
      = back (ε ((τ : C) * c)) := by rw [← h2, h3, hback]
    _ = back (ε (τ : C)) * back (ε c) := by rw [map_mul, map_mul]
    _ = back (ε (τ : C)) * (snd (multiplicativeGroupScheme K).X V).left.appTop a := by
      rw [← hc, h4, hback]

end HodgeAtoms
