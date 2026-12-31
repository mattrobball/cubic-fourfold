module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Sheaves.Sheaf
import TauCeti.CategoryTheory.ConcreteCategory.Basic

public section

open CategoryTheory Opposite Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The transport underlying the invariant-sheaf condition: given a morphism `q : X ⟶ Y` of
schemes, morphisms `σ pr : Z ⟶ X` with `σ ≫ q = pr ≫ q`, and a section `s` of the structure sheaf
of `X` over `q⁻¹ O` whose `σ`- and `pr`-images agree, the two maps of the pushed-forward structure
sheaf over `O` (`pushforward σC ≫ eqToHom (reindex along σ≫q = pr≫q)` and `pushforward prC`) agree
on `s`. -/
@[blueprint "def.affine_good_quotient_gm.pushforward_invariant_section_eq"]
theorem pushforward_invariant_section_eq
    {X Y Z : Scheme.{u}} (q : X ⟶ Y) (σ pr : Z ⟶ X)
    (hinv : σ ≫ q = pr ≫ q) (O : Y.Opens) (s : Γ(X, q ⁻¹ᵁ O))
    (hs : (σ.app (q ⁻¹ᵁ O)) s =
      (pr.appLE (q ⁻¹ᵁ O) ((σ ≫ q) ⁻¹ᵁ O) (le_of_eq (congrArg (fun k => k ⁻¹ᵁ O) hinv))) s) :
    (((TopCat.Sheaf.pushforward CommRingCat q.base).map
        (⟨σ.c⟩ : X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat σ.base).obj Z.sheaf) ≫
      eqToHom (congrArg (fun k : Z ⟶ Y =>
        (TopCat.Sheaf.pushforward CommRingCat k.base).obj Z.sheaf) hinv)).hom.app (op O))
        (show ((TopCat.Sheaf.pushforward CommRingCat q.base).obj X.sheaf).obj.obj (op O) from s) =
      (((TopCat.Sheaf.pushforward CommRingCat q.base).map
        (⟨pr.c⟩ : X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat pr.base).obj Z.sheaf)).hom.app (op O))
        (show ((TopCat.Sheaf.pushforward CommRingCat q.base).obj X.sheaf).obj.obj (op O) from s) := by
  -- A component of `pushforward.map` over `O` is the component of the source map over `q ⁻¹ O`.
  have step (k : Z ⟶ X) (s' : Γ(X, q ⁻¹ᵁ O)) :
      (((TopCat.Sheaf.pushforward CommRingCat q.base).map
        (⟨k.c⟩ : X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat k.base).obj Z.sheaf))
          ).hom.app (op O)
          (show ((TopCat.Sheaf.pushforward CommRingCat q.base).obj X.sheaf).obj.obj (op O) from s') =
        k.app (q ⁻¹ᵁ O) (show X.sheaf.obj.obj (op (q ⁻¹ᵁ O)) from s') := by
    rw [TopCat.Sheaf.pushforward_map, TopCat.Presheaf.pushforward_map_app]
    rfl
  have hσ := step σ s
  have hπ := step pr s
  rw [TopCat.Sheaf.comp_app, ConcreteCategory.comp_apply, hσ]
  rw [hπ]
  rw [hs]
  -- The `eqToHom` transport along `congrArg hinv`, reindexing `(σ ≫ q)⁻¹O` back to `pr⁻¹(q⁻¹O)`,
  -- is the identity on the underlying section, and the two `appLE` indices agree (`hidx`).
  have hidx : ((σ ≫ q) ⁻¹ᵁ O) = (pr ⁻¹ᵁ (q ⁻¹ᵁ O)) := by
    rw [hinv, Scheme.Hom.comp_preimage]
  rw [Scheme.Hom.app_eq_appLE]
  -- Goal: `eqToHom(pf).hom.app(op O) (appLE pr ((σ≫q)⁻¹O) s) = appLE pr (pr⁻¹(q⁻¹O)) s`.
  -- Both sides are elements of `Γ(Z, pr⁻¹(q⁻¹O))`.  The eqToHom acts as the identity on the
  -- underlying element (`TauCeti.eqToHom_apply_heq`), and the two `appLE` maps are the same map
  -- at the (propositionally) equal opens.
  have e1 : (Scheme.Hom.appLE pr (q ⁻¹ᵁ O) ((σ ≫ q) ⁻¹ᵁ O)
        (le_of_eq (congrArg (fun k => k ⁻¹ᵁ O) hinv)) s) ≍
      ((Scheme.Hom.appLE pr (q ⁻¹ᵁ O) (pr ⁻¹ᵁ (q ⁻¹ᵁ O)) le_rfl) s) := by
    have hmap := Scheme.Hom.appLE_map' (f := pr) (U := q ⁻¹ᵁ O)
      (V := (σ ≫ q) ⁻¹ᵁ O) (V' := pr ⁻¹ᵁ (q ⁻¹ᵁ O))
      (le_of_eq (congrArg (fun k => k ⁻¹ᵁ O) hinv)) hidx
    -- `appLE` at a fixed open is independent of the `≤` proof.
    have hle_subs : ∀ (h1 h2 : pr ⁻¹ᵁ (q ⁻¹ᵁ O) ≤ pr ⁻¹ᵁ (q ⁻¹ᵁ O)),
        Scheme.Hom.appLE pr (q ⁻¹ᵁ O) (pr ⁻¹ᵁ (q ⁻¹ᵁ O)) h1 =
          Scheme.Hom.appLE pr (q ⁻¹ᵁ O) (pr ⁻¹ᵁ (q ⁻¹ᵁ O)) h2 := by
      intro h1 h2; exact congrArg _ (Subsingleton.elim _ _)
    rw [← hmap, ConcreteCategory.comp_apply]
    -- Reduce to `HEq (map (eqToHom hidx).op x) x` for `x = appLE V' _ s`.
    refine (show (Z.presheaf.map (eqToHom hidx).op)
        (Scheme.Hom.appLE pr (q ⁻¹ᵁ O) (pr ⁻¹ᵁ (q ⁻¹ᵁ O)) le_rfl s) ≍
      (Scheme.Hom.appLE pr (q ⁻¹ᵁ O) (pr ⁻¹ᵁ (q ⁻¹ᵁ O)) le_rfl s) from ?_)
    rw [CategoryTheory.eqToHom_op, CategoryTheory.eqToHom_map]
    exact TauCeti.eqToHom_apply_heq _ _
  -- Bridge: the app of a sheaf-level `eqToHom` is the `eqToHom` of the section rings.
  have key : ((eqToHom (congrArg (fun k : Z ⟶ Y =>
        (TopCat.Sheaf.pushforward CommRingCat k.base).obj Z.sheaf) hinv)).hom.app (op O)) =
      eqToHom (congrArg (fun S => S.obj.obj (op O))
        (congrArg (fun k : Z ⟶ Y =>
          (TopCat.Sheaf.pushforward CommRingCat k.base).obj Z.sheaf) hinv)) := by
    simpa using CategoryTheory.eqToHom_map (F := CategoryTheory.sheafSections _ CommRingCat |>.obj (op O)) (congrArg (fun k : Z ⟶ Y => (TopCat.Sheaf.pushforward CommRingCat k.base).obj Z.sheaf) hinv)
  -- Assemble: rewrite the LHS outer map by `key`, then use `eqToHom`-identity (`heq`) and `e1`.
  erw [key]
  refine eq_of_heq ?_
  refine (TauCeti.eqToHom_apply_heq _ _).trans e1

end HodgeAtoms
