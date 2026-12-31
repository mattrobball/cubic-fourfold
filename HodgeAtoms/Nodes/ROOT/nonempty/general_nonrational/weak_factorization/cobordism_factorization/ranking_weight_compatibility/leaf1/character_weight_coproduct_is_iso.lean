module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.weight_proj_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.sigma_desc_iso

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Opposite
open scoped MonObj TensorProduct

@[expose] public section

namespace HodgeAtoms

section
variable {R : Type} [CommRing R]

local notation "S" => Spec (CommRingCat.of R)
local notation "G" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "C" => MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ))

/-- Under the same setup, given the exact `W` from `character_weight_subsheaves_exist` and its
projectors from `character_weight_projectors_exist`, let
`incl b : (W b).toSheafOfModules ⟶ E` be the native inclusion `(W b).ι`. The canonical morphism
`CategoryTheory.Limits.Sigma.desc incl` from the categorical coproduct of these native character
summands to `E` is an isomorphism in `X.Modules`. This conclusion assumes no global finite-weight
or finite-support hypothesis. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso"]
theorem character_weight_coproduct_is_iso
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) (L : @CoherentLinearizationGeneral S G inferInstance X p inferInstance E)
    (haq : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) =
      (Over.forget S).map (snd G (Over.mk p))) :
    let Y : Scheme := (G ⊗ Over.mk p).left
    let q : Y ⟶ X := (Over.forget S).map (snd G (Over.mk p))
    let π : Y ⟶ (G).left := (Over.forget S).map (fst G (Over.mk p))
    let hG : (G).left = Spec (CommRingCat.of C) :=
      TauCeti.DiagonalizableGroup.groupScheme_X_left R (TauCeti.SplitTorus.characterGroup (Fin 1))
    letI : X.Over S := ⟨p⟩
    letI : Y.Over S := ⟨(G ⊗ Over.mk p).hom⟩
    letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U =>
      letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
      Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
    letI : ∀ U : X.Opens,
        Module R (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) := fun U =>
      letI : Module Γ(Y, q ⁻¹ᵁ U)
          (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) :=
        (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))).isModule
      Module.compHom _ ((Y.baseRingToStructurePresheaf R).app (op (q ⁻¹ᵁ U))).hom
    let A := {U : X.Opens // IsAffineOpen U}
    let M := fun U : A => E.val.obj (op U.1)
    let N := fun U : A => ((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U.1))
    ∀ (ρ : (U : A) → TauCeti.Comodule R C (M U))
      (κ : (U : A) → (M U ⊗[R] C) ≃ₗ[R] N U),
      (∀ (U : A) (s : M U) (z : C),
        κ U (s ⊗ₜ[R] z) =
          (Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
            (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of C)).inv z))) •
              (q.pullbackSections E U.1 s)) →
      (∀ (U : A) (s : M U),
        κ U ((ρ U).coact s) =
          L.pullbackIso.hom.app (q ⁻¹ᵁ U.1)
            (((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ U.1)
              (q.pullbackSections E U.1 s))) →
      (∀ (U V : A) (hVU : V.1 ≤ U.1),
        letI : TauCeti.Comodule R C (M U) := ρ U
        letI : TauCeti.Comodule R C (M V) := ρ V
        ∃ r : TauCeti.Comodule.Hom R C (M U) (M V),
          ∀ s : M U, r.toLinearMap s = (E.val.map (homOfLE hVU).op).hom s) →
      ∀ (W : ℤ → SheafOfModules.Submodule E),
        (∀ b : ℤ,
          let Eb := (W b).toSheafOfModules
          let incl : Eb ⟶ E := (W b).ι
          ∀ U : A,
            letI : TauCeti.Comodule R C (M U) := ρ U
            Set.range (Scheme.Modules.Hom.app incl U.1) =
              (TauCeti.DiagonalizableGroup.weightSpace (M U) (CoalgHom.id R C)
                (Multiplicative.ofAdd (α := Fin 1 →₀ ℤ)
                  (Finsupp.single (0 : Fin 1) b)) : Set (M U))) →
        let Eb := fun b : ℤ => (W b).toSheafOfModules
        let incl : (b : ℤ) → (Eb b ⟶ E) := fun b : ℤ => (W b).ι
        ∀ (P : (b : ℤ) → (E ⟶ Eb b)),
          (∀ b : ℤ, incl b ≫ P b = 𝟙 (Eb b)) →
          (∀ (b c : ℤ), b ≠ c → incl b ≫ P c = 0) →
          (∀ (b : ℤ) (U : A) (s : M U),
            letI : TauCeti.Comodule R C (M U) := ρ U
            Scheme.Modules.Hom.app (incl b) U.1 (Scheme.Modules.Hom.app (P b) U.1 s) =
              TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1)) (M U)
                (Multiplicative.ofAdd (α := Fin 1 →₀ ℤ)
                  (Finsupp.single (0 : Fin 1) b)) s) →
          IsIso (CategoryTheory.Limits.Sigma.desc incl) := by
  intro Y q π hG A M N ρ κ h1 h2 h3 W hW Eb incl P hP1 hP2 hP3
  refine sigmaDesc_isIso_of_affine_finite_decomposition E W P hP1 hP2 ?_
  intro U hU s
  let _ : X.Over S := ⟨p⟩
  let _ : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
  let _ : Module R (E.val.obj (op U)) :=
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
  obtain ⟨t, h0, hs⟩ :=
    @comodule_eq_sum_weightProj_rankOne R _ (E.val.obj (op U)) _ _ (ρ ⟨U, hU⟩) s
  have key := fun b : ℤ => hP3 b ⟨U, hU⟩ s
  refine ⟨t, fun b hb => (key b).trans (h0 b hb), ?_⟩
  refine hs.trans (Finset.sum_congr rfl fun b _ => (key b).symm)

end

end HodgeAtoms
