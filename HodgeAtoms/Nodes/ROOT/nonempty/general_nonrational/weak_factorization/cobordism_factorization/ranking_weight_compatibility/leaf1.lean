module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sections

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj TensorProduct

@[expose] public section

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)

/-- The weight summands and projectors of a coherent linearization over a trivial torus action. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1"]
structure CharacterWeightDecomposition {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules) (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) where
  summand : ℤ → SheafOfModules.Submodule E
  projection : (b : ℤ) → E ⟶ (summand b).toSheafOfModules
  inclusion_projection : ∀ b, (summand b).ι ≫ projection b = 𝟙 ((summand b).toSheafOfModules)
  orthogonal : ∀ b c, b ≠ c → (summand b).ι ≫ projection c = 0
  direct_sum : IsIso (Limits.Sigma.desc (fun b => (summand b).ι))
  on_affines :
    let Y : Scheme := (G[R] ⊗ Over.mk p).left
    let q : Y ⟶ X := (Over.forget (S[R])).map (snd (G[R]) (Over.mk p))
    let π : Y ⟶ (G[R]).left := (Over.forget (S[R])).map (fst (G[R]) (Over.mk p))
    let hG : (G[R]).left = Spec (CommRingCat.of (H[R])) :=
      TauCeti.DiagonalizableGroup.groupScheme_X_left R (TauCeti.SplitTorus.characterGroup (Fin 1))
    letI : X.Over (S[R]) := ⟨p⟩
    letI : Y.Over (S[R]) := ⟨(G[R] ⊗ Over.mk p).hom⟩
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
    ∃ (ρ : (U : A) → TauCeti.Comodule R (H[R]) (M U))
      (κ : (U : A) → (M U ⊗[R] H[R]) ≃ₗ[R] N U),
      (∀ (U : A) (s : M U) (z : H[R]),
        κ U (s ⊗ₜ[R] z) =
          (Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
            (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of (H[R]))).inv z))) •
              (q.pullbackSections E U.1 s)) ∧
      (∀ (U : A) (s : M U),
        κ U ((ρ U).coact s) =
          L.pullbackIso.hom.app (q ⁻¹ᵁ U.1)
            (((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ U.1)
              (q.pullbackSections E U.1 s))) ∧
      (∀ (b : ℤ) (U : A),
        letI : TauCeti.Comodule R (H[R]) (M U) := ρ U
        Set.range (Scheme.Modules.Hom.app (summand b).ι U.1) =
          (TauCeti.DiagonalizableGroup.weightSpace (M U) (CoalgHom.id R (H[R])) (χ b) :
            Set (M U))) ∧
      (∀ (b : ℤ) (U : A) (s : M U),
        letI : TauCeti.Comodule R (H[R]) (M U) := ρ U
        Scheme.Modules.Hom.app (summand b).ι U.1 (Scheme.Modules.Hom.app (projection b) U.1 s) =
          TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1)) (M U) (χ b) s)


end HodgeAtoms
