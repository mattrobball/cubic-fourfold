module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.HilbertGraph

/-- A frame of the direct image of a sheaf to the spectrum of a field gives a basis of its global
sections over the field. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.fibre_basis"]
theorem exists_basis_of_frame {K : Type} [Field K] {X : Scheme.{0}} [X.Over (Spec (.of K))]
    (M : X.Modules) {I : Type} [Finite I]
    (φ : SheafOfModules.free (R := (Spec (.of K)).ringCatSheaf) I ≅
      (Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj M) :
    ∃ b : Module.Basis I K Γ(M, ⊤), ∀ i, b i =
      (Scheme.Modules.Hom.app (X := Spec (.of K)) φ.hom ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := (Spec (.of K)).sheaf) I (op ⊤) i) := by
  let q := X ↘ Spec (.of K)
  let F : (Spec (.of K)).Modules := SheafOfModules.free (R := (Spec (.of K)).ringCatSheaf) I
  let γ : Γ(Spec (.of K), ⊤) ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  let b' : Module.Basis I Γ(Spec (.of K), ⊤) Γ(F, ⊤) :=
    TauCeti.SheafOfModules.freeBasis (R := (Spec (.of K)).sheaf) I (op ⊤)
  let mF : Module K Γ(F, ⊤) := Module.compHom _ (γ.symm : K →+* Γ(Spec (.of K), ⊤))
  have hγ : ∀ (c : Γ(Spec (.of K), ⊤)) (x : Γ(F, ⊤)), γ c • x = c • x := fun c x =>
    congrArg (fun r : Γ(Spec (.of K), ⊤) => r • x) (γ.symm_apply_apply c)
  let b₀ : Module.Basis I K Γ(F, ⊤) := b'.mapCoeffs γ hγ
  let φ' : F ≅ (Scheme.Modules.pushforward q).obj M := φ
  have hi : IsIso φ'.hom := φ'.isIso_hom
  let l : Γ(F, ⊤) →ₗ[K] Γ(M, ⊤) :=
    { toFun := fun x => (Scheme.Modules.Hom.app φ'.hom ⊤) x
      map_add' := fun x y => map_add (Scheme.Modules.Hom.app φ'.hom ⊤).hom x y
      map_smul' := fun r x => by
        refine (Scheme.Modules.Hom.app_smul φ'.hom (γ.symm r) x).trans ?_
        have h1 : Scheme.Modules.baseRingToGlobalSections K X r = q.appTop (γ.symm r) :=
          Scheme.Modules.baseRingToGlobalSections_apply K X r
        exact congrArg (fun c : Γ(X, ⊤) => c • (show Γ(M, ⊤) from
          (Scheme.Modules.Hom.app φ'.hom ⊤) x)) h1.symm }
  have hl : Function.Bijective l :=
    ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app φ'.hom ⊤)
  refine ⟨b₀.map (LinearEquiv.ofBijective l hl), fun i => ?_⟩
  refine (Module.Basis.map_apply _ _ _).trans ?_
  exact congrArg l (Module.Basis.mapCoeffs_apply b' γ hγ i)

end HodgeAtoms.HilbertGraph
