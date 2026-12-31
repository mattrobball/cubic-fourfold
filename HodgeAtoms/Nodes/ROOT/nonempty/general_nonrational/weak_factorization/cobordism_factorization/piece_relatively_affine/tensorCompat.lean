module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

/-- A tensor product of sheaf morphisms acts on a tensor product of sections
factorwise. -/
theorem tensorHom_app_tmulRight {Y : Scheme} {M N M' N' : Y.Modules} (φ : M ⟶ M')
    (ψ : N ⟶ N') {U : Y.Opens} (t : Γ(N, U)) (s : Γ(M, U)) :
    (φ ⊗ₘ ψ).app U (tmulRight M t s) = tmulRight M' (ψ.app U t) (φ.app U s) := by
  have hWhiskerRightApp : ∀ {F F' L : Y.Modules} (φ : F ⟶ F') (e : Γ(L, U)) (t : Γ(F, U)),
      (φ ▷ L).app U (tmulRight F e t) = tmulRight F' e (φ.app U t) := by
    intro F F' L φ e t
    rw [tmulRight_apply, tmulRight_apply]
    have h := congrArg (fun θ => θ.hom (t ⊗ₜ e))
      (Functor.LaxMonoidal.μ_natural_left (Scheme.Modules.sectionsFunctor U) φ L)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    simp [Hom.app_apply] at h ⊢
    exact h.symm
  rw [tensorHom_def, Hom.comp_app, ConcreteCategory.comp_apply, hWhiskerRightApp,
    whiskerLeft_app_tmulRight]

/-- Pulling back a tensor product of sections along a scheme morphism gives, through
the lax monoidal comparison of the pullback functor, the tensor product of the
pullbacks. -/
theorem pullbackSectionsLE_tmulRight {Z X : Scheme} (g : Z ⟶ X) (M N : X.Modules)
    {U : X.Opens} {V : Z.Opens} (hV : V ≤ g ⁻¹ᵁ U) (t : Γ(N, U)) (s : Γ(M, U)) :
    g.pullbackSectionsLE (M ⊗ N) U V hV (tmulRight M t s)
      = (Functor.LaxMonoidal.μ (Scheme.Modules.pullback g) M N).app V
          (tmulRight ((Scheme.Modules.pullback g).obj M)
            (g.pullbackSectionsLE N U V hV t) (g.pullbackSectionsLE M U V hV s)) := by
  have hδiso : Function.Injective
      ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N).app V) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).1
  apply hδiso
  have hn := PresheafOfModules.naturality_apply
    ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N).val) (homOfLE hV).op
    (Scheme.Hom.pullbackSections g (M ⊗ N) U (tmulRight M t s))
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  erw [hn, tmulRight_apply, Scheme.Hom.δ_app_pullbackSections_μ]
  simp only [← ConcreteCategory.comp_apply, ← Hom.comp_app, Functor.Monoidal.μ_δ,
    Hom.id_app, ConcreteCategory.id_apply]
  rw [← tmulRight_apply]
  erw [Scheme.Modules.map_tmulRight, ← Scheme.Hom.pullbackSectionsLE_apply,
    ← Scheme.Hom.pullbackSectionsLE_apply]

/-- The pullback-tensor-power comparison is compatible with the block decomposition
of tensor powers: pulling back the block decomposition and then comparing agrees
with comparing each block and then decomposing. -/
theorem pullbackTensorPowComparison_addIso {Z X : Scheme} (f : Z ⟶ X) (L : X.Modules)
    (m n : ℕ) :
    (Scheme.Modules.pullback f).map (TauCeti.tensorPowAddIso L m n).hom ≫
        pullbackTensorPowComparison f L (n + m)
      = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (TauCeti.tensorPow L m)
          (TauCeti.tensorPow L n) ≫
        (pullbackTensorPowComparison f L m ⊗ₘ pullbackTensorPowComparison f L n) ≫
        (TauCeti.tensorPowAddIso ((Scheme.Modules.pullback f).obj L) m n).hom := by
  induction m with
  | zero =>
    simp only [TauCeti.tensorPowAddIso_zero, pullbackTensorPowComparison_zero, Nat.add_zero]
    rw [Functor.OplaxMonoidal.δ_comp_η_tensorHom_comp_leftUnitor_hom]
  | succ m ih =>
    show (Scheme.Modules.pullback f).map (TauCeti.tensorPowAddIso L (m + 1) n).hom ≫
          pullbackTensorPowComparison f L ((n + m) + 1) = _
    rw [TauCeti.tensorPowAddIso_succ_hom, Functor.map_comp,
      pullbackTensorPowComparison_succ, TauCeti.tensorPowAddIso_succ_hom,
      pullbackTensorPowComparison_succ]
    calc ((Scheme.Modules.pullback f).map (α_ L (TauCeti.tensorPow L m)
            (TauCeti.tensorPow L n)).hom ≫
          (Scheme.Modules.pullback f).map (L ◁ (TauCeti.tensorPowAddIso L m n).hom)) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L (TauCeti.tensorPow L (n + m)) ≫
          (Scheme.Modules.pullback f).obj L ◁ pullbackTensorPowComparison f L (n + m)
        = (Scheme.Modules.pullback f).map (α_ L (TauCeti.tensorPow L m)
            (TauCeti.tensorPow L n)).hom ≫
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L
            (TauCeti.tensorPow L m ⊗ TauCeti.tensorPow L n) ≫
          ((Scheme.Modules.pullback f).obj L ◁
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (TauCeti.tensorPow L m)
              (TauCeti.tensorPow L n)) ≫
          (α_ ((Scheme.Modules.pullback f).obj L)
            ((Scheme.Modules.pullback f).obj (TauCeti.tensorPow L m))
            ((Scheme.Modules.pullback f).obj (TauCeti.tensorPow L n))).inv ≫
          ((α_ ((Scheme.Modules.pullback f).obj L)
            ((Scheme.Modules.pullback f).obj (TauCeti.tensorPow L m))
            ((Scheme.Modules.pullback f).obj (TauCeti.tensorPow L n))).hom ≫
          ((Scheme.Modules.pullback f).obj L ◁
            ((pullbackTensorPowComparison f L m ⊗ₘ pullbackTensorPowComparison f L n) ≫
              (TauCeti.tensorPowAddIso ((Scheme.Modules.pullback f).obj L) m n).hom))) := by
          simp only [Category.assoc, ← Functor.OplaxMonoidal.δ_natural_right_assoc,
            ← MonoidalCategory.whiskerLeft_comp, ih]
          simp only [MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id_assoc]
      _ = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (TauCeti.tensorPow L (m + 1))
            (TauCeti.tensorPow L n) ≫
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L (TauCeti.tensorPow L m) ▷
            (Scheme.Modules.pullback f).obj (TauCeti.tensorPow L n)) ≫
          ((α_ ((Scheme.Modules.pullback f).obj L)
            ((Scheme.Modules.pullback f).obj (TauCeti.tensorPow L m))
            ((Scheme.Modules.pullback f).obj (TauCeti.tensorPow L n))).hom ≫
          ((Scheme.Modules.pullback f).obj L ◁
            ((pullbackTensorPowComparison f L m ⊗ₘ pullbackTensorPowComparison f L n) ≫
              (TauCeti.tensorPowAddIso ((Scheme.Modules.pullback f).obj L) m n).hom))) := by
          simp only [← Functor.OplaxMonoidal.δ_comp_δ_whiskerRight_assoc]
      _ = _ := by
          simp [MonoidalCategory.tensorHom_def]

end HodgeAtoms
