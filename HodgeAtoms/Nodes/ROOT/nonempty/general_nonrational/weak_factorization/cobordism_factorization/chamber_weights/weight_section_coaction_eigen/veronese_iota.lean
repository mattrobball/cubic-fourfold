module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.retraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.sym2_linearization
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.section_equation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.symmetric_power_pullback_aux

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped MonObj TensorProduct

namespace HodgeAtoms

/-- Pulling a section back along a morphism to a smaller open along an equal morphism
is, through the identification of the two morphisms, the inverse comparison applied to
the pullback along the second morphism. -/
theorem pullbackSectionsLE_eq_pullbackCongr_inv_eigen {P X : Scheme} (a q : P ⟶ X)
    (h : a = q) (E : X.Modules) (W : X.Opens) (s : Γ(E, W)) :
    a.pullbackSectionsLE E W (q ⁻¹ᵁ W) (by rw [h]) s =
      (((Scheme.Modules.pullbackCongr h).inv.app E).app (q ⁻¹ᵁ W))
        (q.pullbackSections E W s) := by
  have hle : q ⁻¹ᵁ W ≤ a ⁻¹ᵁ W := by rw [h]
  have hcong := Scheme.Hom.pullbackSectionsLE_congr (g := a) (g' := q) h
    (M := E) (U := W) (V := q ⁻¹ᵁ W) (hV := hle) s
  have hcong' : (((Scheme.Modules.pullbackCongr h).hom.app E).app (q ⁻¹ᵁ W))
        (a.pullbackSectionsLE E W (q ⁻¹ᵁ W) hle s) =
      q.pullbackSections E W s :=
    hcong.trans (Scheme.Hom.pullbackSectionsLE_self _ _ _ _)
  have happ : ∀ {Y : Scheme} {M N K : Y.Modules} {U : Y.Opens} (φ : M ⟶ N) (ψ : N ⟶ K)
      (y : Γ(M, U)), Scheme.Modules.Hom.app (φ ≫ ψ) U y =
        Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U y) := by
    intro Y M N K U φ ψ y
    simp only [Scheme.Modules.Hom.app_apply]
    rfl
  calc a.pullbackSectionsLE E W (q ⁻¹ᵁ W) hle s
      = Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr h).inv.app E) _
          (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr h).hom.app E) _
            (a.pullbackSectionsLE E W (q ⁻¹ᵁ W) hle s)) := by
        rw [← happ ((Scheme.Modules.pullbackCongr h).hom.app E)
          ((Scheme.Modules.pullbackCongr h).inv.app E), Iso.hom_inv_id_app]
        rfl
    _ = (((Scheme.Modules.pullbackCongr h).inv.app E).app (q ⁻¹ᵁ W))
          (q.pullbackSections E W s) :=
        congrArg _ hcong'

section PsiIota

variable {R : Type} [CommRing R] {X P : Scheme}
    (E : X.Modules) [E.IsQuasicoherent] (W : X.AffineZariskiSite) (q : P ⟶ X)
    (hWq : AlgebraicGeometry.IsAffineOpen (q ⁻¹ᵁ W.toOpens))
    {H : Type} [CommRing H] [Algebra R H]
    [Algebra R Γ(X, W.toOpens)] [Module R Γ(E, W.toOpens)]
    [IsScalarTower R Γ(X, W.toOpens) Γ(E, W.toOpens)]
    [SMulCommClass R Γ(X, W.toOpens) Γ(E, W.toOpens)]
    [Module R Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)]
    [Algebra R Γ(P, q ⁻¹ᵁ W.toOpens)]
    [IsScalarTower R Γ(P, q ⁻¹ᵁ W.toOpens)
      Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)]
    [Module Γ(X, W.toOpens)
      Γ(((SheafOfModules.symmetricPower X.sheaf 2).obj E), W.toOpens)]
    [Algebra Γ(P, q ⁻¹ᵁ W.toOpens)
      (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens) ⊗[R] H)]
    (e : Γ(P, q ⁻¹ᵁ W.toOpens) →+* Γ(X, W.toOpens) ⊗[R] H)
    (κ : (Γ(E, W.toOpens) ⊗[R] H) ≃ₗ[R]
      Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens))
    (hκJ : ∀ (c : Γ(P, q ⁻¹ᵁ W.toOpens))
        (m : Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)),
      κ.symm (c • m) = tensorActLin (e c) (κ.symm m))
    (hAlg : ∀ c : Γ(P, q ⁻¹ᵁ W.toOpens),
      algebraMap Γ(P, q ⁻¹ᵁ W.toOpens)
          (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens) ⊗[R] H) c =
        tensorToSymmetricAlgHom (e c))
    (J : SymmetricAlgebra Γ(P, q ⁻¹ᵁ W.toOpens)
        Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens) →+*
      (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens) ⊗[R] H))
    (hJ : ∀ x, J x = symmetricAlgebraRetraction e κ hκJ hAlg x)
    
include hJ in
/-- The generator case of the retraction-Veronese computation for the pullback of
sections: the retraction of the Veronese image of a pulled-back generator is the
Veronese image of the generator tensored with `1`. -/
theorem retraction_veronese_psi_iota (heσ : ∀ b : Γ(X, W.toOpens), e ((q.app W.toOpens).hom b) = b ⊗ₜ[R] 1)
    (hψκ : ∀ m : Γ(E, W.toOpens),
      κ.symm (q.pullbackSections E W.toOpens m) = m ⊗ₜ[R] 1)
    (V : SymmetricAlgebra Γ(X, W.toOpens)
        Γ(((SheafOfModules.symmetricPower X.sheaf 2).obj E), W.toOpens)
        →ₐ[Γ(X, W.toOpens)] SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens))
    (VC : SymmetricAlgebra Γ(P, q ⁻¹ᵁ W.toOpens)
        Γ(((Scheme.Modules.pullback q).obj
          ((SheafOfModules.symmetricPower X.sheaf 2).obj E)), q ⁻¹ᵁ W.toOpens)
        →ₐ[Γ(P, q ⁻¹ᵁ W.toOpens)]
      SymmetricAlgebra Γ(P, q ⁻¹ᵁ W.toOpens)
        Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens))
    (hVC : ∀ y : Γ(((Scheme.Modules.pullback q).obj
          ((SheafOfModules.symmetricPower X.sheaf 2).obj E)), q ⁻¹ᵁ W.toOpens),
      VC (SymmetricAlgebra.ι _ _ y) =
        ((((Scheme.Modules.symmetricPowerSectionsIso
            ((Scheme.Modules.pullback q).obj E) hWq 2).inv
          (((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E).app
            (q ⁻¹ᵁ W.toOpens) y)).val) :
          SymmetricAlgebra Γ(P, q ⁻¹ᵁ W.toOpens)
            Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)))
    (hVι : ∀ n : Γ(((SheafOfModules.symmetricPower X.sheaf 2).obj E), W.toOpens),
      V (SymmetricAlgebra.ι _ _ n) =
        ((Scheme.Modules.symmetricPowerSectionsIso E W.property 2).inv n).val)
    (n : Γ(((SheafOfModules.symmetricPower X.sheaf 2).obj E), W.toOpens)) :
    J (VC (SymmetricAlgebra.ι _ _
        (q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E)
          W.toOpens n))) =
      (V (SymmetricAlgebra.ι _ _ n)) ⊗ₜ[R] 1 := by
  letI : Algebra R (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)) :=
    Algebra.compHom _ (algebraMap R Γ(X, W.toOpens))
  letI : Module R (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)) :=
    Algebra.toModule
  letI : Algebra R (SymmetricAlgebra Γ(X, W.toOpens)
      ↥(PresheafOfModulesOfCommRing.obj (R := X.presheaf) E.val (op W.toOpens))) :=
    Algebra.compHom _ (algebraMap R Γ(X, W.toOpens))
  refine Eq.trans (congrArg J (hVC _)) ?_
  refine Eq.trans (congrArg J (symmetricPowerTransQ_mapₛₗ E W.toOpens W.property q hWq
    (q.pullbackSections E W.toOpens) (fun m => rfl)
    (q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E)
      W.toOpens) (fun n' => rfl) n)) ?_
  refine Eq.trans ((hJ _).trans (symmetricAlgebraRetraction_mapₛₗ_eq_tmul_one e κ hκJ
    hAlg (q.pullbackSections E W.toOpens) heσ hψκ _)) ?_
  exact congrArg (· ⊗ₜ[R] 1) (hVι n).symm

end PsiIota

section LamIota

variable {R : Type} [CommRing R] {S : Scheme}
    {G : Over S} [GrpObj G] {X : Scheme}
    [SheafOfModules.IsCoherent
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))]
    (E : X.Modules) [E.IsQuasicoherent] (p : X ⟶ S) [ModObj G (Over.mk p)]
    (L : CoherentLinearizationGeneral (G := G) p E)
    (W : X.AffineZariskiSite)
    (haq' : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) =
      (Over.forget S).map (snd G (Over.mk p)))
    (hWq : AlgebraicGeometry.IsAffineOpen
      (((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens))
    {H : Type} [CommRing H] [Algebra R H]
    [Algebra R Γ(X, W.toOpens)] [Module R Γ(E, W.toOpens)]
    [IsScalarTower R Γ(X, W.toOpens) Γ(E, W.toOpens)]
    [SMulCommClass R Γ(X, W.toOpens) Γ(E, W.toOpens)]
    [Module R Γ(((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E),
      ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)]
    [Algebra R Γ(((Over.forget S).obj (G ⊗ Over.mk p)),
      ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)]
    [IsScalarTower R Γ(((Over.forget S).obj (G ⊗ Over.mk p)),
      ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)
      Γ(((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E),
        ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)]
    [Module Γ(X, W.toOpens)
      Γ(((SheafOfModules.symmetricPower X.sheaf 2).obj E), W.toOpens)]
    [Algebra Γ(((Over.forget S).obj (G ⊗ Over.mk p)),
      ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)
      (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens) ⊗[R] H)]
    (e : Γ(((Over.forget S).obj (G ⊗ Over.mk p)),
        ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens) →+*
      Γ(X, W.toOpens) ⊗[R] H)
    (κ : (Γ(E, W.toOpens) ⊗[R] H) ≃ₗ[R]
      Γ(((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E),
        ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens))
    (hκJ : ∀ (c : Γ(((Over.forget S).obj (G ⊗ Over.mk p)),
          ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens))
        (m : Γ(((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E),
          ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)),
      κ.symm (c • m) = tensorActLin (e c) (κ.symm m))
    (hAlg : ∀ c : Γ(((Over.forget S).obj (G ⊗ Over.mk p)),
          ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens),
      algebraMap Γ(((Over.forget S).obj (G ⊗ Over.mk p)),
          ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)
          (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens) ⊗[R] H) c =
        tensorToSymmetricAlgHom (e c))
    (J : SymmetricAlgebra Γ(((Over.forget S).obj (G ⊗ Over.mk p)),
          ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)
        Γ(((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E),
          ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens) →+*
      (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens) ⊗[R] H))
    (hJ : ∀ x, J x = symmetricAlgebraRetraction e κ hκJ hAlg x)
    {σ : Γ(X, W.toOpens) →+* Γ(((Over.forget S).obj (G ⊗ Over.mk p)),
      ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)}
    (lamM : Γ(E, W.toOpens) →ₛₗ[σ]
      Γ(((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E),
        ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens))
    (lamN : ↥(PresheafOfModulesOfCommRing.obj (R := X.presheaf)
        ((SheafOfModules.symmetricPower X.sheaf 2).obj E).val (op W.toOpens)) →ₛₗ[σ]
      ↥(PresheafOfModulesOfCommRing.obj
        (R := ((Over.forget S).obj (G ⊗ Over.mk p)).presheaf)
        ((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj
          ((SheafOfModules.symmetricPower X.sheaf 2).obj E)).val
        (op (((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens))))
    (hσq : ∀ b : Γ(X, W.toOpens),
      σ b = (((Over.forget S).map (snd G (Over.mk p))).app W.toOpens).hom b)
    (hσe : ∀ b : Γ(X, W.toOpens), e (σ b) = b ⊗ₜ[R] 1)
    (hlamM : ∀ m : Γ(E, W.toOpens), lamM m =
      L.pullbackIso.hom.app (((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)
        ((((Scheme.Modules.pullbackCongr haq').inv.app E).app
            (((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens))
          (((Over.forget S).map (snd G (Over.mk p))).pullbackSections E W.toOpens m)))
    (hlamN : ∀ n' : Γ(((SheafOfModules.symmetricPower X.sheaf 2).obj E), W.toOpens),
      lamN n' = (sym2Linearization p E L).pullbackIso.hom.app
          (((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)
        ((((Scheme.Modules.pullbackCongr haq').inv.app
            ((SheafOfModules.symmetricPower X.sheaf 2).obj E)).app
            (((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens))
          (((Over.forget S).map (snd G (Over.mk p))).pullbackSections
            ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W.toOpens n')))
    (ρ : Γ(E, W.toOpens) →ₗ[R] Γ(E, W.toOpens) ⊗[R] H)
    (hρB : ∀ (b : Γ(X, W.toOpens)) (m : Γ(E, W.toOpens)), ρ (b • m) = b • ρ m)
    (hlamMκ : ∀ m : Γ(E, W.toOpens), κ.symm (lamM m) = ρ m)
    (hL2 : (sym2Linearization p E L).pullbackIso.hom =
      ((Scheme.Modules.pullbackSymmetricPowerComparison
          ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) 2).app E) ≫
        (SheafOfModules.symmetricPower ((Over.forget S).obj (G ⊗ Over.mk p)).sheaf 2).map
          L.pullbackIso.hom ≫
        inv ((Scheme.Modules.pullbackSymmetricPowerComparison
          ((Over.forget S).map (snd G (Over.mk p))) 2).app E))
    
include haq' hσq lamM hlamM hlamN hσe ρ hρB hlamMκ hL2 L p e κ hκJ hAlg J hJ in
/-- The generator case of the retraction-Veronese computation for the linearized
pullback of sections: the retraction of the Veronese image of a linearized generator
is the symmetric weight coaction of the Veronese image of the generator. -/
theorem retraction_veronese_lam_iota (V : SymmetricAlgebra Γ(X, W.toOpens)
        Γ(((SheafOfModules.symmetricPower X.sheaf 2).obj E), W.toOpens)
        →ₐ[Γ(X, W.toOpens)] SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens))
    (VC : SymmetricAlgebra Γ(((Over.forget S).obj (G ⊗ Over.mk p)),
          ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)
        Γ(((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj
          ((SheafOfModules.symmetricPower X.sheaf 2).obj E)),
          ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)
        →ₐ[Γ(((Over.forget S).obj (G ⊗ Over.mk p)),
          ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)]
      SymmetricAlgebra Γ(((Over.forget S).obj (G ⊗ Over.mk p)),
          ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)
        Γ(((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E),
          ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens))
    (hVC : ∀ y : Γ(((Scheme.Modules.pullback
            ((Over.forget S).map (snd G (Over.mk p)))).obj
          ((SheafOfModules.symmetricPower X.sheaf 2).obj E)),
          ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens),
      VC (SymmetricAlgebra.ι _ _ y) =
        ((((Scheme.Modules.symmetricPowerSectionsIso
            ((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E)
            hWq 2).inv
          (((Scheme.Modules.pullbackSymmetricPowerComparison
              ((Over.forget S).map (snd G (Over.mk p))) 2).app E).app
            (((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens) y)).val) :
          SymmetricAlgebra Γ(((Over.forget S).obj (G ⊗ Over.mk p)),
              ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)
            Γ(((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E),
              ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)))
    (hVι : ∀ n : Γ(((SheafOfModules.symmetricPower X.sheaf 2).obj E), W.toOpens),
      V (SymmetricAlgebra.ι _ _ n) =
        ((Scheme.Modules.symmetricPowerSectionsIso E W.property 2).inv n).val)
    (n : Γ(((SheafOfModules.symmetricPower X.sheaf 2).obj E), W.toOpens)) :
    J (VC (SymmetricAlgebra.ι _ _ (lamN n))) =
      symmetricWeightCoaction ρ hρB (V (SymmetricAlgebra.ι _ _ n)) := by
  letI : Algebra R (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)) :=
    Algebra.compHom _ (algebraMap R Γ(X, W.toOpens))
  letI : Module R (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)) :=
    Algebra.toModule
  have hle : ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens ≤
      ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) ⁻¹ᵁ W.toOpens :=
    haq' ▸ le_refl _
  have hσa : ∀ b : Γ(X, W.toOpens),
      (((Over.forget S).obj (G ⊗ Over.mk p)).presheaf.map (homOfLE hle).op).hom
          (((TauCeti.SheafOfModules.commRingCatHom ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))).toRingCatSheafHom).app
            (op W.toOpens)).hom b) =
        (((Over.forget S).map (snd G (Over.mk p))).app W.toOpens).hom b := by
    intro b
    have hkey : ∀ {f g : ((Over.forget S).obj (G ⊗ Over.mk p)) ⟶ X}
        (h : f = g) (b : Γ(X, W.toOpens)),
        (f.appLE W.toOpens (g ⁻¹ᵁ W.toOpens) (h.symm ▸ le_refl (g ⁻¹ᵁ W.toOpens))).hom b =
          (g.app W.toOpens).hom b := by
      intro f g h b
      subst h
      show (((Over.forget S).obj (G ⊗ Over.mk p)).presheaf.map
          (homOfLE (Eq.refl f ▸ le_refl (f ⁻¹ᵁ W.toOpens))).op).hom
          ((f.app W.toOpens).hom b) = (f.app W.toOpens).hom b
      rw [show (homOfLE (Eq.refl f ▸ le_refl (f ⁻¹ᵁ W.toOpens))).op =
          𝟙 (op (f ⁻¹ᵁ W.toOpens)) from Subsingleton.elim _ _]
      simp
    have h2 : (((Over.forget S).obj (G ⊗ Over.mk p)).presheaf.map
          (homOfLE hle).op).hom
          (((TauCeti.SheafOfModules.commRingCatHom ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))).toRingCatSheafHom).app
            (op W.toOpens)).hom b) =
        (((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))).appLE W.toOpens (((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens) hle).hom b := rfl
    rw [h2]
    exact hkey haq' b
  have hσ : ∀ b : Γ(X, W.toOpens),
      (((Over.forget S).obj (G ⊗ Over.mk p)).presheaf.map (homOfLE hle).op).hom
          (((TauCeti.SheafOfModules.commRingCatHom ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))).toRingCatSheafHom).app
            (op W.toOpens)).hom b) = σ b :=
    fun b => (hσa b).trans (hσq b).symm
  have hlamM2 : ∀ m : Γ(E, W.toOpens), lamM m =
      L.pullbackIso.hom.app (((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)
        (((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))).pullbackSectionsLE E W.toOpens (((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens) hle m) := by
    intro m
    rw [pullbackSectionsLE_eq_pullbackCongr_inv_eigen ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) ((Over.forget S).map (snd G (Over.mk p))) haq' E W.toOpens m]
    exact hlamM m
  have hlamN2 : ∀ n' : Γ(((SheafOfModules.symmetricPower X.sheaf 2).obj E), W.toOpens),
      lamN n' = (sym2Linearization p E L).pullbackIso.hom.app (((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)
        (((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))).pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj E)
          W.toOpens (((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens) hle n') := by
    intro n'
    rw [pullbackSectionsLE_eq_pullbackCongr_inv_eigen ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) ((Over.forget S).map (snd G (Over.mk p))) haq' _ W.toOpens n']
    exact hlamN n'
  calc J (VC (SymmetricAlgebra.ι _ _ (lamN n)))
      = J (((((Scheme.Modules.symmetricPowerSectionsIso
            ((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E) hWq 2).inv
          (((Scheme.Modules.pullbackSymmetricPowerComparison ((Over.forget S).map (snd G (Over.mk p))) 2).app E).app
            (((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens) (lamN n))).val) :
          SymmetricAlgebra Γ(((Over.forget S).obj (G ⊗ Over.mk p)), ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens)
            Γ(((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E), ((Over.forget S).map (snd G (Over.mk p))) ⁻¹ᵁ W.toOpens))) :=
        congrArg J (hVC _)
    _ = J (SymmetricAlgebra.mapₛₗ lamM
          (((Scheme.Modules.symmetricPowerSectionsIso E W.property 2).inv n).val)) :=
        congrArg J (symmetricPowerTransA_mapₛₗ_two E W.toOpens W.property ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) ((Over.forget S).map (snd G (Over.mk p))) hle hWq
          L.pullbackIso.hom (sym2Linearization p E L).pullbackIso.hom hL2 lamM hσ
          hlamM2 lamN hlamN2 n)
    _ = symmetricWeightCoaction ρ hρB
          (((Scheme.Modules.symmetricPowerSectionsIso E W.property 2).inv n).val) :=
        (hJ _).trans (symmetricAlgebraRetraction_mapₛₗ_eq_symmetricWeightCoaction
          e κ hκJ hAlg lamM hσe ρ hρB hlamMκ _)
    _ = symmetricWeightCoaction ρ hρB (V (SymmetricAlgebra.ι _ _ n)) :=
        congrArg _ (hVι n).symm
end LamIota

end HodgeAtoms
