module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.symmetric_power_pullback_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.section_equation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.veronese_iota

public section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- A section of the graded symmetric algebra satisfying the character equation for two equal
morphisms `a = q`: read in the symmetric algebra of the sections, the linearized pullback of the
section is `c` times its pullback. -/
theorem mapₛₗ_eq_smul_of_gradedCharacterEquation {Y P : Scheme} (E₂ : Y.Modules) [E₂.IsQuasicoherent]
    (W : Y.AffineZariskiSite) (a q : P ⟶ Y) (haq : a = q)
    (hWq : AlgebraicGeometry.IsAffineOpen (q ⁻¹ᵁ W.toOpens))
    (φ : (Scheme.Modules.pullback a).obj E₂ ⟶ (Scheme.Modules.pullback q).obj E₂)
    (d : ℕ) (c : Γ(P, q ⁻¹ᵁ W.toOpens))
    (t : Γ((((gradedSymmetricAlgebra Y).obj ⟨E₂, inferInstance⟩).obj.X d), W.toOpens))
    (ht : gradedSymmetricCharacterEquation a q ⟨E₂, inferInstance⟩ φ W.toOpens d c t)
    (lamN : ↥(PresheafOfModulesOfCommRing.obj (R := Y.presheaf) E₂.val (op W.toOpens))
      →ₛₗ[(q.app W.toOpens).hom]
      ↥(PresheafOfModulesOfCommRing.obj (R := P.presheaf)
        ((Scheme.Modules.pullback q).obj E₂).val (op (q ⁻¹ᵁ W.toOpens))))
    (hlamN : ∀ m : Γ(E₂, W.toOpens), lamN m =
      φ.app (q ⁻¹ᵁ W.toOpens)
        ((((Scheme.Modules.pullbackCongr haq).inv.app E₂).app (q ⁻¹ᵁ W.toOpens))
          (q.pullbackSections E₂ W.toOpens m))) :
    SymmetricAlgebra.mapₛₗ lamN
        ((gradedSymmetricAlgebraSectionsEquiv ⟨E₂, inferInstance⟩ W.property).symm (DirectSum.of _ d t)) =
      c • SymmetricAlgebra.mapₛₗ (q.pullbackSections E₂ W.toOpens)
        ((gradedSymmetricAlgebraSectionsEquiv ⟨E₂, inferInstance⟩ W.property).symm (DirectSum.of _ d t)) := by
  let D₂ : QuasicoherentSheaf Y := ⟨E₂, inferInstance⟩
  haveI : ∀ {P : Scheme} (g : P ⟶ Y), SheafOfModules.IsQuasicoherent
      ((Scheme.Modules.pullback g).obj E₂) :=
    fun {P} g => AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback g E₂
  set t₁ := (gradedSymmetricAlgebraSectionsEquiv D₂ W.property).symm (DirectSum.of _ d t)
    with ht₁def
  set ψN := q.pullbackSections E₂ W.toOpens with hψNdef
  set s₂ : Γ(((SheafOfModules.symmetricPower Y.sheaf d).obj E₂), W.toOpens) :=
    (eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D₂ d)).app
      W.toOpens t with hs₂def
  obtain ⟨hle, hEq⟩ := (sectionCharacterEquation_iff a q _ _ _ _ W.toOpens c s₂).mp
    ((symmetricPowerCharacterEquation_iff a q E₂ φ W.toOpens d c s₂).mp
    ((gradedSymmetricCharacterEquation_iff a q D₂ φ W.toOpens d c t).mp ht))
  set x₂ := (Scheme.Modules.symmetricPowerSectionsIso E₂ W.property d).inv s₂ with hx₂def
  have ht1x : x₂.val = t₁ := by
    rw [ht₁def, TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv_symm_of]
    rfl
  have hunit : PresheafOfModules.Hom.app' (R := Y.presheaf)
      (SheafOfModules.symmetricPowerUnit d E₂) (op W.toOpens) x₂ = s₂ :=
    symmetricPowerSections_unit_aux D₂ W.toOpens W.property d s₂
  have hσa : ∀ b : Γ(Y, W.toOpens),
      (P.presheaf.map (homOfLE hle).op).hom
          (((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app
            (op W.toOpens)).hom b) =
        (q.app W.toOpens).hom b := by
    intro b
    have hkey : ∀ {f g : P ⟶ Y} (h : f = g) (b : Γ(Y, W.toOpens)),
        (f.appLE W.toOpens (g ⁻¹ᵁ W.toOpens) (h.symm ▸ le_refl (g ⁻¹ᵁ W.toOpens))).hom b =
          (g.app W.toOpens).hom b := by
      intro f g h b
      subst h
      show (P.presheaf.map
          (homOfLE (Eq.refl f ▸ le_refl (f ⁻¹ᵁ W.toOpens))).op).hom
          ((f.app W.toOpens).hom b) = (f.app W.toOpens).hom b
      rw [show (homOfLE (Eq.refl f ▸ le_refl (f ⁻¹ᵁ W.toOpens))).op =
          𝟙 (op (f ⁻¹ᵁ W.toOpens)) from Subsingleton.elim _ _]
      simp
    have h2 : (P.presheaf.map (homOfLE hle).op).hom
          (((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app
            (op W.toOpens)).hom b) =
        (a.appLE W.toOpens (q ⁻¹ᵁ W.toOpens) hle).hom b := rfl
    rw [h2]
    exact hkey haq b
  have hlam' : ∀ m : Γ(E₂, W.toOpens),
      φ.app (q ⁻¹ᵁ W.toOpens)
        (a.pullbackSectionsLE E₂ W.toOpens (q ⁻¹ᵁ W.toOpens) hle m) = lamN m := by
    intro m
    rw [pullbackSectionsLE_eq_pullbackCongr_inv_eigen a q haq E₂ W.toOpens m]
    exact (hlamN m).symm
  have happ : ∀ {Z : Scheme} {M N K : Z.Modules} {U : Z.Opens} (φ : M ⟶ N) (ψ : N ⟶ K)
      (x : Γ(M, U)), Scheme.Modules.Hom.app (φ ≫ ψ) U x =
        Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U x) := by
    intro Z M N K U φ ψ x
    simp only [Scheme.Modules.Hom.app_apply]
    rfl
  have h2 := congrArg (fun u => (Scheme.Modules.symmetricPowerSectionsIso
    ((Scheme.Modules.pullback q).obj E₂) hWq d).inv u) hEq
  rw [← hunit] at h2
  have h2coe := congrArg Subtype.val h2
  rw [happ ((Scheme.Modules.pullbackSymmetricPowerComparison a d).app E₂)
    ((SheafOfModules.symmetricPower P.sheaf d).map
      φ)
    (a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf d).obj E₂)
      W.toOpens (q ⁻¹ᵁ W.toOpens) hle
      (PresheafOfModules.Hom.app' (R := Y.presheaf)
        (SheafOfModules.symmetricPowerUnit d E₂) (op W.toOpens) x₂))] at h2coe
  rw [symmetricPower_trans_a_aux D₂ W.toOpens a q hle
      φ hWq d x₂,
    symmetricPowerTransA_mapₛₗ D₂ W.toOpens a q hle
      φ lamN hσa hlam' x₂.val] at h2coe
  letI : Module Γ(P, q ⁻¹ᵁ W.toOpens)
      Γ(((SheafOfModules.symmetricPower P.sheaf d).obj
        ((Scheme.Modules.pullback q).obj E₂)), q ⁻¹ᵁ W.toOpens) :=
    AlgebraicGeometry.Scheme.Modules.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensCarrierAbPresheaf
  have hsmulinv : ∀ (c' : Γ(P, q ⁻¹ᵁ W.toOpens))
      (y : Γ(((SheafOfModules.symmetricPower P.sheaf d).obj
        ((Scheme.Modules.pullback q).obj E₂)), q ⁻¹ᵁ W.toOpens)),
      ((Scheme.Modules.symmetricPowerSectionsIso
        ((Scheme.Modules.pullback q).obj E₂) hWq d).inv (c' • y)) =
        c' • ((Scheme.Modules.symmetricPowerSectionsIso
          ((Scheme.Modules.pullback q).obj E₂) hWq d).inv y) :=
    fun c' y => map_smul _ c' y
  rw [hsmulinv, Submodule.coe_smul,
    symmetricPowerTransQ_coe D₂ W.toOpens q hWq d x₂,
    TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply] at h2coe
  have hψq : ((ModuleCat.semilinearMapAddEquiv
        ((TauCeti.SheafOfModules.commRingCatHom q.toRingCatSheafHom).app
          (op W.toOpens)).hom
        (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) E₂.val (op W.toOpens))
        (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
          ((Scheme.Modules.pullback q).obj E₂).val (op (q ⁻¹ᵁ W.toOpens)))).symm
        (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app E₂).val.app
          (op W.toOpens))) = ψN := by
    apply LinearMap.ext
    intro m
    exact (ModuleCat.semilinearMapAddEquiv_symm_apply_apply _ _ _ _ m).trans
      (Scheme.Hom.pullbackSections_apply q E₂ W.toOpens m).symm
  rw [hψq, ht1x] at h2coe
  exact h2coe

end HodgeAtoms
