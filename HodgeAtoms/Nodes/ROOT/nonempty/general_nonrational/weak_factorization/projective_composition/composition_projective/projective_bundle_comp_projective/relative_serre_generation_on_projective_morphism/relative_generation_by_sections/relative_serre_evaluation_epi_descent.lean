module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import Oka.Algebra.Category.ModuleCat.Sheaf.Free
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- Finite local generating families over a finite affine cover of the base make the
pullback-pushforward adjunction counit an epimorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.relative_generation_by_sections.relative_serre_evaluation_epi_descent"]
theorem relativeSerreEvaluationEpiDescent
    (S Y : Scheme.{u}) (g : Y ⟶ S)
    (F : Y.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (r : ℕ) (U : Fin r → S.Opens)
    (hU : TopologicalSpace.IsOpenCover U)
    (hAffine : ∀ i : Fin r, AlgebraicGeometry.IsAffineOpen (U i))
    (hGenerators : ∀ i : Fin r,
      ∃ G : ((Scheme.Modules.restrictFunctor
        (Scheme.Opens.ι (g ⁻¹ᵁ U i))).obj F).GeneratingSections,
        G.IsFiniteType) :
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction g).counit.app F) := by
  classical
  have _ := hAffine
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  let ε : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward g).obj F) ⟶ F :=
    adj.counit.app F
  let V : Fin r → Y.Opens := fun i => g ⁻¹ᵁ U i
  have hV : TopologicalSpace.IsOpenCover V := by
    unfold TopologicalSpace.IsOpenCover
    simpa [V] using g.iSup_preimage_eq_top (show iSup U = ⊤ from hU)
  let Fcov : (i : Fin r) → Y.Modules ⥤ (V i).toScheme.Modules :=
    fun i => Scheme.Modules.pullback (V i).ι
  have hJoint : JointlyReflectIsomorphisms Fcov :=
    ⟨fun φ _ => (Scheme.Modules.isIso_iff_of_isOpenCover hV φ).mpr fun i => inferInstance⟩
  have hEpiRefl : JointlyReflectEpimorphisms Fcov := hJoint.jointlyReflectEpimorphisms
  refine (hEpiRefl.epi_iff ε).mpr fun i => ?_
  let ι := (V i).ι
  let ρ := Scheme.Modules.restrictFunctor ι
  obtain ⟨G, _⟩ := hGenerators i
  let Dom := (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward g).obj F)
  let M : (V i).toScheme.Modules := ρ.obj F
  let D : (V i).toScheme.Modules := ρ.obj Dom
  let εi : D ⟶ M := ρ.map ε
  have hres : Epi εi := by
    let hT : CategoryTheory.Limits.IsTerminal (⊤ : (V i).toScheme.Opens) :=
      CategoryTheory.Limits.isTerminalTop
    have hIm : ι ''ᵁ ⊤ = g ⁻¹ᵁ U i := (V i).ι_image_top
    have hnat' :
        ε.app (ι ''ᵁ ⊤) ≫ eqToHom (congrArg (fun W : Y.Opens => Γ(F, W)) hIm) =
          eqToHom (congrArg (fun W : Y.Opens => Γ(Dom, W)) hIm) ≫
            ε.app (g ⁻¹ᵁ U i) := by
      revert hIm
      generalize ι ''ᵁ ⊤ = I
      intro hIm
      subst hIm
      simp [eqToHom_refl]
    let σ : G.I → D.sections := fun k =>
      SheafOfModules.sectionOfTerminal hT D <|
        eqToHom (congrArg (fun W : Y.Opens => Γ(Dom, W)) hIm.symm)
          ((adj.unit.app ((Scheme.Modules.pushforward g).obj F)).app (U i)
            (eqToHom (congrArg (fun W : Y.Opens => Γ(F, W)) hIm) ((G.s k).eval (Opposite.op ⊤))))
    have hmap : ∀ k, SheafOfModules.sectionsMap εi (σ k) = G.s k := by
      intro k
      let elem :=
        eqToHom (congrArg (fun W : Y.Opens => Γ(Dom, W)) hIm.symm)
          ((adj.unit.app ((Scheme.Modules.pushforward g).obj F)).app (U i)
            (eqToHom (congrArg (fun W : Y.Opens => Γ(F, W)) hIm) ((G.s k).eval (Opposite.op ⊤))))
      have hσ : σ k = SheafOfModules.sectionOfTerminal hT D elem := rfl
      have hsm := SheafOfModules.sectionsMap_sectionOfTerminal hT εi elem
      rw [hσ, hsm]
      have heval := SheafOfModules.sectionOfTerminal_eval hT M (G.s k)
      rw [← heval]
      refine congrArg (SheafOfModules.sectionOfTerminal hT M) ?_
      let eF := eqToHom (congrArg (fun W : Y.Opens => Γ(F, W)) hIm)
      let eD := eqToHom (congrArg (fun W : Y.Opens => Γ(Dom, W)) hIm.symm)
      let eDfwd := eqToHom (congrArg (fun W : Y.Opens => Γ(Dom, W)) hIm)
      let u := (adj.unit.app ((Scheme.Modules.pushforward g).obj F)).app (U i)
      let a := (G.s k).eval (Opposite.op ⊤)
      have hcanF (x : Γ(F, ι ''ᵁ ⊤)) :
          eqToHom (congrArg (fun W : Y.Opens => Γ(F, W)) hIm.symm) (eF x) = x := by
        have hcomp : eF ≫ eqToHom (congrArg (fun W : Y.Opens => Γ(F, W)) hIm.symm) = 𝟙 _ := by
          rw [eqToHom_trans, eqToHom_refl]
        have happly := congr_arg (fun f : Γ(F, ι ''ᵁ ⊤) ⟶ Γ(F, ι ''ᵁ ⊤) => f x) hcomp
        rw [CategoryTheory.comp_apply] at happly
        rw [CategoryTheory.id_apply] at happly
        exact happly
      have hcanD (x : Γ(Dom, g ⁻¹ᵁ U i)) : eDfwd (eD x) = x := by
        have hcomp : eD ≫ eDfwd = 𝟙 _ := by
          rw [eqToHom_trans, eqToHom_refl]
        have happly := congr_arg
          (fun f : Γ(Dom, g ⁻¹ᵁ U i) ⟶ Γ(Dom, g ⁻¹ᵁ U i) => f x) hcomp
        rw [CategoryTheory.comp_apply] at happly
        rw [CategoryTheory.id_apply] at happly
        exact happly
      have hsec := congrArg (fun φ => Scheme.Modules.Hom.app φ (U i))
        (adj.right_triangle_components F)
      simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
        Scheme.Modules.pushforward_map_app] at hsec
      have hsecx (x : Γ((Scheme.Modules.pushforward g).obj F, U i)) :
          (adj.counit.app F).app (g ⁻¹ᵁ U i) (u x) = x := by
        have happly := congr_arg
          (fun f : Γ((Scheme.Modules.pushforward g).obj F, U i) ⟶
            Γ((Scheme.Modules.pushforward g).obj F, U i) => f x) hsec
        exact (CategoryTheory.comp_apply u ((adj.counit.app F).app (g ⁻¹ᵁ U i)) x).symm.trans
          (happly.trans (CategoryTheory.id_apply x))
      have hpush : eF (ε.app (ι ''ᵁ ⊤) (eD (u (eF a)))) = eF a := by
        have hnatx := congr_arg
          (fun f : Γ(Dom, ι ''ᵁ ⊤) ⟶ Γ(F, g ⁻¹ᵁ U i) => f (eD (u (eF a)))) hnat'
        have hL := CategoryTheory.comp_apply (ε.app (ι ''ᵁ ⊤)) eF (eD (u (eF a)))
        have hR := CategoryTheory.comp_apply eDfwd (ε.app (g ⁻¹ᵁ U i)) (eD (u (eF a)))
        have hstep := (hL.symm.trans hnatx).trans hR
        have hstep1 : eDfwd (eD (u (eF a))) = u (eF a) := hcanD (u (eF a))
        have hstep2 : ε.app (g ⁻¹ᵁ U i) (u (eF a)) = eF a := hsecx (eF a)
        exact hstep.trans ((congrArg (ε.app (g ⁻¹ᵁ U i)) hstep1).trans hstep2)
      have happ2 : ε.app (ι ''ᵁ ⊤) (eD (u (eF a))) = a :=
        (hcanF _).symm.trans
          ((congr_arg (fun y => eqToHom (congrArg (fun W : Y.Opens => Γ(F, W)) hIm.symm) y)
            hpush).trans (hcanF a))
      have happ : εi.val.app (Opposite.op ⊤) elem = ε.app (ι ''ᵁ ⊤) (eD (u (eF a))) := by
        have helem : elem = eD (u (eF a)) := rfl
        rw [helem]
        rfl
      exact happ.trans (happ2.trans rfl)
    have hfac : (SheafOfModules.freeHomEquiv D).symm σ ≫ εi =
        (SheafOfModules.freeHomEquiv M).symm (fun k => SheafOfModules.sectionsMap εi (σ k)) :=
      SheafOfModules.freeHomEquiv_symm_comp σ εi
    have : Epi ((SheafOfModules.freeHomEquiv D).symm σ ≫ εi) := by
      rw [hfac]
      have hss : (fun k => SheafOfModules.sectionsMap εi (σ k)) = G.s :=
        funext hmap
      rw [hss]
      exact G.epi
    exact epi_of_epi ((SheafOfModules.freeHomEquiv D).symm σ) εi
  have hnat :
      (Scheme.Modules.restrictFunctor ι).map ε ≫
        (Scheme.Modules.restrictFunctorIsoPullback ι).hom.app F =
      (Scheme.Modules.restrictFunctorIsoPullback ι).hom.app Dom ≫
        (Scheme.Modules.pullback ι).map ε :=
    (Scheme.Modules.restrictFunctorIsoPullback ι).hom.naturality ε
  have : Epi ((Scheme.Modules.restrictFunctorIsoPullback ι).hom.app Dom ≫
      (Scheme.Modules.pullback ι).map ε) := by
    rw [← hnat]
    exact epi_comp εi ((Scheme.Modules.restrictFunctorIsoPullback ι).hom.app F)
  exact epi_of_epi ((Scheme.Modules.restrictFunctorIsoPullback ι).hom.app Dom)
    ((Scheme.Modules.pullback ι).map ε)

end HodgeAtoms
