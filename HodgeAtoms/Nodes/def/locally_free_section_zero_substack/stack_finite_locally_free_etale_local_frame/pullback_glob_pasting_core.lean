module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSections
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.Basic
import StacksFrontier.AlgebraicGeometry.Topologies.FpqcOverSiteDichotomy
import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.PullbackChartRefine
import StacksFrontier.AlgebraicGeometry.Groupoids.Equivariant.PullbackDescent

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Pasting of pullbacks of global sections along a composite of scheme morphisms, in the
form needed for a frame section: pulling a section of a finite locally free sheaf back
along `π` and then along `u`, through the pullback-composition comparison for `π ≫ ι`,
equals the transport along the inverse comparison for `u ≫ ψ₁` of the pullback along
`π'` and then along `ι`, where `π' = u ≫ π` and `ψ₁`, `ψ₂` are the two composites to the
terminal scheme. -/
@[blueprint "finiteLocallyFree_pullbackGlob_pasting_core"]
theorem finiteLocallyFree_pullbackGlob_pasting_core {T' T D U₀ : Scheme.{u}}
    (u : T' ⟶ T) (π : T ⟶ D) (π' : T' ⟶ D) (ι : D ⟶ U₀)
    (ψ₁ : T ⟶ U₀)
    (hπ' : π' = u ≫ π) (hψ₁ : ψ₁ = π ≫ ι) (hψ : u ≫ ψ₁ = π' ≫ ι)
    (Fx0 : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf U₀)
    (τ0 : ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback ι).obj
      Fx0).obj.presheaf.obj (op ⊤)) :
    (CategoryTheory.ConcreteCategory.hom
      (Stacks.AlgebraicGeometry.pullbackGlobalSections u
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback ψ₁).obj Fx0).obj)
      (((CategoryTheory.eqToHom
          (congrArg (fun f => ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback
              f).obj Fx0).obj) hψ₁.symm)).app ⊤).hom
        ((((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp π ι).hom.app
            Fx0).hom.app ⊤).hom
          (((CategoryTheory.eqToHom
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj π
                ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback ι).obj
                  Fx0)).symm).app ⊤).hom
            (CategoryTheory.ConcreteCategory.hom
              (Stacks.AlgebraicGeometry.pullbackGlobalSections π
                ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback ι).obj
                  Fx0).obj) τ0))))) =
    (((CategoryTheory.eqToHom
        (congrArg (AlgebraicGeometry.Scheme.Modules.pullback u).obj
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj ψ₁
            Fx0).symm)).app ⊤).hom
      ((((AlgebraicGeometry.Scheme.Modules.pullbackComp u ψ₁).inv.app Fx0.obj).app ⊤).hom
        (((CategoryTheory.eqToHom
            (congrArg (fun f => (AlgebraicGeometry.Scheme.Modules.pullback f).obj Fx0.obj)
              hψ.symm)).app ⊤).hom
          (((CategoryTheory.eqToHom
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj (π' ≫ ι)
                Fx0)).app ⊤).hom
            ((((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp π' ι).hom.app
                Fx0).hom.app ⊤).hom
              (((CategoryTheory.eqToHom
                  (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj π'
                    ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback ι).obj
                      Fx0)).symm).app ⊤).hom
                (CategoryTheory.ConcreteCategory.hom
                  (Stacks.AlgebraicGeometry.pullbackGlobalSections π'
                    ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback ι).obj
                      Fx0).obj) τ0))))))) := by
  subst hψ₁
  subst hπ'
  let N := (Scheme.Modules.pullback ι).obj Fx0.obj
  let hι : ((FiniteLocallyFreeSheaf.pullback ι).obj Fx0).obj = N :=
    FiniteLocallyFreeSheaf.pullback_obj_obj ι Fx0
  let τ : Γ(N, ⊤) := ((eqToHom hι).app ⊤).hom τ0
  have hcast : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y)
      (M : Y.Modules) (hE : E.obj = M) (s : Γ(E.obj, ⊤)),
      ((eqToHom (by
          simp only [FiniteLocallyFreeSheaf.pullback_obj_obj, hE] :
          ((FiniteLocallyFreeSheaf.pullback f).obj E).obj = (Scheme.Modules.pullback f).obj M)).app ⊤).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm).app ⊤).hom
          ((Stacks.AlgebraicGeometry.pullbackGlobalSections f E.obj).hom s)) =
      (Stacks.AlgebraicGeometry.pullbackGlobalSections f M).hom (((eqToHom hE).app ⊤).hom s) := by
    intro X Y f E M hE s
    rw [Stacks.AlgebraicGeometry.pullbackGlobalSections_natural f (eqToHom hE) s]
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, eqToHom_trans,
      eqToHom_map]
  have hcoh : (Scheme.Modules.pullback u).map ((Scheme.Modules.pullbackComp π ι).hom.app Fx0.obj) =
      (Scheme.Modules.pullbackComp u π).hom.app N ≫
        (Scheme.Modules.pullbackComp (u ≫ π) ι).hom.app Fx0.obj ≫
        eqToHom (congrArg (fun f => (Scheme.Modules.pullback f).obj Fx0.obj) hψ.symm) ≫
        (Scheme.Modules.pullbackComp u (π ≫ ι)).inv.app Fx0.obj := by
    have hassoc := Stacks.Sites.pullbackComp_assoc_app u π ι Fx0.obj
    have hcongr : (Scheme.Modules.pullbackCongr (Category.assoc u π ι).symm).inv.app Fx0.obj =
        eqToHom (congrArg (fun f => (Scheme.Modules.pullback f).obj Fx0.obj) hψ.symm) := by
      simp [Scheme.Modules.pullbackCongr]
    rw [← hcongr]
    have key : (Scheme.Modules.pullback u).map ((Scheme.Modules.pullbackComp π ι).hom.app Fx0.obj) ≫
        (Scheme.Modules.pullbackComp u (π ≫ ι)).hom.app Fx0.obj ≫
        (Scheme.Modules.pullbackCongr (Category.assoc u π ι).symm).hom.app Fx0.obj ≫
        (Scheme.Modules.pullbackComp (u ≫ π) ι).inv.app Fx0.obj =
        (Scheme.Modules.pullbackComp u π).hom.app N := by
      rw [← hassoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
        CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← Category.assoc, ← Category.assoc]
    exact (Iso.eq_comp_inv ((Scheme.Modules.pullbackComp u (π ≫ ι)).app Fx0.obj)).mpr (by
      rw [← key]
      simp [Category.assoc, Scheme.Modules.pullbackCongr])
  have hcancel : ∀ {X : Scheme.{u}} {M₁ M₂ : X.Modules} (h : M₁ = M₂) (x : Γ(M₂, ⊤)),
      ((eqToHom h).app ⊤).hom (((eqToHom h.symm).app ⊤).hom x) = x := by
    rintro X M₁ _ rfl x
    simp
  simp only [FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, eqToHom_refl, Scheme.Modules.Hom.id_app,
    ConcreteCategory.id_apply]
  rw [hcast π ((FiniteLocallyFreeSheaf.pullback ι).obj Fx0) N hι τ0,
    hcast (u ≫ π) ((FiniteLocallyFreeSheaf.pullback ι).obj Fx0) N hι τ0,
    Stacks.AlgebraicGeometry.pullbackGlobalSections_natural u (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (π ≫ ι) Fx0).symm),
    Stacks.AlgebraicGeometry.pullbackGlobalSections_natural u ((Scheme.Modules.pullbackComp π ι).hom.app Fx0.obj),
    hcancel (FiniteLocallyFreeSheaf.pullback_obj_obj ((u ≫ π) ≫ ι) Fx0)]
  have hcomp_s : (Stacks.AlgebraicGeometry.pullbackGlobalSections (u ≫ π) N).hom τ =
      (((Scheme.Modules.pullbackComp u π).hom.app N).app ⊤).hom
        ((Stacks.AlgebraicGeometry.pullbackGlobalSections u ((Scheme.Modules.pullback π).obj N)).hom
          ((Stacks.AlgebraicGeometry.pullbackGlobalSections π N).hom τ)) := by
    rw [← Stacks.AlgebraicGeometry.pullbackGlobalSections_comp_hom u π N]
    rfl
  rw [hcomp_s, hcoh, eqToHom_map]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rfl

end HodgeAtoms.Stack
