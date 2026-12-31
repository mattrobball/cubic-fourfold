module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory AlgebraicGeometry
open scoped ChangeOfRings

universe u

namespace HodgeAtoms

/-- On global sections, the affine pullback comparison followed by `tilde μ`
and then any map `k` sends the pulled-back section of `b` to `k` applied to
the section of `μ (1 ⊗ b)`. -/
theorem pullbackTildeMapCompAppTop {R S : CommRingCat.{u}} (φ : R ⟶ S)
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
    (μ : (ModuleCat.extendScalars φ.hom).obj M ⟶ N)
    {P : (Spec S).Modules} (k : tilde N ⟶ P) (b : M) :
    (((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).hom.app M ≫
        tilde.map μ ≫ k).app ⊤
      (Scheme.Hom.pullbackSections (Spec.map φ) (tilde M) ⊤
        (tilde.toOpen M ⊤ b))) =
      k.app ⊤ (tilde.toOpen N ⊤ (μ ((1 : S) ⊗ₜ[R, φ.hom] b))) := by
  have htop : ∀ {T : CommRingCat.{u}} (X : ModuleCat.{u} T) (x : X),
      tilde.toTildeΓNatIso.hom.app X x = tilde.toOpen X ⊤ x := by
    intro T X x
    rfl
  have hmain : (((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).hom.app M ≫
        tilde.map μ).app ⊤
      (Scheme.Hom.pullbackSections (Spec.map φ) (tilde M) ⊤
        (tilde.toOpen M ⊤ b))) =
      tilde.toOpen N ⊤ (μ ((1 : S) ⊗ₜ[R, φ.hom] b)) := by
    have hΓ := TauCeti.AlgebraicGeometry.moduleSpecΓFunctor_map_comp_tilde_map φ μ b
    rw [htop M b, htop N (μ ((1 : S) ⊗ₜ[R, φ.hom] b))] at hΓ
    have e1 : Scheme.Hom.pullbackSections (Spec.map φ) (tilde M) ⊤
          (tilde.toOpen M ⊤ b) =
        moduleSpecΓFunctor.map
          ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
            (tilde M)) (tilde.toOpen M ⊤ b) :=
      (Scheme.Hom.pullbackSections_apply (Spec.map φ) (tilde M) ⊤
        (tilde.toOpen M ⊤ b)).trans
        (AlgebraicGeometry.moduleSpecΓFunctor_map_apply _ _).symm
    exact (AlgebraicGeometry.moduleSpecΓFunctor_map_apply _ _).symm.trans
      ((congrArg (fun s => moduleSpecΓFunctor.map
          ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).hom.app M ≫
            tilde.map μ) s) e1).trans hΓ)
  have hassoc : (((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).hom.app M ≫
        tilde.map μ) ≫ k) =
      ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).hom.app M ≫
        tilde.map μ ≫ k) :=
    Category.assoc _ _ _
  exact (congrArg (fun f => f.app ⊤
      (Scheme.Hom.pullbackSections (Spec.map φ) (tilde M) ⊤
        (tilde.toOpen M ⊤ b))) hassoc.symm).trans
    (congrArg (fun s => k.app ⊤ s) hmain)

end HodgeAtoms
