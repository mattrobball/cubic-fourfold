module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_conormal
import all HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_conormal
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

theorem BundleVerticalConormal.apply {W : StackInGroupoids.{u}} {hW : IsDeligneMumford W}
    {r : ℕ} {Q : StackFiniteLocallyFreeModule W}
    {D : AlgebraicVectorBundleTotalSpaceZeroSection W hW r Q}
    {ξ : StackConormalSurjection D.zero Q} (h : BundleVerticalConormal D ξ) :
  ∀ (A : ClosedBaseChangeChart D.zero) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
    let y := schemePointObject A.t
    let x := (map D.proj).obj y
    let e₀ : map D.zero ⋙ map D.proj = 𝟭 _ :=
      (Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
        ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))
    let m : A.u ⟶ x := eqToHom (Functor.congr_obj e₀ A.u).symm ≫ (map D.proj).map A.arrow
    let V := Q.pullback x
    let s : Γ(V.obj, ⊤) := ((Scheme.Modules.pullbackId x.base).hom.app V.obj).app ⊤
      ((Q.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) (D.universal.1 (op y)))
    ∀ θ : Γ(V.dual.obj, ⊤),
      let l : V.obj ⟶ 𝟙_ x.base.Modules := (ρ_ V.obj).inv ≫
        MonoidalClosed.uncurry (A := V.obj) (X := 𝟙_ x.base.Modules)
          (Y := 𝟙_ x.base.Modules) ((Scheme.Modules.unitHomEquivTop V.dual.obj).symm θ)
      let e := dualPullbackIsoOfIso m.base V (Q.pullback A.u) (stackFiniteLocallyFree_trans Q m)
      ∃ σ : Γ(A.immersion.ker.sheaf, ⊤),
        A.immersion.ker.sheafι.app ⊤ σ = l.app ⊤ s ∧
        (ξ.map A hA).app ⊤ (e.hom.app ⊤ (Scheme.Hom.pullbackSections m.base V.dual.obj ⊤ θ)) =
          Scheme.Modules.Hom.app A.immersion.conormalObjIsoPullbackKer.inv ⊤
            (Scheme.Hom.pullbackSections A.immersion A.immersion.ker.sheaf ⊤ σ)
  := h
end HodgeAtoms.Stack
