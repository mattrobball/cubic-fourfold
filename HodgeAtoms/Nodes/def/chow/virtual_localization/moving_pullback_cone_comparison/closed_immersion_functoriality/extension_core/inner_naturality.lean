module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.stack_conormal_surjection
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.conormal_presents_generators
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- The equation for a dual section pulls back to a representative of the corresponding
negative conormal class on a finer terminal chart. -/
theorem coneSpecialization_innerNaturality {X F : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom F X} {N : StackFiniteLocallyFreeModule F}
    (ν : StackConormalSurjection f N) (C A : ClosedBaseChangeChart f)
    (sc : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
    (sa : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    (l : C.u ⟶ A.u) (b : schemePointObject C.t ⟶ schemePointObject A.t)
    (h : C.arrow ≫ b = (map f).map l ≫ A.arrow)
    (θ : Γ((N.pullback A.u).dual.obj, ⊤)) (d : Γ(A.immersion.ker.sheaf, ⊤))
    (hd : (ν.map A sa).app ⊤ θ = -(Scheme.Modules.Hom.app A.immersion.conormalObjIsoPullbackKer.inv ⊤
      (A.immersion.pullbackSections A.immersion.ker.sheaf ⊤ d))) :
    ∃ d' : Γ(C.immersion.ker.sheaf, ⊤),
      C.immersion.ker.sheafι.app ⊤ d' = b.base.appTop (A.immersion.ker.sheafι.app ⊤ d) ∧
      (ν.map C sc).app ⊤ ((dualPullbackIsoOfIso l.base _ _ (stackFiniteLocallyFree_trans N l)).hom.app ⊤
        (l.base.pullbackSections (N.pullback A.u).dual.obj ⊤ θ)) =
        -(Scheme.Modules.Hom.app C.immersion.conormalObjIsoPullbackKer.inv ⊤
          (C.immersion.pullbackSections C.immersion.ker.sheaf ⊤ d')) := by
  have sq : IsPullback C.immersion l.base b.base A.immersion :=
    (isPullback_of_terminal_arrows (ν := f) A.arrow A.cartesian C.arrow C.cartesian b l h).flip
  obtain ⟨d', hd', he⟩ := conormalCartesianMap_app_top sq d
  refine ⟨d', hd', ?_⟩
  have eq := ν.naturality C A sc sa l b h.symm sq
  have hv := ConcreteCategory.congr_hom (congrArg (fun m => Scheme.Modules.Hom.app m ⊤) eq)
    (l.base.pullbackSections (N.pullback A.u).dual.obj ⊤ θ)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hv
  refine hv.symm.trans ?_
  erw [Scheme.Hom.pullbackSections_naturality l.base _ ⊤ (ν.map A sa) θ, hd, map_neg, map_neg, he]
end HodgeAtoms.Stack
