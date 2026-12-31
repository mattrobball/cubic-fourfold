module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.ideal_sections

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For global sections, a map from the pullback of a kernel sheaf which agrees with the
pullback of functions on the inclusion has a preimage whose image under the inclusion is the
pulled-back function, and whose value under the regrouped comparison map on the pullback of the
section is the pullback of the preimage. -/
theorem chartKernelPullback_top {T V₁ V₂ : Scheme.{u}} {i₁ : T ⟶ V₁} {i₂ : T ⟶ V₂}
    {b : V₁ ⟶ V₂} (h : i₁ ≫ b = i₂)
    (k : (Scheme.Modules.pullback b).obj i₂.ker.sheaf ⟶ i₁.ker.sheaf)
    (hk : k ≫ i₁.ker.sheafι = i₂.ker.pullbackSheafHom b ≫ (i₂.ker.comap b).sheafι)
    (s : Γ(i₂.ker.sheaf, ⊤)) :
    ∃ s' : Γ(i₁.ker.sheaf, ⊤),
      i₁.ker.sheafι.app ⊤ s' = b.appTop (i₂.ker.sheafι.app ⊤ s) ∧
        ((Scheme.Modules.pullbackCongr h.symm).hom.app i₂.ker.sheaf ≫
          (Scheme.Modules.pullbackComp i₁ b).inv.app i₂.ker.sheaf ≫
          (Scheme.Modules.pullback i₁).map k).app ⊤
            (i₂.pullbackSections i₂.ker.sheaf ⊤ s) =
          i₁.pullbackSections i₁.ker.sheaf ⊤ s' := by
  refine ⟨k.app ⊤ (b.pullbackSections i₂.ker.sheaf ⊤ s), ?_, ?_⟩
  · have hcomp := congrArg
      (fun m => Scheme.Modules.Hom.app m ⊤ (b.pullbackSections i₂.ker.sheaf ⊤ s)) hk
    exact hcomp.trans (sheafι_pullbackSheafHom_app_pullbackSections b i₂.ker ⊤ s)
  · have h1 := AlgebraicGeometry.Scheme.Hom.pullbackSections_comp_of_eq (g := b)
      (M := i₂.ker.sheaf) (f := i₁) h s
    have h2 := AlgebraicGeometry.Scheme.Hom.pullbackSections_naturality i₁
      ((Scheme.Modules.pullback b).obj i₂.ker.sheaf) ⊤ k
      (b.pullbackSections i₂.ker.sheaf ⊤ s)
    have hexpand : ((Scheme.Modules.pullbackCongr h.symm).hom.app i₂.ker.sheaf ≫
          (Scheme.Modules.pullbackComp i₁ b).inv.app i₂.ker.sheaf ≫
          (Scheme.Modules.pullback i₁).map k).app ⊤ (i₂.pullbackSections i₂.ker.sheaf ⊤ s) =
        ((Scheme.Modules.pullback i₁).map k).app ⊤
          (((Scheme.Modules.pullbackComp i₁ b).inv.app i₂.ker.sheaf).app ⊤
            (((Scheme.Modules.pullbackCongr h).inv.app i₂.ker.sheaf).app ⊤
              (i₂.pullbackSections i₂.ker.sheaf ⊤ s))) :=
      rfl
    exact hexpand.trans
      ((congrArg (fun y => ((Scheme.Modules.pullback i₁).map k).app ⊤ y) h1).trans h2)

end HodgeAtoms.Stack

