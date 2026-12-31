module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.Constructions.ProjVeroneseTwistedSections

public section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Pulling back global sections of a sheaf of modules along an isomorphism of schemes is a
bijection. -/
@[blueprint "pullback_global_sections_along_iso_bijective"]
theorem bijective_pullbackSectionsLE_top {X Y : Scheme.{u}} (c : Y ⟶ X) [IsIso c]
    (M : X.Modules) (h : (⊤ : Y.Opens) ≤ c ⁻¹ᵁ ⊤) :
    Function.Bijective (c.pullbackSectionsLE M ⊤ ⊤ h) := by
  have := Stacks.Veronese.isIso_modulesPullbackPushforwardUnit_app c M
  have h1 : Function.Bijective (c.pullbackSections M ⊤) := by
    have heq : ⇑(c.pullbackSections M ⊤) =
        fun s => ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app M).app ⊤ s :=
      funext fun s => Scheme.Hom.pullbackSections_apply c M ⊤ s
    rw [heq]
    exact ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app M).app ⊤)
  have h2 : Function.Bijective
      (((Scheme.Modules.pullback c).obj M).presheaf.map (homOfLE h).op) := by
    have : IsIso (homOfLE h) := ⟨homOfLE le_top, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact ConcreteCategory.bijective_of_isIso _
  have heq2 : ⇑(c.pullbackSectionsLE M ⊤ ⊤ h) =
      ⇑(((Scheme.Modules.pullback c).obj M).presheaf.map (homOfLE h).op) ∘
        ⇑(c.pullbackSections M ⊤) :=
    funext fun s => Scheme.Hom.pullbackSectionsLE_apply c M ⊤ ⊤ h s
  rw [heq2]
  exact h2.comp h1

end HodgeAtoms
