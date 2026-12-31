module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# Restriction of sheaves of modules to a slice site and the underlying abelian sheaves
-/

public section

set_option autoImplicit false

open CategoryTheory

namespace HodgeAtoms

universe w v u

/-- The sheaf of abelian groups underlying the restriction of a sheaf of modules to a slice site is
the restriction of the underlying sheaf, naturally, by identity maps. -/
theorem exists_overFunctor_toSheaf_iso {D : Type u} [Category.{v} D] {K : GrothendieckTopology D}
    (O : Sheaf K RingCat.{w}) (V : D) :
    ∃ σ : SheafOfModules.overFunctor.{w} O V ⋙ SheafOfModules.toSheaf.{w} (O.over V) ≅
        SheafOfModules.toSheaf.{w} O ⋙ K.overPullback AddCommGrpCat.{w} V,
      ∀ M, σ.hom.app M = 𝟙 _ :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by cat_disch), fun _ => rfl⟩

end HodgeAtoms
