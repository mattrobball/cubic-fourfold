module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_family_over_test

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_compare
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Scheme.Modules
open scoped Bicategory Pseudofunctor.StrongTrans MonObj MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

attribute [local irreducible] stackActionQuotientSlicePresentation

theorem contactFrame_through_chi {Q QZ : StackInGroupoids.{0}}
    (R₀ : Q.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice (T).X (Over.mk (𝟙 S))).CoGrothendieck)
    (χ₀ : R₀ ⋙ totalProj _ ≅ Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor)
    (R : QZ.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice (T).X (Over.mk (𝟙 S))).CoGrothendieck)
    (χ : R ⋙ totalProj _ ≅ Pseudofunctor.CoGrothendieck.forget QZ.toSchPseudofunctor)
    (ψ : StackInGroupoids.Hom Q QZ) :
    let F := Pseudofunctor.CoGrothendieck.map ψ
    ∀ (i : F ⋙ R ≅ R₀)
      (_ : ∀ w, ∃ h, χ₀.hom.app w = eqToHom h)
      (_ : ∀ w, ∃ h, χ.hom.app w = eqToHom h)
      (k : ∀ w, (R.obj (F.obj w)) ⟶ R₀.obj w)
      (_ : ∀ w, i.hom.app w = k w)
      (_ : ∀ w, ∃ h, (k w).base = eqToHom h),
      ∀ w, χ.inv.app (F.obj w) ≫ (i.hom.app w).base.left = χ₀.inv.app w := by
  intro F i h₀ h₁ k hi hk w
  obtain ⟨_,ea⟩ := h₁ (F.obj w)
  obtain ⟨_,eb⟩ := h₀ w
  obtain ⟨_,ek⟩ := hk w
  have h : (i.hom.app w).base = (k w).base := by rw [hi w]
  exact contactFrame_underlying (χ.app (F.obj w)) (χ₀.app w) (i.hom.app w).base ea eb (h.trans ek)

end HodgeAtoms
