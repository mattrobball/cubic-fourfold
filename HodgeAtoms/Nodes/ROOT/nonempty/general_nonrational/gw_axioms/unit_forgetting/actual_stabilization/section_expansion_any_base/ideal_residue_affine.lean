module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
import StacksFrontier.AlgebraicGeometry.InternalHomCoherent.AffineSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.affine_cokernel_sections

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits

/-- An affine calculation of the quotient of the dual ideal by its canonical
section identifies the sheaf cokernel with the structure sheaf of the closed locus. -/
theorem idealResidue_iso_of_affine {X : Scheme.{u}} [IsAffine X] (I : X.IdealSheafData)
    [I.sheaf.IsFinitePresentation]
    (h : let R := Γ(X, ⊤)
         let J := I.sections ⊤
         Nonempty (((J →ₗ[R] R) ⧸ Submodule.span R {J.subtype}) ≃ₗ[R] R ⧸ J)) :
    Nonempty (cokernel (C := X.Modules) (idealDualSection I) ≅
      cokernel (C := X.Modules) I.sheafι) := by
  let M := cokernel (C := X.Modules) (idealDualSection I)
  let N := cokernel (C := X.Modules) I.sheafι
  obtain ⟨a, _, _, ha, _⟩ := expansionSheafSections_affine I I
  obtain ⟨c, _⟩ := affineCokernelSections (idealDualSection I) a
  rw [ha] at c
  obtain ⟨l⟩ := h
  let r : Γ(I.sheaf, ⊤) →ₗ[Γ(X, ⊤)] Γ(X, ⊤) :=
    ((Scheme.Modules.sectionsFunctor (X := X) ⊤).map I.sheafι).hom
  have hr : LinearMap.range r = (I.sections ⊤ : Submodule Γ(X, ⊤) Γ(X, ⊤)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact I.sheafι_app_mem ⊤ y
    · intro hx
      exact ⟨I.sectionMk x hx, I.sheafι_app_sectionMk x hx⟩
  let k := Scheme.Modules.sectionsCokernelEquiv (X := X) I.sheafι (isAffineOpen_top X)
  let e : Γ(M, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(N, ⊤) :=
    ((c.symm.trans l).trans (Submodule.quotEquivOfEq _ _ hr.symm)).trans k.symm
  obtain ⟨f, hf⟩ := (Stacks.Algebraization.sectionsTop_bijective M N).surjective e.toLinearMap
  have : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel (X := X) I.sheafι
  have hi : IsIso f := by
    apply Scheme.Modules.isIso_of_bijective_sectionsFunctor_map_top
    have hh : (show Γ(M, ⊤) →ₗ[Γ(X, ⊤)] Γ(N, ⊤) from
        (f.val.app (Opposite.op ⊤)).hom) = e.toLinearMap := hf
    exact (congrArg (fun t : Γ(M, ⊤) →ₗ[Γ(X, ⊤)] Γ(N, ⊤) => Function.Bijective t)
      hh).mpr e.bijective
  exact ⟨asIso f⟩

end HodgeAtoms.Stack
