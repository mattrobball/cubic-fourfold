module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_zero
import StacksFrontier.AlgebraicGeometry.Chow.GysinCartierIntersection.FinsumIntersections
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence
import TauCeti.Algebra.Module.LinearMap.End

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "Zp[" A ", " f ", " g "]" =>
  Stacks.Chow.pullbackZeroScheme f (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

/-- The zero scheme of a function `g` on `A`. -/
local notation "Zs[" A ", " g "]" =>
  Stacks.Divisors.zeroScheme A (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

/-- The ideal of a pulled-back zero scheme is generated at each point
by the germ of the pulled-back function. -/
theorem regularSpecialization_strictKernel {X A : Scheme.{0}} [IsLocallyNoetherian X]
    (f : X ⟶ A) (g : A.presheaf.obj (op ⊤)) :
    ∀ z : Zp[A, f, g].subscheme,
      RingHom.ker (Zp[A, f, g].subschemeι.stalkMap z).hom =
        Ideal.span {X.presheaf.germ ⊤ (Zp[A, f, g].subschemeι z) trivial (f.appTop g)} := by
  have hZ : Zp[A, f, g] = Zs[X, f.appTop g] :=
    Stacks.AlgebraicGeometry.zeroScheme_eq_of_iso
      (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso f)
      (Stacks.AlgebraicGeometry.SectionsEqualizer.pullbackUnitIso_unit f g)
  rw [hZ]
  let L := Stacks.AlgebraicGeometry.Scheme.unitModule X
  let σ := Stacks.PresheafOfModules.sectionOfTop L.val (f.appTop g)
  have hev : σ.eval (op ⊤) = f.appTop g :=
    Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  rw [← hev]
  intro z
  let x := Zs[X, σ.eval (op ⊤)].subschemeι z
  obtain ⟨U, e, -, hx, -⟩ := Stacks.Chow.exists_affine_frame_subset X L x ⊤ trivial
  refine (Stacks.Chow.ker_zeroScheme_stalkMap_of_frame X L σ U e z hx).trans ?_
  let E : Γ(X, U.val) ≃ₗ[Γ(X, U.val)] Γ(X, U.val) := Stacks.Divisors.frameSections X L e
  let t := X.presheaf.map (homOfLE (show U.val ≤ ⊤ from le_top)).op (σ.eval (op ⊤))
  let r := (X.presheaf.germ U.val x hx).hom
  have ht : E t = t * E 1 := by
    simpa only [smul_eq_mul, mul_one] using E.map_smul t 1
  have hr : r t = X.presheaf.germ ⊤ x trivial (σ.eval (op ⊤)) :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  change Ideal.span {r (E t)} = _
  rw [ht, map_mul, Ideal.span_singleton_mul_right_unit (E.isUnit_apply_one.map r), hr]

end HodgeAtoms.Stack
