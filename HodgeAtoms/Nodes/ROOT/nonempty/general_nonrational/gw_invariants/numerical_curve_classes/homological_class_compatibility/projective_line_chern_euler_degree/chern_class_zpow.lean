module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- If the class of `A` in the Picard group is the `n`-th power of the class of `B`, then
`c₁(A) = n • c₁(B)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_zpow"]
theorem algebraicLineBundleFirstChernClass_of_mk_eq_zpow
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (A B : InvertibleSheaf Y.left) (n : ℤ)
    (h : LineBundleClass.mk A = LineBundleClass.mk B ^ n) :
    algebraicLineBundleFirstChernClass Y d A = n • algebraicLineBundleFirstChernClass Y d B := by
  let c : LineBundleClass Y.left → Multiplicative
      (AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2) :=
    LineBundleClass.lift (fun L => Multiplicative.ofAdd (algebraicLineBundleFirstChernClass Y d L))
      (fun L K hLK => congrArg Multiplicative.ofAdd
        (algebraicLineBundleFirstChernClass_of_iso Y d hLK))
  have hc : ∀ L, c (LineBundleClass.mk L) =
      Multiplicative.ofAdd (algebraicLineBundleFirstChernClass Y d L) := fun L =>
    LineBundleClass.lift_mk L
  let φ : LineBundleClass Y.left →* Multiplicative
      (AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2) :=
    MonoidHom.mk' c (by
      intro a b
      obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
      obtain ⟨K, rfl⟩ := LineBundleClass.mk_surjective b
      rw [← LineBundleClass.mk_tensorProduct, hc, hc, hc,
        algebraicLineBundleFirstChernClass_tensor]
      rfl)
  have := congrArg φ h
  rw [map_zpow] at this
  change c _ = c _ ^ n at this
  rw [hc, hc] at this
  exact Multiplicative.ofAdd.injective (by simpa [ofAdd_zsmul] using this)

end HodgeAtoms

end
