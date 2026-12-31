module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.conormal_sheaf_ideal_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.exceptional_bundle_comparison
public import Hironaka.Scheme.BlowUp.Defs
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Let `X` be a smooth connected projective complex variety, and let `I` be the ideal sheaf of
its smooth connected closed subvariety `Z = I.subscheme`, of actual integer codimension `r ≥ 2`.
The genuine exceptional divisor of the Hironaka blow-up of `X` along `I` is isomorphic over `Z` to
the projective bundle of the actual normal bundle `N_{Z/X}`. Here the normal bundle is represented
by the dual of `Scheme.Hom.conormal I.subschemeι`; the right-hand side is Hironaka's
`Proj_Z Sym (Scheme.Hom.conormal I.subschemeι).obj`, namely `P(N_{Z/X}) = Proj_Z Sym(N_{Z/X}^∨)`.
The displayed equality makes the isomorphism lie over the canonical map from the exceptional
subscheme to `Z`, induced by the blow-up base change. This theorem is statement-only. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle"]
theorem HodgeAtoms.exceptional_divisor_bundle
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (fX : X ⟶ Spec (.of ℂ))
    (fZ : I.subscheme ⟶ Spec (.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    ∃ hC : (Scheme.Hom.conormal I.subschemeι).obj.IsQuasicoherent,
      ∃ e : I.exceptionalDivisor.subscheme ≅
          @Scheme.Modules.projectiveBundle I.subscheme
            (Scheme.Hom.conormal I.subschemeι).obj hC,
        e.hom ≫
            @Scheme.Modules.projectiveBundleπ I.subscheme
              (Scheme.Hom.conormal I.subschemeι).obj hC =
          (I.comapIso I.blowUpπ).hom ≫
            pullback.snd I.blowUpπ I.subschemeι := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian fX
  obtain ⟨σ, -⟩ := I.isFinitePresentation_toModules.exists_quasicoherentData
  have : I.toModules.IsQuasicoherent := σ.isQuasicoherent
  have hcmp := HodgeAtoms.smooth_center_normal_cone X I.subscheme I.subschemeι r fX fZ hcompat
    hr hcodim
  rw [Scheme.IdealSheafData.ker_subschemeι] at hcmp
  have hiso := HodgeAtoms.exceptional_bundle_comparison I hcmp
  obtain ⟨φ⟩ := HodgeAtoms.conormal_sheaf_ideal_pullback I
  obtain ⟨hC, e₁, he₁⟩ :=
    HodgeAtoms.projective_bundle_base_change I.subschemeι I.toModules _ φ
  let e₂ : pullback I.blowUpπ I.subschemeι ≅ pullback I.toModules.projectiveBundleπ I.subschemeι :=
    @asIso _ _ _ _ _ hiso
  have h₂ : e₂.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
    simp only [e₂, asIso_hom, pullback.lift_snd, Category.comp_id]
  have h₁ : e₁.inv ≫ @Scheme.Modules.projectiveBundleπ I.subscheme
      (Scheme.Hom.conormal I.subschemeι).obj hC = pullback.snd _ _ := by
    rw [← he₁, Iso.inv_hom_id_assoc]
  refine ⟨hC, (I.comapIso I.blowUpπ) ≪≫ e₂ ≪≫ e₁.symm, ?_⟩
  calc _ = (I.comapIso I.blowUpπ).hom ≫ e₂.hom ≫ e₁.inv ≫
          @Scheme.Modules.projectiveBundleπ I.subscheme
            (Scheme.Hom.conormal I.subschemeι).obj hC := rfl
    _ = _ := by rw [h₁, h₂]

end

