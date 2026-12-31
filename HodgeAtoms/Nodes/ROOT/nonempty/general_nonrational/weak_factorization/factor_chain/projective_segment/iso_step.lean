module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.step
public import TauCeti.AlgebraicGeometry.Birational.PartialIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.step.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- An isomorphism of complete nonsingular varieties over `ℂ` that carries the marked open of a
stage onto an open `M` is a factor step (of isomorphism type) from that stage to the new stage
with marked open `M` and map from the base continued by the isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.iso_step"]
theorem isFactorStep_ofIso {X : Over 𝐒} (s : FactorStage 𝐒 X) (t : Over 𝐒)
    [IsIntegral t.left] [IsProper t.hom] [Smooth t.hom]
    (e : s.obj.left ≅ t.left) (he : e.hom ≫ t.hom = s.obj.hom) (M : t.left.Opens)
    (hM : e.hom ⁻¹ᵁ M = s.marked) :
    IsFactorStep s ⟨t, inferInstance, inferInstance, inferInstance, M,
      s.fromBase.trans (Scheme.PartialIso.ofIso e)⟩ (Scheme.PartialIso.ofIso e) := by
  have hArrow : (Scheme.PartialIso.ofIso e).iso.hom ≫ (Scheme.PartialIso.ofIso e).target.ι =
      (Scheme.PartialIso.ofIso e).source.ι ≫ e.hom := by
    change (s.obj.left.topIso ≪≫ e ≪≫ t.left.topIso.symm).hom ≫ (⊤ : t.left.Opens).ι =
      (⊤ : s.obj.left.Opens).ι ≫ e.hom
    simp
  have hArrow' : (Scheme.PartialIso.ofIso e).iso.inv ≫ (Scheme.PartialIso.ofIso e).source.ι ≫
      e.hom = (Scheme.PartialIso.ofIso e).target.ι := by
    rw [← hArrow, Iso.inv_hom_id_assoc]
  rw [IsFactorStep.iff_conditions]
  refine ⟨?_, le_top, le_top, ?_, rfl, Or.inl ⟨e, partialIso_ofIso_toRationalMap e, he⟩⟩
  · show (Scheme.PartialIso.ofIso e).iso.hom ≫ (Scheme.PartialIso.ofIso e).target.ι ≫ t.hom =
      (Scheme.PartialIso.ofIso e).source.ι ≫ s.obj.hom
    rw [← he, ← Category.assoc, hArrow, Category.assoc]
  · rw [← hM]
    calc (Scheme.PartialIso.ofIso e).iso.hom ''ᵁ
          ((Scheme.PartialIso.ofIso e).source.ι ⁻¹ᵁ e.hom ⁻¹ᵁ M)
        = (Scheme.PartialIso.ofIso e).iso.inv ⁻¹ᵁ
            ((Scheme.PartialIso.ofIso e).source.ι ⁻¹ᵁ e.hom ⁻¹ᵁ M) :=
          Scheme.Hom.inv_image (Scheme.PartialIso.ofIso e).iso.symm _
      _ = ((Scheme.PartialIso.ofIso e).iso.inv ≫ (Scheme.PartialIso.ofIso e).source.ι ≫
            e.hom) ⁻¹ᵁ M := by
          rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
      _ = (Scheme.PartialIso.ofIso e).target.ι ⁻¹ᵁ M := by rw [hArrow']

end HodgeAtoms
