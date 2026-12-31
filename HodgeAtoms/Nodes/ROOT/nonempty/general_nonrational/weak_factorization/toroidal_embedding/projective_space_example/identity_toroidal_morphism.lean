module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.nonsingular
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism

@[expose] public section

open AlgebraicGeometry CategoryTheory

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.projective_space_example.identity_toroidal_morphism.identity_toric_morphism"]
theorem HodgeAtoms.identity_toric_morphism
    (X : HodgeAtoms.ToricVariety) :
    HodgeAtoms.IsToricMorphism (𝟙 X.X) := by
  refine ⟨𝟙 _, ?_, ?_⟩
  · simp [Grp.forget, Grp.forget₂Mon]
    exact (Category.id_comp X.embedding).symm
  · simp [Grp.forget, Grp.forget₂Mon]
    let T := (Grp.forget (Over (Spec (CommRingCat.of ℂ)))).obj
      (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank))
    change MonoidalCategoryStruct.tensorHom (𝟙 T) (𝟙 X.X) ≫ X.action.smul =
      X.action.smul
    rw [MonoidalCategory.id_tensorHom_id]
    exact Category.id_comp X.action.smul

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.projective_space_example.identity_toroidal_morphism"]
theorem HodgeAtoms.projective_space_example_identity_toroidal_morphism
    {W : Over (Spec (CommRingCat.of ℂ))}
    [IsIntegral W.left] [IsSeparated W.hom]
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    (U : W.left.Opens)
    (hU : HodgeAtoms.IsNonsingularToroidalEmbedding W U) :
    HodgeAtoms.IsToroidalMorphism U U (𝟙 W) := by
  dsimp only [HodgeAtoms.IsToroidalMorphism]
  refine ⟨hU.1, hU.1, ?_, ?_⟩
  · change IsProper (𝟙 W.left)
    infer_instance
  · refine ⟨Scheme.PartialIso.refl W.left, ?_, ?_, ?_⟩
    · simp [Scheme.PartialIso.IsOver, Scheme.PartialIso.refl]
    · change (Scheme.PartialMap.id W.left).toRationalMap =
        (Scheme.PartialIso.refl W.left).toPartialMap.toRationalMap
      congr 1
    · intro q hq p hp hmap
      have hpq : p = q := by simpa using hmap
      subst p
      obtain ⟨c⟩ := hU.1 q hq
      refine ⟨⟨c.chart, c.torus_preimage⟩, ⟨c.chart, c.torus_preimage⟩,
        𝟙 c.chart.X.X, 𝟙 c.chart.V.toScheme, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · exact HodgeAtoms.identity_toric_morphism c.chart.X.toComplex
      · simp
      · exact IsPullback.id_vert c.chart.eta
