module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.toric_refinement_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toric_modification
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- A morphism between complex toric varieties which commutes with the torus embeddings along a
monoid homomorphism of split tori is a toric morphism: the equivariance follows by comparing the
two composites on the dense torus inside the source product. -/
theorem isToricMorphism_of_embedding {X X' : ToricVariety} (φ : X.X ⟶ X'.X)
    (g : TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank) ⟶
      TauCeti.SplitTorus.groupScheme ℂ (Fin X'.rank))
    [IsMonHom g.hom.hom]
    (hsq : X.embedding ≫ φ = (Grp.forget (Over 𝐒)).map g ≫ X'.embedding) :
    IsToricMorphism φ := by
  have hm : (Grp.forget (Over 𝐒)).map g = g.hom.hom := Grp.forget_map (Over 𝐒) g
  rw [hm] at hsq
  refine ⟨g, hsq, ?_⟩
  rw [hm]
  let T : Grp (Over 𝐒) := TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)
  let T' : Grp (Over 𝐒) := TauCeti.SplitTorus.groupScheme ℂ (Fin X'.rank)
  let m : T.X ⟶ T'.X := g.hom.hom
  have hsq' : X.embedding ≫ φ = m ≫ X'.embedding := hsq
  have : IsSeparated X'.X.hom := X'.separated
  have : IsIntegral X.X.left := X.integral
  have : IsIntegral X'.X.left := X'.integral
  -- The torus is smooth, so the source product is reduced.
  have hTsm : Smooth T.X.hom := by
    have hG : Smooth (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X.hom :=
      smooth_splitTorusOver X.rank
    have : MorphismProperty.RespectsIso @Smooth :=
      (HasRingHomProperty.instIsZariskiLocalAtTarget @Smooth).toRespects
    exact (MorphismProperty.over_iso_iff @Smooth
      ((Grp.forget (Over 𝐒)).mapIso (eTop X.rank))).mp hG
  have hsnd : Smooth (snd T.X X.X).left := by
    change Smooth (Limits.pullback.snd T.X.hom X.X.hom)
    infer_instance
  have : IsReduced (T.X ⊗ X.X).left := by
    have := hsnd
    exact (snd T.X X.X).left.isReduced_of_smooth
  -- The sub-product `T ⊗ T` is dense in `T ⊗ X`.
  have hdom : IsDominant (T.X ◁ X.embedding).left := by
    have sq := isPullback_snd_right (C := Over 𝐒) (G := T.X) (X := X.X) (π := X.embedding)
    have sqv := isPullback_left_of_over sq
    have hr : Set.range (T.X ◁ X.embedding).left =
        (snd T.X X.X).left ⁻¹' Set.range X.embedding.left := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨(snd T.X T.X).left a, ?_⟩
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sqv.w]
      · rintro ⟨b, hb⟩
        obtain ⟨z, hz⟩ :
            x ∈ Set.range (pullback.fst (snd T.X X.X).left X.embedding.left).base := by
          rw [Scheme.Pullback.range_fst]
          exact ⟨b, hb⟩
        refine ⟨sqv.flip.isoPullback.inv z, ?_⟩
        rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hz]
    apply IsDominant.mk
    show Dense (Set.range (T.X ◁ X.embedding).left)
    rw [hr]
    exact X.embedding_dense.preimage (Scheme.Hom.isOpenMap (snd T.X X.X).left)
  have : IsDominant (T.X ◁ X.embedding).left := hdom
  -- Equivariance holds on `T ⊗ T` by the monoid homomorphism property of `m`.
  have hU_over : (T.X ◁ X.embedding) ≫ ((m ⊗ₘ φ) ≫ X'.action.smul) =
      (T.X ◁ X.embedding) ≫ (X.action.smul ≫ φ) := by
    calc (T.X ◁ X.embedding) ≫ ((m ⊗ₘ φ) ≫ X'.action.smul)
        = ((T.X ◁ X.embedding) ≫ (m ⊗ₘ φ)) ≫ X'.action.smul := by rw [Category.assoc]
      _ = (m ⊗ₘ (m ≫ X'.embedding)) ≫ X'.action.smul := by
            rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
              hsq']
      _ = ((m ⊗ₘ m) ≫ (T'.X ◁ X'.embedding)) ≫ X'.action.smul := by
            rw [← MonoidalCategory.id_tensorHom T'.X X'.embedding, tensorHom_comp_tensorHom,
              Category.comp_id]
      _ = ((m ⊗ₘ m) ≫ μ[T'.X]) ≫ X'.embedding := by
            rw [Category.assoc, X'.action_extends_multiplication]
            exact (Category.assoc _ _ _).symm
      _ = (μ[T.X] ≫ m) ≫ X'.embedding := by rw [← IsMonHom.mul_hom m]
      _ = (μ[T.X] ≫ X.embedding) ≫ φ := by
            rw [Category.assoc, ← hsq', Category.assoc]
      _ = ((T.X ◁ X.embedding) ≫ X.action.smul) ≫ φ := by
            rw [X.action_extends_multiplication]
      _ = (T.X ◁ X.embedding) ≫ (X.action.smul ≫ φ) := by rw [Category.assoc]
  -- Hence the equivariance holds everywhere.
  have hmain : (m ⊗ₘ φ) ≫ X'.action.smul = X.action.smul ≫ φ := by
    apply Over.OverMorphism.ext
    refine ext_of_isDominant_of_isSeparated X'.X.hom ?_ (T.X ◁ X.embedding).left ?_
    · exact (Over.w ((m ⊗ₘ φ) ≫ X'.action.smul)).trans
        (Over.w (X.action.smul ≫ φ)).symm
    · exact congrArg CommaMorphism.left hU_over
  exact hmain

end HodgeAtoms

