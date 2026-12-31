module

public meta import HodgeAtoms.Blueprint.Attr
import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange
public import Hironaka.Algebra.SymmetricAlgebra.Lift
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LocalEquality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap

public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Opposite SymmetricAlgebra
open scoped TensorProduct DirectSum

namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The standard product charts indexed by pairs of module elements. -/
@[expose, implicit_reducible, blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.affine_product_cover"]
noncomputable def affineProductCover :
    (pullback (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N)).OpenCover :=
  let cM := (affineProjectiveBundle.chartCover (R := R) (M := M)).openCover
  let cN := (affineProjectiveBundle.chartCover (R := R) (M := N)).openCover
  (cM.pullbackCoverOfLeft (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N)).bind
    (fun m => cN.pullbackCoverOfRight (cM.f m ≫ affineProjectiveBundle.π R M)
      (affineProjectiveBundle.π R N))

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The two dehomogenization maps into the ring of a standard product chart. -/
@[expose, blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.chart_coordinate_maps"]
noncomputable def chartCoordinateMaps (m : M) (n : N) :
    (SymmetricAlgebra R M →+* Γ((affineProductCover R M N).X ⟨m, n⟩, ⊤)) ×
      (SymmetricAlgebra R N →+* Γ((affineProductCover R M N).X ⟨m, n⟩, ⊤)) :=
  let p := Proj.awayι (grading R M) (ι R M m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
    affineProjectiveBundle.π R M
  let q := Proj.awayι (grading R N) (ι R N n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
    affineProjectiveBundle.π R N
  ⟨(pullback.fst p q).appTop.hom.comp
      ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R M) (ι R M m)))).inv.hom.comp
        (dehom (ι R M m) m rfl)),
    (pullback.snd p q).appTop.hom.comp
      ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R N) (ι R N n)))).inv.hom.comp
        (dehom (ι R N n) n rfl))⟩

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The two dehomogenization maps agree on the coefficient ring on the fibre product. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.chart_scalars_agree"]
theorem chart_scalars_agree (m : M) (n : N) (r : R) :
    (chartCoordinateMaps R M N m n).1 (algebraMap R _ r) =
      (chartCoordinateMaps R M N m n).2 (algebraMap R _ r) := by
  let p := Proj.awayι (grading R M) (ι R M m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
    affineProjectiveBundle.π R M
  let q := Proj.awayι (grading R N) (ι R N n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
    affineProjectiveBundle.π R N
  let uM := CommRingCat.ofHom (toAway (ι R M m))
  let uN := CommRingCat.ofHom (toAway (ι R N n))
  have hM : uM ≫ (Scheme.ΓSpecIso _).inv =
      (Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop := by
    dsimp only [p]
    rw [affineProjectiveBundle.awayι_π]
    exact Scheme.ΓSpecIso_inv_naturality uM
  have hN : uN ≫ (Scheme.ΓSpecIso _).inv =
      (Scheme.ΓSpecIso (.of R)).inv ≫ q.appTop := by
    dsimp only [q]
    rw [affineProjectiveBundle.awayι_π]
    exact Scheme.ΓSpecIso_inv_naturality uN
  have h :
      (Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop ≫ (pullback.fst p q).appTop =
        (Scheme.ΓSpecIso (.of R)).inv ≫ q.appTop ≫ (pullback.snd p q).appTop := by
    simpa only [Scheme.Hom.comp_appTop, Category.assoc] using
      congrArg (fun k => (Scheme.ΓSpecIso (.of R)).inv ≫ k.appTop)
        (pullback.condition (f := p) (g := q))
  have hh :
      uM ≫ (Scheme.ΓSpecIso _).inv ≫ (pullback.fst p q).appTop =
        uN ≫ (Scheme.ΓSpecIso _).inv ≫ (pullback.snd p q).appTop := by
    calc
      _ = (Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop ≫ (pullback.fst p q).appTop := by
        simpa only [Category.assoc] using congrArg (fun k => k ≫ (pullback.fst p q).appTop) hM
      _ = (Scheme.ΓSpecIso (.of R)).inv ≫ q.appTop ≫ (pullback.snd p q).appTop := h
      _ = _ := by
        simpa only [Category.assoc] using
          (congrArg (fun k => k ≫ (pullback.snd p q).appTop) hN).symm
  change (pullback.fst p q).appTop.hom
      ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R M) (ι R M m)))).inv.hom
        (SymmetricAlgebra.dehom (ι R M m) m rfl (algebraMap R (SymmetricAlgebra R M) r))) =
    (pullback.snd p q).appTop.hom
      ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R N) (ι R N n)))).inv.hom
        (SymmetricAlgebra.dehom (ι R N n) n rfl (algebraMap R (SymmetricAlgebra R N) r)))
  rw [SymmetricAlgebra.dehom_algebraMap, SymmetricAlgebra.dehom_algebraMap]
  exact congrArg (fun k => k.hom r) hh

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The degree-diagonal tensor component `Symᵈ M ⊗ Symᵈ N` in the tensor algebra. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.diagonal_piece"]
def diagonalPiece (d : ℕ) :
    Submodule R (SymmetricAlgebra R M ⊗[R] SymmetricAlgebra R N) :=
  Submodule.map₂ (TensorProduct.mk R (SymmetricAlgebra R M) (SymmetricAlgebra R N))
    (grading R M d) (grading R N d)

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The diagonal components contain the unit and multiply by adding degrees. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.diagonal_multiplicative"]
theorem diagonal_multiplicative : SetLike.GradedMonoid (diagonalPiece R M N) := by
  refine { one_mem := ?_, mul_mem := ?_ }
  · exact Submodule.apply_mem_map₂ _ (SetLike.one_mem_graded _)
      (SetLike.one_mem_graded _)
  · intro i j x y hx hy
    have hmul : diagonalPiece R M N i * diagonalPiece R M N j ≤
        diagonalPiece R M N (i + j) := by
      rw [diagonalPiece, diagonalPiece, Submodule.map₂_eq_span_image2,
        Submodule.map₂_eq_span_image2, Submodule.span_mul_span, Submodule.span_le]
      rintro z ⟨x, ⟨a, ha, b, hb, rfl⟩, y, ⟨c, hc, d, hd, rfl⟩, rfl⟩
      change (a ⊗ₜ[R] b) * (c ⊗ₜ[R] d) ∈ diagonalPiece R M N (i + j)
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact Submodule.apply_mem_map₂ _ (SetLike.mul_mem_graded ha hc)
        (SetLike.mul_mem_graded hb hd)
    exact hmul (Submodule.mul_mem_mul hx hy)

attribute [instance] diagonal_multiplicative

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The Segre product, the subalgebra consisting of finite sums of diagonal tensors. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.diagonal_algebra"]
def diagonalAlgebra : Subalgebra R (SymmetricAlgebra R M ⊗[R] SymmetricAlgebra R N) :=
  (DirectSum.coeAlgHom (diagonalPiece R M N)).range

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The degree of a diagonal tensor in the Segre product. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.diagonal_grading"]
def diagonalGrading (d : ℕ) : Submodule R (diagonalAlgebra R M N) :=
  (diagonalPiece R M N d).comap (diagonalAlgebra R M N).val.toLinearMap

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The generator map `M ⊗ N → Sym M # Sym N`, sending `m ⊗ n` to `ι m ⊗ ι n`. -/
@[expose, blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.tensor_generators"]
def tensorGenerators : M ⊗[R] N →ₗ[R] diagonalAlgebra R M N :=
  (TensorProduct.map (SymmetricAlgebra.ι R M) (SymmetricAlgebra.ι R N)).codRestrict (diagonalAlgebra R M N).toSubmodule
    (fun x => by
      have hx : TensorProduct.map (SymmetricAlgebra.ι R M) (SymmetricAlgebra.ι R N) x ∈
          diagonalPiece R M N 1 := by
        induction x using TensorProduct.inductionOn with

        | add x y hx hy =>
          rw [map_add]
          exact (diagonalPiece R M N 1).add_mem hx hy
        | tmul m n =>
          exact Submodule.apply_mem_map₂ _
            (SymmetricAlgebra.ι_mem_grading_one m)
            (SymmetricAlgebra.ι_mem_grading_one n)
      exact ⟨DirectSum.of (fun d => diagonalPiece R M N d) 1 ⟨_, hx⟩,
        DirectSum.coeAlgHom_of _ _ _⟩)

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The Segre generator map takes values in diagonal degree one. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.tensor_generators_degree"]
theorem tensor_generators_degree (x : M ⊗[R] N) :
    tensorGenerators R M N x ∈ diagonalGrading R M N 1 := by
  change TensorProduct.map (SymmetricAlgebra.ι R M) (SymmetricAlgebra.ι R N) x ∈ diagonalPiece R M N 1
  induction x using TensorProduct.inductionOn with

  | add x y hx hy =>
    rw [map_add]
    exact (diagonalPiece R M N 1).add_mem hx hy
  | tmul m n =>
    exact Submodule.apply_mem_map₂ _
      (SymmetricAlgebra.ι_mem_grading_one m)
      (SymmetricAlgebra.ι_mem_grading_one n)

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Every element of the Segre product has a unique finite diagonal decomposition. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.diagonal_internal"]
theorem diagonal_internal : DirectSum.IsInternal (diagonalGrading R M N) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    apply DirectSum.ext
    intro d
    apply Subtype.ext
    apply Subtype.ext
    let p : (SymmetricAlgebra R M ⊗[R] SymmetricAlgebra R N) →ₗ[R]
        (SymmetricAlgebra R M ⊗[R] SymmetricAlgebra R N) :=
      TensorProduct.map (GradedAlgebra.proj (grading R M) d) (LinearMap.id)
    have hproj (i : ℕ) (z : diagonalPiece R M N i) :
        p z.val = if d = i then z.val else 0 := by
      have hfirst (a : SymmetricAlgebra R M) (ha : a ∈ grading R M i) :
          GradedAlgebra.proj (grading R M) d a =
            if d = i then a else 0 := by
        by_cases hdi : d = i
        · subst d
          simp [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same _ ha]
        · simp [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne _ ha (fun h => hdi h.symm), hdi]
      have hspan (v : SymmetricAlgebra R M ⊗[R] SymmetricAlgebra R N)
          (hv : v ∈ Submodule.span R (Set.image2 (fun a b => a ⊗ₜ[R] b)
            (grading R M i : Set (SymmetricAlgebra R M))
            (grading R N i : Set (SymmetricAlgebra R N)))) :
          p v = if d = i then v else 0 := by
        induction hv using Submodule.span_induction with
        | mem v hv =>
            rcases hv with ⟨a, ha, b, hb, rfl⟩
            rw [TensorProduct.map_tmul, hfirst a ha]
            by_cases hdi : d = i <;> simp [hdi]
        | zero => simp [p]
        | add a b ha hb hpa hpb =>
            rw [map_add, hpa, hpb]
            by_cases hdi : d = i <;> simp [hdi]
        | smul c a ha hpa =>
            rw [map_smul, hpa]
            by_cases hdi : d = i <;> simp [hdi]
      apply hspan z.val
      simpa [diagonalPiece, Submodule.map₂_eq_span_image2] using z.property
    have hsum (w : DirectSum ℕ fun i => diagonalGrading R M N i) :
        p (DirectSum.coeAddMonoidHom (diagonalGrading R M N) w).val = (w d).val.val := by
      induction w using DirectSum.induction_on with
      | zero => simp [p]
      | of i z =>
          have hz : z.val.val ∈ diagonalPiece R M N i := z.property
          rw [DirectSum.coeAddMonoidHom_of]
          change p z.val.val = (DirectSum.of (fun i => diagonalGrading R M N i) i z d).val.val
          rw [hproj i ⟨z.val.val, hz⟩]
          by_cases hid : d = i
          · subst d
            simp [DirectSum.of_eq_same]
          · simp [hid, DirectSum.of_eq_of_ne]
      | add a b ha hb => simp [ha, hb, map_add]
    have hpEq := congrArg p (congrArg Subtype.val h)
    rw [hsum, hsum] at hpEq
    exact hpEq
  · rintro ⟨y, z, rfl⟩
    induction z using DirectSum.induction_on with
    | zero =>
      exact ⟨0, map_zero _⟩
    | of d x =>
      refine ⟨DirectSum.of (fun d => diagonalGrading R M N d) d ⟨⟨x.val, ⟨DirectSum.of _ d x, DirectSum.coeAlgHom_of _ _ _⟩⟩, x.2⟩, ?_⟩
      rw [DirectSum.coeAddMonoidHom_of]
      apply Subtype.ext
      exact (DirectSum.coeAlgHom_of (diagonalPiece R M N) d x).symm
    | add a b ha hb =>
      rcases ha with ⟨u, hu⟩
      rcases hb with ⟨v, hv⟩
      refine ⟨u + v, ?_⟩
      rw [map_add, hu, hv]
      apply Subtype.ext
      exact (map_add (DirectSum.coeAlgHom (diagonalPiece R M N)) a b).symm

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Multiplication in the Segre product adds diagonal degrees. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.diagonal_grading_multiplicative"]
theorem diagonal_grading_multiplicative : SetLike.GradedMonoid (diagonalGrading R M N) where
  one_mem := SetLike.one_mem_graded (diagonalPiece R M N)
  mul_mem i j x y hx hy := by
    change (x.val * y.val) ∈ diagonalPiece R M N (i + j)
    exact SetLike.mul_mem_graded
      (show x.val ∈ diagonalPiece R M N i from hx)
      (show y.val ∈ diagonalPiece R M N j from hy)

attribute [instance] diagonal_grading_multiplicative

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The canonical diagonal grading of the Segre product. -/
@[instance_reducible, blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.diagonal_graded_algebra"]
noncomputable def diagonalGradedAlgebra : GradedAlgebra (diagonalGrading R M N) :=
  (diagonal_internal R M N).gradedAlgebra

attribute [instance] diagonalGradedAlgebra

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The degree-diagonal Segre map of symmetric algebras. -/
@[expose, blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.graded_segre_map"]
noncomputable def gradedSegreMap :
    grading R (M ⊗[R] N) →ₐᵍ[R] diagonalGrading R M N := by
  let f : grading R (M ⊗[R] N) →+*ᵍ diagonalGrading R M N :=
    SymmetricAlgebra.hironakaGradedLift (R := R) (M := M ⊗[R] N)
      (A := diagonalAlgebra R M N) (diagonalGrading R M N)
      (tensorGenerators R M N) (tensor_generators_degree R M N)
  exact { toAlgHom := { f.toRingHom with
            commutes' := fun r => (SymmetricAlgebra.lift (tensorGenerators R M N)).commutes r }
          map_mem := f.map_mem }

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The normalized Segre coordinate map: a generator `a ⊗ b` goes to `(a/m)(b/n)`. -/
@[expose, blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.chart_ring_map"]
noncomputable def chartRingMap (m : M) (n : N) :
    SymmetricAlgebra R (M ⊗[R] N) →+* Γ((affineProductCover R M N).X ⟨m, n⟩, ⊤) :=
  let coords := chartCoordinateMaps R M N m n
  letI := (coords.1.comp (algebraMap R (SymmetricAlgebra R M))).toAlgebra
  let l : SymmetricAlgebra R M →ₐ[R] Γ((affineProductCover R M N).X ⟨m, n⟩, ⊤) :=
    { coords.1 with commutes' := fun r => show coords.1 (algebraMap R _ r) = _ from rfl }
  let r : SymmetricAlgebra R N →ₐ[R] Γ((affineProductCover R M N).X ⟨m, n⟩, ⊤) :=
    { coords.2 with commutes' := fun r => (chart_scalars_agree R M N m n r).symm }
  ((Algebra.TensorProduct.lift l r (fun x y => Commute.all (l x) (r y))).toRingHom.comp
    (diagonalAlgebra R M N).val.toRingHom).comp (gradedSegreMap R M N).toRingHom

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The normalized Segre coordinates generate the unit ideal in each standard product chart. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.chart_irrelevant_image"]
theorem chart_irrelevant_image (m : M) (n : N) :
    (HomogeneousIdeal.irrelevant (grading R (M ⊗[R] N))).toIdeal.map
      (chartRingMap R M N m n) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).2
  let z : M ⊗[R] N := m ⊗ₜ[R] n
  have hz : ι R (M ⊗[R] N) z ∈
      (HomogeneousIdeal.irrelevant (grading R (M ⊗[R] N))).toIdeal := by
    exact HomogeneousIdeal.mem_irrelevant_of_mem _ (by norm_num)
      (SymmetricAlgebra.ι_mem_grading_one z)
  have hm : (chartCoordinateMaps R M N m n).1 (ι R M m) = 1 := by
    let p := Proj.awayι (grading R M) (ι R M m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
      affineProjectiveBundle.π R M
    let q := Proj.awayι (grading R N) (ι R N n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
      affineProjectiveBundle.π R N
    change (pullback.fst p q).appTop.hom
      ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R M) (ι R M m)))).inv.hom
        (dehom (ι R M m) m rfl (ι R M m))) = 1
    rw [SymmetricAlgebra.dehom_e]
    simp
  have hn : (chartCoordinateMaps R M N m n).2 (ι R N n) = 1 := by
    let p := Proj.awayι (grading R M) (ι R M m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
      affineProjectiveBundle.π R M
    let q := Proj.awayι (grading R N) (ι R N n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
      affineProjectiveBundle.π R N
    change (pullback.snd p q).appTop.hom
      ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R N) (ι R N n)))).inv.hom
        (dehom (ι R N n) n rfl (ι R N n))) = 1
    rw [SymmetricAlgebra.dehom_e]
    simp
  let coords := chartCoordinateMaps R M N m n
  have : Algebra R (Γ((affineProductCover R M N).X ⟨m, n⟩, ⊤)) :=
    (coords.1.comp (algebraMap R (SymmetricAlgebra R M))).toAlgebra
  have hgen : (gradedSegreMap R M N).toAlgHom (ι R (M ⊗[R] N) z) =
      tensorGenerators R M N z := by
    change SymmetricAlgebra.lift (tensorGenerators R M N)
      (ι R (M ⊗[R] N) z) = tensorGenerators R M N z
    exact SymmetricAlgebra.lift_ι_apply _ z
  have htensor : (tensorGenerators R M N z).val =
      (ι R M m) ⊗ₜ[R] (ι R N n) := by
    change TensorProduct.map (ι R M) (ι R N) z = _
    simp [z]
  have himage : (diagonalAlgebra R M N).val.toRingHom
      ((gradedSegreMap R M N).toRingHom (ι R (M ⊗[R] N) z)) =
      (ι R M m) ⊗ₜ[R] (ι R N n) := by
    change (diagonalAlgebra R M N).val
      ((gradedSegreMap R M N).toAlgHom (ι R (M ⊗[R] N) z)) = _
    calc
      _ = (tensorGenerators R M N z).val :=
        congrArg (fun a : diagonalAlgebra R M N => a.val) hgen
      _ = _ := htensor
  have hval : chartRingMap R M N m n (ι R (M ⊗[R] N) z) = 1 := by
    simp only [chartRingMap]
    rw [RingHom.comp_apply, RingHom.comp_apply, himage]
    change (coords.1 (ι R M m)) * (coords.2 (ι R N n)) = 1
    rw [hm, hn, mul_one]
  rw [← hval]
  exact Ideal.mem_map_of_mem _ hz

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The Segre morphism on the standard product chart, obtained by relative Proj functoriality. -/
@[expose, blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.affine_chart_segre"]
noncomputable def affineChartSegre (m : M) (n : N) :
    (affineProductCover R M N).X ⟨m, n⟩ ⟶ affineProjectiveBundle R (M ⊗[R] N) :=
  Proj.fromOfGlobalSections (grading R (M ⊗[R] N)) (chartRingMap R M N m n)
    (chart_irrelevant_image R M N m n)

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Normalized Segre morphisms coincide on overlaps of standard product charts. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.affine_chart_compatibility"]
theorem affine_chart_compatibility
    (x y : (affineProductCover R M N).I₀) :
    pullback.fst ((affineProductCover R M N).f x) ((affineProductCover R M N).f y) ≫
        affineChartSegre R M N x.1 x.2 =
      pullback.snd ((affineProductCover R M N).f x) ((affineProductCover R M N).f y) ≫
        affineChartSegre R M N y.1 y.2 := by
  let m₁ : M := x.1
  let n₁ : N := x.2
  let m₂ : M := y.1
  let n₂ : N := y.2
  have hf_fst : ∀ (m : M) (n : N),
      ((affineProductCover R M N).f ⟨m, n⟩ :
        pullback
          (Proj.awayι (grading R M) (ι R M m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
            affineProjectiveBundle.π R M)
          (Proj.awayι (grading R N) (ι R N n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
            affineProjectiveBundle.π R N) ⟶
          pullback (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N)) ≫
        pullback.fst (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N) =
      pullback.fst
        (Proj.awayι (grading R M) (ι R M m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
          affineProjectiveBundle.π R M)
        (Proj.awayι (grading R N) (ι R N n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
          affineProjectiveBundle.π R N) ≫
        Proj.awayι (grading R M) (ι R M m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one := by
    intro m n
    dsimp only [affineProductCover]
    change (pullback.map _ _ _ _ (𝟙 _) _ (𝟙 _) (by simp) (by simp) ≫
      pullback.map _ _ _ _ _ (𝟙 _) (𝟙 _) (by simp) (by simp)) ≫ pullback.fst _ _ = _
    simp
    rfl
  have hf_snd : ∀ (m : M) (n : N),
      ((affineProductCover R M N).f ⟨m, n⟩ :
        pullback
          (Proj.awayι (grading R M) (ι R M m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
            affineProjectiveBundle.π R M)
          (Proj.awayι (grading R N) (ι R N n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
            affineProjectiveBundle.π R N) ⟶
          pullback (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N)) ≫
        pullback.snd (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N) =
      pullback.snd
        (Proj.awayι (grading R M) (ι R M m) (SymmetricAlgebra.ι_mem_grading_one m) Nat.zero_lt_one ≫
          affineProjectiveBundle.π R M)
        (Proj.awayι (grading R N) (ι R N n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one ≫
          affineProjectiveBundle.π R N) ≫
        Proj.awayι (grading R N) (ι R N n) (SymmetricAlgebra.ι_mem_grading_one n) Nat.zero_lt_one := by
    intro m n
    dsimp only [affineProductCover]
    change (pullback.map _ _ _ _ (𝟙 _) _ (𝟙 _) (by simp) (by simp) ≫
      pullback.map _ _ _ _ _ (𝟙 _) (𝟙 _) (by simp) (by simp)) ≫ pullback.snd _ _ = _
    simp
    rfl
  -- General factor comparison lemma for two morphisms into standard degree-one charts of `Proj (Sym K)`
  have hfactor : ∀ (K : Type u) [AddCommGroup K] [Module R K]
      {W : Scheme.{u}} (k₁ k₂ : K)
      (g₁ : W ⟶ Spec (.of (HomogeneousLocalization.Away (grading R K) (ι R K k₁))))
      (g₂ : W ⟶ Spec (.of (HomogeneousLocalization.Away (grading R K) (ι R K k₂)))),
      g₁ ≫ Proj.awayι (grading R K) (ι R K k₁) (SymmetricAlgebra.ι_mem_grading_one k₁) Nat.zero_lt_one =
        g₂ ≫ Proj.awayι (grading R K) (ι R K k₂) (SymmetricAlgebra.ι_mem_grading_one k₂) Nat.zero_lt_one →
      ∃ c : Γ(W, ⊤)ˣ,
        (∀ r : R,
          g₂.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R K k₂) k₂ rfl (algebraMap R _ r))) =
            g₁.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R K k₁) k₁ rfl (algebraMap R _ r)))) ∧
        (∀ a : K,
          g₂.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R K k₂) k₂ rfl (ι R K a))) =
            (c : Γ(W, ⊤)) *
              g₁.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (dehom (ι R K k₁) k₁ rfl (ι R K a)))) := by
    intro K _ _ W k₁ k₂ g₁ g₂ hcomp
    let e := Proj.pullbackAwayιIso (grading R K) (SymmetricAlgebra.ι_mem_grading_one k₁) Nat.zero_lt_one
      (SymmetricAlgebra.ι_mem_grading_one k₂) Nat.zero_lt_one (x := ι R K k₁ * ι R K k₂) rfl
    let h : W ⟶ Spec (.of (HomogeneousLocalization.Away (grading R K) (ι R K k₁ * ι R K k₂))) :=
      pullback.lift g₁ g₂ hcomp ≫ e.hom
    let j₁ := HomogeneousLocalization.awayMap (grading R K) (SymmetricAlgebra.ι_mem_grading_one k₂)
      (f := ι R K k₁) (x := ι R K k₁ * ι R K k₂) rfl
    let j₂ := HomogeneousLocalization.awayMap (grading R K) (SymmetricAlgebra.ι_mem_grading_one k₁)
      (f := ι R K k₂) (x := ι R K k₁ * ι R K k₂) (mul_comm _ _)
    have hj₁ : h ≫ Spec.map (CommRingCat.ofHom j₁) = g₁ := by
      dsimp only [h, j₁, e]
      rw [← Proj.pullbackAwayιIso_inv_fst (grading R K) (SymmetricAlgebra.ι_mem_grading_one k₁) Nat.zero_lt_one
        (SymmetricAlgebra.ι_mem_grading_one k₂) Nat.zero_lt_one rfl, Category.assoc, Iso.hom_inv_id_assoc,
        pullback.lift_fst]
    have hj₂ : h ≫ Spec.map (CommRingCat.ofHom j₂) = g₂ := by
      dsimp only [h, j₂, e]
      rw [← Proj.pullbackAwayιIso_inv_snd (grading R K) (SymmetricAlgebra.ι_mem_grading_one k₁) Nat.zero_lt_one
        (SymmetricAlgebra.ι_mem_grading_one k₂) Nat.zero_lt_one rfl, Category.assoc, Iso.hom_inv_id_assoc,
        pullback.lift_snd]
    let ψ : HomogeneousLocalization.Away (grading R K) (ι R K k₁ * ι R K k₂) →+* Γ(W, ⊤) :=
      h.appTop.hom.comp
        (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (grading R K) (ι R K k₁ * ι R K k₂)))).inv.hom
    have hψ₁ : ∀ z, g₁.appTop.hom ((Scheme.ΓSpecIso _).inv.hom z) = ψ (j₁ z) := by
      intro z
      rw [← hj₁, Scheme.Hom.comp_appTop]
      change h.appTop.hom ((Spec.map (CommRingCat.ofHom j₁)).appTop.hom ((Scheme.ΓSpecIso _).inv.hom z)) = _
      have hnat := congrArg (fun φ => φ.hom z)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom j₁))
      simpa only [ψ, RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom] using
        congrArg h.appTop.hom hnat.symm
    have hψ₂ : ∀ z, g₂.appTop.hom ((Scheme.ΓSpecIso _).inv.hom z) = ψ (j₂ z) := by
      intro z
      rw [← hj₂, Scheme.Hom.comp_appTop]
      change h.appTop.hom ((Spec.map (CommRingCat.ofHom j₂)).appTop.hom ((Scheme.ΓSpecIso _).inv.hom z)) = _
      have hnat := congrArg (fun φ => φ.hom z)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom j₂))
      simpa only [ψ, RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom] using
        congrArg h.appTop.hom hnat.symm
    have hj₁_frac : ∀ a : K, (j₁ (dehom (ι R K k₁) k₁ rfl (ι R K a))).val =
        Localization.mk (ι R K a * (ι R K k₂) ^ 1)
          ⟨(ι R K k₁ * ι R K k₂) ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ := by
      intro a
      rw [dehom_ι, frac]
      exact HomogeneousLocalization.val_awayMap_mk (grading R K)
        (f := ι R K k₁) (g := ι R K k₂) (x := ι R K k₁ * ι R K k₂)
        (SymmetricAlgebra.ι_mem_grading_one k₂) rfl (1 • 1)
        ⟨ι R K a, by simpa only [smul_eq_mul, mul_one] using SymmetricAlgebra.ι_mem_grading_one a⟩ 1
        (by simpa only [pow_one, smul_eq_mul, mul_one] using SymmetricAlgebra.ι_mem_grading_one k₁)
    have hj₂_frac : ∀ a : K, (j₂ (dehom (ι R K k₂) k₂ rfl (ι R K a))).val =
        Localization.mk (ι R K a * (ι R K k₁) ^ 1)
          ⟨(ι R K k₁ * ι R K k₂) ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers _) 1⟩ := by
      intro a
      rw [dehom_ι, frac]
      exact HomogeneousLocalization.val_awayMap_mk (grading R K)
        (f := ι R K k₂) (g := ι R K k₁) (x := ι R K k₁ * ι R K k₂)
        (SymmetricAlgebra.ι_mem_grading_one k₁) (mul_comm _ _) (1 • 1)
        ⟨ι R K a, by simpa only [smul_eq_mul, mul_one] using SymmetricAlgebra.ι_mem_grading_one a⟩ 1
        (by simpa only [pow_one, smul_eq_mul, mul_one] using SymmetricAlgebra.ι_mem_grading_one k₂)
    let u₀ := j₂ (dehom (ι R K k₂) k₂ rfl (ι R K k₁))
    let v₀ := j₁ (dehom (ι R K k₁) k₁ rfl (ι R K k₂))
    have huv : u₀ * v₀ = 1 := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one, ← Localization.mk_one,
        hj₂_frac k₁, hj₁_frac k₂, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [Submonoid.coe_one, Submonoid.coe_mul, pow_one, one_mul, mul_one]
      ring
    have hmul : ∀ a : K,
        j₂ (dehom (ι R K k₂) k₂ rfl (ι R K a)) =
          u₀ * j₁ (dehom (ι R K k₁) k₁ rfl (ι R K a)) := by
      intro a
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_mul, hj₂_frac a, hj₂_frac k₁, hj₁_frac a,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [Submonoid.coe_one, Submonoid.coe_mul, pow_one, one_mul]
      ring
    let c : Γ(W, ⊤)ˣ :=
      { val := ψ u₀
        inv := ψ v₀
        val_inv := by rw [← map_mul, huv, map_one]
        inv_val := by rw [← map_mul]; rw [mul_comm v₀ u₀, huv, map_one] }
    refine ⟨c, ?_, ?_⟩
    · intro r
      rw [hψ₂, hψ₁, dehom_algebraMap, dehom_algebraMap]
      change ψ (j₂ (HomogeneousLocalization.fromZeroRingHom (grading R K) _ (algebraMap R _ r))) =
        ψ (j₁ (HomogeneousLocalization.fromZeroRingHom (grading R K) _ (algebraMap R _ r)))
      rw [HomogeneousLocalization.awayMap_fromZeroRingHom,
        HomogeneousLocalization.awayMap_fromZeroRingHom]
    · intro a
      rw [hψ₂, hψ₁, hmul a, map_mul]
  let pm₁ := Proj.awayι (grading R M) (ι R M m₁) (SymmetricAlgebra.ι_mem_grading_one m₁) Nat.zero_lt_one ≫
    affineProjectiveBundle.π R M
  let qn₁ := Proj.awayι (grading R N) (ι R N n₁) (SymmetricAlgebra.ι_mem_grading_one n₁) Nat.zero_lt_one ≫
    affineProjectiveBundle.π R N
  let pm₂ := Proj.awayι (grading R M) (ι R M m₂) (SymmetricAlgebra.ι_mem_grading_one m₂) Nat.zero_lt_one ≫
    affineProjectiveBundle.π R M
  let qn₂ := Proj.awayι (grading R N) (ι R N n₂) (SymmetricAlgebra.ι_mem_grading_one n₂) Nat.zero_lt_one ≫
    affineProjectiveBundle.π R N
  let f₁ : pullback pm₁ qn₁ ⟶ pullback (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N) :=
    (affineProductCover R M N).f ⟨m₁, n₁⟩
  let f₂ : pullback pm₂ qn₂ ⟶ pullback (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N) :=
    (affineProductCover R M N).f ⟨m₂, n₂⟩
  let W : Scheme.{u} := pullback ((affineProductCover R M N).f x) ((affineProductCover R M N).f y)
  let p₁ : W ⟶ (affineProductCover R M N).X ⟨m₁, n₁⟩ :=
    pullback.fst ((affineProductCover R M N).f x) ((affineProductCover R M N).f y)
  let p₂ : W ⟶ (affineProductCover R M N).X ⟨m₂, n₂⟩ :=
    pullback.snd ((affineProductCover R M N).f x) ((affineProductCover R M N).f y)
  let p₁_pb : W ⟶ pullback pm₁ qn₁ := p₁
  let p₂_pb : W ⟶ pullback pm₂ qn₂ := p₂
  have hf₁_fst : f₁ ≫ pullback.fst (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N) =
      pullback.fst pm₁ qn₁ ≫
        Proj.awayι (grading R M) (ι R M m₁) (SymmetricAlgebra.ι_mem_grading_one m₁) Nat.zero_lt_one :=
    hf_fst m₁ n₁
  have hf₂_fst : f₂ ≫ pullback.fst (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N) =
      pullback.fst pm₂ qn₂ ≫
        Proj.awayι (grading R M) (ι R M m₂) (SymmetricAlgebra.ι_mem_grading_one m₂) Nat.zero_lt_one :=
    hf_fst m₂ n₂
  have hf₁_snd : f₁ ≫ pullback.snd (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N) =
      pullback.snd pm₁ qn₁ ≫
        Proj.awayι (grading R N) (ι R N n₁) (SymmetricAlgebra.ι_mem_grading_one n₁) Nat.zero_lt_one :=
    hf_snd m₁ n₁
  have hf₂_snd : f₂ ≫ pullback.snd (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N) =
      pullback.snd pm₂ qn₂ ≫
        Proj.awayι (grading R N) (ι R N n₂) (SymmetricAlgebra.ι_mem_grading_one n₂) Nat.zero_lt_one :=
    hf_snd m₂ n₂
  have hcond : p₁_pb ≫ f₁ = p₂_pb ≫ f₂ :=
    pullback.condition (f := (affineProductCover R M N).f x) (g := (affineProductCover R M N).f y)
  have hMcomp : (p₁_pb ≫ pullback.fst pm₁ qn₁) ≫
        Proj.awayι (grading R M) (ι R M m₁) (SymmetricAlgebra.ι_mem_grading_one m₁) Nat.zero_lt_one =
      (p₂_pb ≫ pullback.fst pm₂ qn₂) ≫
        Proj.awayι (grading R M) (ι R M m₂) (SymmetricAlgebra.ι_mem_grading_one m₂) Nat.zero_lt_one := by
    rw [Category.assoc, Category.assoc, ← hf₁_fst, ← hf₂_fst, ← Category.assoc, ← Category.assoc, hcond]
  have hNcomp : (p₁_pb ≫ pullback.snd pm₁ qn₁) ≫
        Proj.awayι (grading R N) (ι R N n₁) (SymmetricAlgebra.ι_mem_grading_one n₁) Nat.zero_lt_one =
      (p₂_pb ≫ pullback.snd pm₂ qn₂) ≫
        Proj.awayι (grading R N) (ι R N n₂) (SymmetricAlgebra.ι_mem_grading_one n₂) Nat.zero_lt_one := by
    rw [Category.assoc, Category.assoc, ← hf₁_snd, ← hf₂_snd, ← Category.assoc, ← Category.assoc, hcond]
  obtain ⟨cM, hcM0, hcM1⟩ := hfactor M m₁ m₂ (p₁_pb ≫ pullback.fst pm₁ qn₁) (p₂_pb ≫ pullback.fst pm₂ qn₂) hMcomp
  obtain ⟨cN, _, hcN1⟩ := hfactor N n₁ n₂ (p₁_pb ≫ pullback.snd pm₁ qn₁) (p₂_pb ≫ pullback.snd pm₂ qn₂) hNcomp
  let c : Γ(W, ⊤)ˣ := cM * cN
  have hdeg1 : ∀ z : M ⊗[R] N,
      p₂.appTop.hom (chartRingMap R M N m₂ n₂ (ι R (M ⊗[R] N) z)) =
        (c : Γ(W, ⊤)) * p₁.appTop.hom (chartRingMap R M N m₁ n₁ (ι R (M ⊗[R] N) z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, hz₁, hz₂, mul_add]
    | tmul a b =>
      have hcm : ∀ (m : M) (n : N),
          chartRingMap R M N m n (ι R (M ⊗[R] N) (a ⊗ₜ[R] b)) =
            (chartCoordinateMaps R M N m n).1 (ι R M a) *
              (chartCoordinateMaps R M N m n).2 (ι R N b) := by
        intro m n
        simp only [chartRingMap, RingHom.comp_apply]
        have hgen : (gradedSegreMap R M N).toAlgHom (ι R (M ⊗[R] N) (a ⊗ₜ[R] b)) =
            tensorGenerators R M N (a ⊗ₜ[R] b) :=
          SymmetricAlgebra.lift_ι_apply _ _
        have him : (diagonalAlgebra R M N).val.toRingHom
            ((gradedSegreMap R M N).toRingHom (ι R (M ⊗[R] N) (a ⊗ₜ[R] b))) =
            (ι R M a) ⊗ₜ[R] (ι R N b) := by
          change (diagonalAlgebra R M N).val
            ((gradedSegreMap R M N).toAlgHom (ι R (M ⊗[R] N) (a ⊗ₜ[R] b))) = _
          rw [hgen]
          change TensorProduct.map (ι R M) (ι R N) (a ⊗ₜ[R] b) = _
          simp
        rw [him]
        rfl
      rw [hcm m₂ n₂, hcm m₁ n₁, map_mul, map_mul]
      have hM : p₂.appTop.hom ((chartCoordinateMaps R M N m₂ n₂).1 (ι R M a)) =
          (cM : Γ(W, ⊤)) * p₁.appTop.hom ((chartCoordinateMaps R M N m₁ n₁).1 (ι R M a)) := by
        have := hcM1 a
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at this
        exact this
      have hN : p₂.appTop.hom ((chartCoordinateMaps R M N m₂ n₂).2 (ι R N b)) =
          (cN : Γ(W, ⊤)) * p₁.appTop.hom ((chartCoordinateMaps R M N m₁ n₁).2 (ι R N b)) := by
        have := hcN1 b
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at this
        exact this
      rw [hM, hN]
      simp only [c, Units.val_mul]
      ring
  have hdeg : ∀ (d : ℕ) (a : SymmetricAlgebra R (M ⊗[R] N)),
      a ∈ grading R (M ⊗[R] N) d →
      p₂.appTop.hom (chartRingMap R M N m₂ n₂ a) =
        (c : Γ(W, ⊤)) ^ d * p₁.appTop.hom (chartRingMap R M N m₁ n₁ a) := by
    intro d a ha
    induction ha using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [pow_zero, one_mul]
      have halg : ∀ (m : M) (n : N),
          chartRingMap R M N m n (algebraMap R (SymmetricAlgebra R (M ⊗[R] N)) r) =
            (chartCoordinateMaps R M N m n).1 (algebraMap R (SymmetricAlgebra R M) r) := by
        intro m n
        simp only [chartRingMap, RingHom.comp_apply]
        have h1 : (gradedSegreMap R M N).toRingHom (algebraMap R _ r) = algebraMap R _ r :=
          (gradedSegreMap R M N).toAlgHom.commutes r
        rw [h1]
        have h2 : (diagonalAlgebra R M N).val.toRingHom (algebraMap R _ r) =
            (algebraMap R (SymmetricAlgebra R M) r) ⊗ₜ[R] (1 : SymmetricAlgebra R N) := rfl
        rw [h2]
        change (chartCoordinateMaps R M N m n).1 (algebraMap R _ r) *
          (chartCoordinateMaps R M N m n).2 1 = _
        rw [map_one, mul_one]
      rw [halg m₂ n₂, halg m₁ n₁]
      have := hcM0 r
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at this
      exact this
    | add a₁ a₂ i _ _ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂, mul_add]
    | mem_mul t ht i a _ ih =>
      obtain ⟨z, rfl⟩ := ht
      rw [map_mul, map_mul, map_mul, map_mul, hdeg1 z, ih, pow_succ']
      ring
  change p₁ ≫ affineChartSegre R M N m₁ n₁ = p₂ ≫ affineChartSegre R M N m₂ n₂
  dsimp only [affineChartSegre]
  rw [Proj.fromOfGlobalSections_naturality, Proj.fromOfGlobalSections_naturality]
  exact (TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling
    (grading R (M ⊗[R] N))
    (p₁.appTop.hom.comp (chartRingMap R M N m₁ n₁))
    (p₂.appTop.hom.comp (chartRingMap R M N m₂ n₂)) c hdeg _).symm

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The affine-base Segre morphism, glued from normalized tensor coordinates. -/
@[expose, blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.affine_segre_morphism"]
noncomputable def affineSegreMorphism :
    pullback (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N) ⟶
      affineProjectiveBundle R (M ⊗[R] N) :=
  (affineProductCover R M N).glueMorphisms
    (fun x => affineChartSegre R M N x.1 x.2) (affine_chart_compatibility R M N)

end HodgeAtoms.RelativeSegre

