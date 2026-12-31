module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.affine_segre
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.segre_coordinate_ratios
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.top_chart_isomorphism
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import Hironaka.Algebra.SymmetricAlgebra.Away
import StacksFrontier.AlgebraicGeometry.ProjF1DegreeOneChart.Basic

public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Opposite SymmetricAlgebra
open HomogeneousLocalization
open scoped TensorProduct DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.RelativeSegre

section Coordinates

variable {A : Type u} [CommRing A] {I : Type u} {Z Z' : Scheme.{u}}

/-- `x : Z ⟶ Proj A[X_I]` lands in the chart of `X_i`, and there `X_k / X_i` pulls back to `a k`. -/
private def HasCoordinates (x : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule I A)) (i : I)
    (a : I → Γ(Z, ⊤)) : Prop :=
  ∃ h : ⊤ ≤ x ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule I A) (MvPolynomial.X i),
    ∀ k, x.appLE _ ⊤ h (Proj.awayToSection (MvPolynomial.homogeneousSubmodule I A)
      (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i k)) = a k

private theorem hasCoordinates_fromOfGlobalSections (φ : MvPolynomial I A →+* Γ(Z, ⊤))
    (hφ : (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule I A)).toIdeal.map φ = ⊤)
    (i : I) (h1 : φ (MvPolynomial.X i) = 1) :
    HasCoordinates (Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule I A) φ hφ) i
      (fun k => φ (MvPolynomial.X k)) := by
  have hu : IsUnit (φ (MvPolynomial.X i)) := h1 ▸ isUnit_one
  have h : ⊤ ≤ (Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule I A) φ hφ) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule I A) (MvPolynomial.X i) := by
    rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos
      (MvPolynomial.X_mem_homogeneousSubmodule i), h1, Scheme.basicOpen_one]
  refine ⟨h, fun k => ?_⟩
  have e := (Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift φ hφ one_pos
    (MvPolynomial.X_mem_homogeneousSubmodule i) hu).trans (Category.assoc _ _ _).symm
  rw [Scheme.Hom.congr_appLE _ e _ _ h (e ▸ h), Proj.comp_awayι_appLE_awayToSection]
  let ψ := CommRingCat.ofHom (Away.lift (MvPolynomial.homogeneousSubmodule I A) φ hu)
  have hψ : (Scheme.ΓSpecIso _).inv ≫ (Z.toSpecΓ ≫ Spec.map ψ).appTop = ψ := by
    rw [Scheme.Hom.comp_appTop]
    simp [Scheme.toSpecΓ_appTop]
  refine (congrArg (fun f : CommRingCat.of (Away (MvPolynomial.homogeneousSubmodule I A)
    (MvPolynomial.X i)) ⟶ Γ(Z, ⊤) => f (TauCeti.MvPolynomial.awayXRatio i k)) hψ).trans ?_
  have hl := DFunLike.congr_fun (RingHom.lift_comp_aeval_awayXRatio φ i h1) (MvPolynomial.X k)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X] at hl
  exact hl

end Coordinates

section Charts

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {Z : Scheme.{u}}

/-- The evaluation of the symmetric algebra given by a map to the chart of `m`. -/
private noncomputable def chartEval (m : M)
    (g : Z ⟶ Spec (.of (Away (grading R M) (ι R M m)))) : SymmetricAlgebra R M →+* Γ(Z, ⊤) :=
  g.appTop.hom.comp ((Scheme.ΓSpecIso (.of (Away (grading R M) (ι R M m)))).inv.hom.comp
    (dehom (ι R M m) m rfl))

private theorem chartEval_self (m : M) (g : Z ⟶ Spec (.of (Away (grading R M) (ι R M m)))) :
    chartEval m g (ι R M m) = 1 := by
  simp only [chartEval, RingHom.comp_apply]
  rw [dehom_e, map_one, map_one]

private theorem chartEval_comp {W : Scheme.{u}} (m : M) (s : Z ⟶ W)
    (g : W ⟶ Spec (.of (Away (grading R M) (ι R M m)))) (x : SymmetricAlgebra R M) :
    chartEval m (s ≫ g) x = s.appTop.hom (chartEval m g x) := by
  rw [chartEval, Scheme.Hom.comp_appTop]
  rfl

private theorem awayLift_chartEval (m : M)
    (g : Z ⟶ Spec (.of (Away (grading R M) (ι R M m)))) (hu : IsUnit (chartEval m g (ι R M m))) :
    Away.lift (grading R M) (chartEval m g) hu =
      g.appTop.hom.comp (Scheme.ΓSpecIso (.of (Away (grading R M) (ι R M m)))).inv.hom := by
  have hu1 : hu.unit = 1 := Units.ext (hu.unit_spec.trans (chartEval_self m g))
  refine away_ringHom_ext (ι R M m) m rfl (fun r => ?_) (fun x => ?_)
  · refine (Away.lift_algebraMap (chartEval m g) hu
      (algebraMap R (grading R M 0) r)).trans ?_
    rw [← dehom_algebraMap (ι R M m) m rfl r]
    rfl
  · rw [dehom_ι, frac]
    refine (Away.lift_mk (chartEval m g) hu _ 1 (ι R M x) _).trans ?_
    rw [hu1, one_pow, inv_one, Units.val_one, mul_one]
    simp only [chartEval, RingHom.comp_apply]
    rw [dehom_ι, frac]

private theorem comp_awayι_eq_fromOfGlobalSections (m : M)
    (g : Z ⟶ Spec (.of (Away (grading R M) (ι R M m)))) :
    g ≫ Proj.awayι (grading R M) (ι R M m) (ι_mem_grading_one m) Nat.zero_lt_one =
      Proj.fromOfGlobalSections (grading R M) (chartEval m g)
        (Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.map_irrelevant_eq_top_of_isUnit
          (grading R M) (chartEval m g) Nat.zero_lt_one (ι_mem_grading_one m)
          ((chartEval_self m g).symm ▸ isUnit_one)) := by
  have hu : IsUnit (chartEval m g (ι R M m)) := (chartEval_self m g).symm ▸ isUnit_one
  rw [Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift (chartEval m g) _ Nat.zero_lt_one
    (ι_mem_grading_one m) hu, awayLift_chartEval m g hu, ← Category.assoc]
  congr 1
  have h1 : CommRingCat.ofHom (g.appTop.hom.comp
      (Scheme.ΓSpecIso (.of (Away (grading R M) (ι R M m)))).inv.hom) =
      (Scheme.ΓSpecIso (.of (Away (grading R M) (ι R M m)))).inv ≫ g.appTop := rfl
  rw [h1, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
  simp

private theorem exists_basisProjComparison_inv_eq {I : Type u}
    [gradedRing : GradedRing (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)]
    (b : Module.Basis I R M) :
    ∃ (g : MvPolynomial.homogeneousSubmodule I R →+*ᵍ
        TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
      (hg : HomogeneousIdeal.irrelevant (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ≤
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule I R)).map g),
      (∀ k, g (MvPolynomial.X k) = ι R M (b k)) ∧
        (HodgeAtoms.basisProjComparison.{0, u} R M I (gradedRing := gradedRing) b).inv =
          Proj.map g hg := by
  let g : MvPolynomial.homogeneousSubmodule I R →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R M :=
    ⟨(SymmetricAlgebra.equivMvPolynomial b).symm.toRingEquiv.toRingHom, fun h =>
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b _ _).1 (by
        simpa [← MvPolynomial.mem_homogeneousSubmodule] using h)⟩
  refine ⟨g, HomogeneousIdeal.irrelevant_le_map_of_surjective g
    (SymmetricAlgebra.equivMvPolynomial b).symm.surjective,
    fun k => SymmetricAlgebra.equivMvPolynomial_symm_X b k, ?_⟩
  exact Proj.mapIso_inv _ _ _ _

/-- The map from the affine projective bundle of `M` to the projective space of a basis of `M`. -/
private noncomputable def coordMap {I : Type u} (b : Module.Basis I R M) :
    affineProjectiveBundle R M ⟶ Proj (MvPolynomial.homogeneousSubmodule I R) :=
  (HodgeAtoms.basisProjComparison.{0, u} R M I
    (gradedRing := (inferInstance : GradedRing (grading R M))) b).inv

private theorem exists_coordMap_eq {I : Type u} (b : Module.Basis I R M) :
    ∃ (g : MvPolynomial.homogeneousSubmodule I R →+*ᵍ grading R M)
      (hg : HomogeneousIdeal.irrelevant (grading R M) ≤
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule I R)).map g),
      (∀ k, g (MvPolynomial.X k) = ι R M (b k)) ∧ coordMap b = Proj.map g hg :=
  exists_basisProjComparison_inv_eq
    (gradedRing := (inferInstance : GradedRing (grading R M))) b

private theorem coordMap_preimage_basicOpen {I : Type u} (b : Module.Basis I R M) (i : I) :
    coordMap b ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i) =
      Proj.basicOpen (grading R M) (ι R M (b i)) := by
  obtain ⟨g, hg, hgX, hinv⟩ := exists_coordMap_eq b
  rw [hinv]
  exact (Proj.map_preimage_basicOpen g hg _).trans
    (congrArg (Proj.basicOpen (grading R M)) (hgX i))

private theorem hasCoordinates_basis {I : Type u} (b : Module.Basis I R M)
    (ψ : SymmetricAlgebra R M →+* Γ(Z, ⊤))
    (hψ : (HomogeneousIdeal.irrelevant (grading R M)).toIdeal.map ψ = ⊤) (i : I)
    (h1 : ψ (ι R M (b i)) = 1) :
    HasCoordinates (Proj.fromOfGlobalSections (grading R M) ψ hψ ≫ coordMap b) i
      (fun k => ψ (ι R M (b k))) := by
  obtain ⟨g, hg, hgX, hinv⟩ := exists_coordMap_eq b
  rw [hinv, Proj.fromOfGlobalSections_map g hg ψ hψ]
  have hX (k : I) : (ψ.comp g.toRingHom) (MvPolynomial.X k) = ψ (ι R M (b k)) :=
    congrArg ψ (hgX k)
  have key := hasCoordinates_fromOfGlobalSections (ψ.comp g.toRingHom) (by
    apply top_unique
    rw [← hψ, ← Ideal.map_map]
    exact Ideal.map_mono ((SetLike.coe_subset_coe).mpr hg)) i ((hX i).trans h1)
  simpa only [hX] using key

end Charts

section Segre

variable {R M N P : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {Z : Scheme.{u}}

private theorem chartRingMap_tmul (m m' : M) (n n' : N) :
    chartRingMap R M N m n (ι R (M ⊗[R] N) (m' ⊗ₜ[R] n')) =
      (chartCoordinateMaps R M N m n).1 (ι R M m') *
        (chartCoordinateMaps R M N m n).2 (ι R N n') := by
  simp [chartRingMap, gradedSegreMap, hironakaGradedLift_apply, tensorGenerators]
  let _ : Algebra R Γ((affineProductCover R M N).X ⟨m, n⟩, ⊤) :=
    ((chartCoordinateMaps R M N m n).1.comp (algebraMap R (SymmetricAlgebra R M))).toAlgebra
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

private theorem affineProductCover_f_fst (m : M) (n : N) :
    (affineProductCover R M N).f ⟨m, n⟩ ≫
        pullback.fst (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N) =
      pullback.fst
        (Proj.awayι (grading R M) (ι R M m) (ι_mem_grading_one m) Nat.zero_lt_one ≫
          affineProjectiveBundle.π R M)
        (Proj.awayι (grading R N) (ι R N n) (ι_mem_grading_one n) Nat.zero_lt_one ≫
          affineProjectiveBundle.π R N) ≫
        Proj.awayι (grading R M) (ι R M m) (ι_mem_grading_one m) Nat.zero_lt_one := by
  dsimp only [affineProductCover]
  change (pullback.map _ _ _ _ (𝟙 _) _ (𝟙 _) (by simp) (by simp) ≫
    pullback.map _ _ _ _ _ (𝟙 _) (𝟙 _) (by simp) (by simp)) ≫ pullback.fst _ _ = _
  simp
  rfl

private theorem affineProductCover_f_snd (m : M) (n : N) :
    (affineProductCover R M N).f ⟨m, n⟩ ≫
        pullback.snd (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N) =
      pullback.snd
        (Proj.awayι (grading R M) (ι R M m) (ι_mem_grading_one m) Nat.zero_lt_one ≫
          affineProjectiveBundle.π R M)
        (Proj.awayι (grading R N) (ι R N n) (ι_mem_grading_one n) Nat.zero_lt_one ≫
          affineProjectiveBundle.π R N) ≫
        Proj.awayι (grading R N) (ι R N n) (ι_mem_grading_one n) Nat.zero_lt_one := by
  dsimp only [affineProductCover]
  change (pullback.map _ _ _ _ (𝟙 _) _ (𝟙 _) (by simp) (by simp) ≫
    pullback.map _ _ _ _ _ (𝟙 _) (𝟙 _) (by simp) (by simp)) ≫ pullback.snd _ _ = _
  simp
  rfl

private theorem comp_eq_comp_of_fac {C : Type*} [Category C] {Z W Q X Y : C} {s : Z ⟶ W}
    {f : W ⟶ X} {q : X ⟶ Y} {c : W ⟶ Q} {j : Q ⟶ Y} {u : Z ⟶ Q} (h : f ≫ q = c ≫ j)
    (hs : s ≫ c = u) : u ≫ j = (s ≫ f) ≫ q := by
  rw [← hs, Category.assoc, Category.assoc, h]

/-- **Coordinates of the affine Segre map.** Let `M`, `N` have bases `bM`, `bN`, and let `P` have a
basis `bP` indexed by pairs with `t (bP (k, l)) = bM k ⊗ bN l`. If the two components of
`a : Z ⟶ P(M) × P(N)` factor through the charts of `bM i` and `bN j`, with coordinates `α` and `β`,
then `a` followed by the Segre map lands in the chart of `(i, j)`, with coordinates `α k * β l`. -/
private theorem exists_hasCoordinates_affineSegreMorphism {I J : Type u} (bM : Module.Basis I R M)
    (bN : Module.Basis J R N) (bP : Module.Basis (I × J) R P) (t : P →ₗ[R] M ⊗[R] N)
    (ht : Submodule.span R (Set.range t) = ⊤) (hbP : ∀ p, t (bP p) = bM p.1 ⊗ₜ[R] bN p.2)
    (a : Z ⟶ pullback (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N)) (p : I × J)
    (u : Z ⟶ Spec (.of (Away (grading R M) (ι R M (bM p.1)))))
    (v : Z ⟶ Spec (.of (Away (grading R N) (ι R N (bN p.2)))))
    (hu : a ≫ pullback.fst _ _ = u ≫ Proj.awayι (grading R M) (ι R M (bM p.1))
      (ι_mem_grading_one _) Nat.zero_lt_one)
    (hv : a ≫ pullback.snd _ _ = v ≫ Proj.awayι (grading R N) (ι R N (bN p.2))
      (ι_mem_grading_one _) Nat.zero_lt_one) :
    ∃ (α : I → Γ(Z, ⊤)) (β : J → Γ(Z, ⊤)),
      HasCoordinates ((a ≫ pullback.fst _ _) ≫ coordMap bM) p.1 α ∧
      HasCoordinates ((a ≫ pullback.snd _ _) ≫ coordMap bN) p.2 β ∧
      HasCoordinates ((a ≫ affineSegreMorphism R M N ≫
          affineProjectiveBundle.map (RingHom.id R) t ht) ≫ coordMap bP) p
        (fun q => α q.1 * β q.2) := by
  refine ⟨fun k => chartEval (bM p.1) u (ι R M (bM k)),
    fun l => chartEval (bN p.2) v (ι R N (bN l)), ?_, ?_, ?_⟩
  · rw [hu, comp_awayι_eq_fromOfGlobalSections]
    exact hasCoordinates_basis bM _ _ p.1 (chartEval_self _ u)
  · rw [hv, comp_awayι_eq_fromOfGlobalSections]
    exact hasCoordinates_basis bN _ _ p.2 (chartEval_self _ v)
  let p' := Proj.awayι (grading R M) (ι R M (bM p.1)) (ι_mem_grading_one _) Nat.zero_lt_one ≫
    affineProjectiveBundle.π R M
  let q' := Proj.awayι (grading R N) (ι R N (bN p.2)) (ι_mem_grading_one _) Nat.zero_lt_one ≫
    affineProjectiveBundle.π R N
  have huv : u ≫ p' = v ≫ q' := by
    dsimp only [p', q']
    rw [← Category.assoc, ← Category.assoc, ← hu, ← hv, Category.assoc, Category.assoc,
      pullback.condition]
  let s : Z ⟶ (affineProductCover R M N).X ⟨bM p.1, bN p.2⟩ := pullback.lift u v huv
  have hs1 : s ≫ pullback.fst p' q' = u := pullback.lift_fst _ _ _
  have hs2 : s ≫ pullback.snd p' q' = v := pullback.lift_snd _ _ _
  have ha : a = s ≫ (affineProductCover R M N).f ⟨bM p.1, bN p.2⟩ := by
    apply pullback.hom_ext
    · exact hu.trans (comp_eq_comp_of_fac (affineProductCover_f_fst (bM p.1) (bN p.2)) hs1)
    · exact hv.trans (comp_eq_comp_of_fac (affineProductCover_f_snd (bM p.1) (bN p.2)) hs2)
  have hglue : (affineProductCover R M N).f ⟨bM p.1, bN p.2⟩ ≫ affineSegreMorphism R M N =
      affineChartSegre R M N (bM p.1) (bN p.2) :=
    (affineProductCover R M N).ι_glueMorphisms
      (fun x => affineChartSegre R M N x.1 x.2) (affine_chart_compatibility R M N)
      ⟨bM p.1, bN p.2⟩
  have hc1 (x : SymmetricAlgebra R M) :
      s.appTop.hom ((chartCoordinateMaps R M N (bM p.1) (bN p.2)).1 x) =
        chartEval (bM p.1) u x :=
    (chartEval_comp (bM p.1) s (pullback.fst p' q') x).symm.trans
      (congrArg (fun k => chartEval (bM p.1) k x) hs1)
  have hc2 (x : SymmetricAlgebra R N) :
      s.appTop.hom ((chartCoordinateMaps R M N (bM p.1) (bN p.2)).2 x) =
        chartEval (bN p.2) v x :=
    (chartEval_comp (bN p.2) s (pullback.snd p' q') x).symm.trans
      (congrArg (fun k => chartEval (bN p.2) k x) hs2)
  let θ : SymmetricAlgebra R P →+* Γ(Z, ⊤) :=
    (s.appTop.hom.comp (chartRingMap R M N (bM p.1) (bN p.2))).comp
      (hironakaGradedMap (RingHom.id R) t).toRingHom
  have hθ (q : I × J) : θ (ι R P (bP q)) =
      chartEval (bM p.1) u (ι R M (bM q.1)) * chartEval (bN p.2) v (ι R N (bN q.2)) := by
    have h1 : (hironakaGradedMap (RingHom.id R) t).toRingHom (ι R P (bP q)) =
        ι R (M ⊗[R] N) (bM q.1 ⊗ₜ[R] bN q.2) :=
      (gradedMap_ι (RingHom.id R) t (bP q)).trans (congrArg _ (hbP q))
    change s.appTop.hom (chartRingMap R M N (bM p.1) (bN p.2)
      ((hironakaGradedMap (RingHom.id R) t).toRingHom (ι R P (bP q)))) = _
    rw [h1, chartRingMap_tmul, map_mul, hc1, hc2]
  have hθ1 : θ (ι R P (bP p)) = 1 := by
    rw [hθ, chartEval_self, chartEval_self, mul_one]
  have hmap : a ≫ affineSegreMorphism R M N ≫ affineProjectiveBundle.map (RingHom.id R) t ht =
      Proj.fromOfGlobalSections (grading R P) θ
        (Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.map_irrelevant_eq_top_of_isUnit
          (grading R P) θ Nat.zero_lt_one (ι_mem_grading_one (bP p))
          (hθ1.symm ▸ isUnit_one)) := by
    rw [ha, Category.assoc, reassoc_of% hglue, affineChartSegre, affineProjectiveBundle.map,
      Proj.fromOfGlobalSections_map, Proj.fromOfGlobalSections_naturality]
    rfl
  rw [hmap]
  simpa only [hθ] using hasCoordinates_basis bP θ _ p hθ1

end Segre

section Restrict

variable {A : Type u} [CommRing A] {I : Type u} {X : Scheme.{u}}

private theorem HasCoordinates.le_preimage
    {x : X ⟶ Proj (MvPolynomial.homogeneousSubmodule I A)} {V : X.Opens} {i : I}
    {a : I → Γ(V.toScheme, ⊤)} (h : HasCoordinates (V.ι ≫ x) i a) :
    V ≤ x ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule I A) (MvPolynomial.X i) :=
  fun z hz => h.choose (show (⟨z, hz⟩ : V) ∈ (⊤ : V.toScheme.Opens) from trivial)

private theorem HasCoordinates.appLE_eq
    {x : X ⟶ Proj (MvPolynomial.homogeneousSubmodule I A)} {V : X.Opens} {i : I}
    {a : I → Γ(V.toScheme, ⊤)} (h : HasCoordinates (V.ι ≫ x) i a)
    (hV : V ≤ x ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule I A) (MvPolynomial.X i))
    (k : I) :
    V.topIso.inv (x.appLE _ V hV (Proj.awayToSection (MvPolynomial.homogeneousSubmodule I A)
      (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i k))) = a k := by
  have hU : ⊤ ≤ V.ι ⁻¹ᵁ V := by simp
  have hι : V.ι.appLE V ⊤ hU = V.topIso.inv := by
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have hcomp := Scheme.Hom.appLE_comp_appLE V.ι x
    (Proj.basicOpen (MvPolynomial.homogeneousSubmodule I A) (MvPolynomial.X i)) V ⊤ hV hU
  rw [hι] at hcomp
  exact (ConcreteCategory.congr_hom hcomp _).trans (h.choose_spec k)

end Restrict

section General

variable {R M N P : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

private theorem exists_lift_chart {I : Type u} (b : Module.Basis I R M) (i : I) {Z Y : Scheme.{u}}
    (z : Z ⟶ Y) (c : affineProjectiveBundle R M ⟶ Y) (hiso : IsIso c)
    (x : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule I R)) (hc : c ≫ x = coordMap b)
    (hz : ⊤ ≤ (z ≫ x) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i)) :
    ∃ u : Z ⟶ Spec (.of (Away (grading R M) (ι R M (b i)))),
      (u ≫ Proj.awayι (grading R M) (ι R M (b i)) (ι_mem_grading_one _) Nat.zero_lt_one) ≫ c =
        z := by
  let w : Z ⟶ Proj (grading R M) := z ≫ inv c
  have hw : w ≫ c = z := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hwz : z ≫ x = w ≫ coordMap b := by
    rw [← hc, ← Category.assoc]
    exact congrArg (fun k => k ≫ x) hw.symm
  rw [hwz] at hz
  have hr : Set.range w ⊆ Set.range (Proj.awayι (grading R M) (ι R M (b i))
      (ι_mem_grading_one _) Nat.zero_lt_one) := by
    rintro _ ⟨d, rfl⟩
    have hd : w d ∈ coordMap b ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i) :=
      hz (show d ∈ (⊤ : Z.Opens) from trivial)
    rw [coordMap_preimage_basicOpen] at hd
    have hc : w d ∈ (Proj.awayι (grading R M) (ι R M (b i))
        (ι_mem_grading_one _) Nat.zero_lt_one).opensRange := by
      rw [Proj.opensRange_awayι]
      exact hd
    exact hc
  exact ⟨IsOpenImmersion.lift _ w hr, by rw [IsOpenImmersion.lift_fac, hw]⟩

/-- **Coordinates of the Segre map of two bundles.** Let `PF`, `PG`, `PFG` be schemes which are
identified, by `cF`, `cG`, `cFG`, with the projective bundles of modules with bases, over a base `B`.
If `seg : PF ×_B PG ⟶ PFG` is given on these charts by the affine Segre map, then the
coordinate twisting sheaf of `PFG` pulls back along `seg` to the tensor product of the coordinate
twisting sheaves of `PF` and `PG`. -/
private theorem nonempty_pullback_twist_iso_of_charts {I J : Type u} (bM : Module.Basis I R M)
    (bN : Module.Basis J R N) (bP : Module.Basis (I × J) R P) (t : P →ₗ[R] M ⊗[R] N)
    (ht : Submodule.span R (Set.range t) = ⊤) (hbP : ∀ p, t (bP p) = bM p.1 ⊗ₜ[R] bN p.2)
    {B PF PG PFG : Scheme.{u}} (cF : affineProjectiveBundle R M ⟶ PF)
    (cG : affineProjectiveBundle R N ⟶ PG) (cFG : affineProjectiveBundle R P ⟶ PFG)
    (hcF : IsIso cF) (hcG : IsIso cG) (πF : PF ⟶ B) (πG : PG ⟶ B)
    (o : Spec (CommRingCat.of R) ⟶ B) (ho : Mono o)
    (hπF : cF ≫ πF = affineProjectiveBundle.π R M ≫ o)
    (hπG : cG ≫ πG = affineProjectiveBundle.π R N ≫ o)
    (x : PF ⟶ Proj (MvPolynomial.homogeneousSubmodule I R)) (hx : cF ≫ x = coordMap bM)
    (y : PG ⟶ Proj (MvPolynomial.homogeneousSubmodule J R)) (hy : cG ≫ y = coordMap bN)
    (h : PFG ⟶ Proj (MvPolynomial.homogeneousSubmodule (I × J) R)) (hh : cFG ≫ h = coordMap bP)
    (seg : pullback πF πG ⟶ PFG)
    (hseg : ∀ {Z : Scheme.{u}} (z : Z ⟶ pullback πF πG)
      (a : Z ⟶ pullback (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N)),
      z ≫ pullback.fst _ _ = (a ≫ pullback.fst _ _) ≫ cF →
      z ≫ pullback.snd _ _ = (a ≫ pullback.snd _ _) ≫ cG →
      z ≫ seg = a ≫ affineSegreMorphism R M N ≫
        affineProjectiveBundle.map (RingHom.id R) t ht ≫ cFG) :
    Nonempty ((Scheme.Modules.pullback (seg ≫ h)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (I × J) R) 1) ≅
      (Scheme.Modules.pullback (pullback.fst πF πG ≫ x)).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I R) 1) ⊗
        (Scheme.Modules.pullback (pullback.snd πF πG ≫ y)).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule J R) 1)) := by
  have key (p : I × J) (V : (pullback πF πG).Opens)
      (hVx : V ≤ (pullback.fst πF πG ≫ x) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X p.1))
      (hVy : V ≤ (pullback.snd πF πG ≫ y) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule J R) (MvPolynomial.X p.2)) :
      ∃ (α : I → Γ(V.toScheme, ⊤)) (β : J → Γ(V.toScheme, ⊤)),
        HasCoordinates (V.ι ≫ pullback.fst πF πG ≫ x) p.1 α ∧
          HasCoordinates (V.ι ≫ pullback.snd πF πG ≫ y) p.2 β ∧
            HasCoordinates (V.ι ≫ seg ≫ h) p (fun q => α q.1 * β q.2) := by
    obtain ⟨u, hu⟩ := exists_lift_chart bM p.1 (V.ι ≫ pullback.fst πF πG) cF hcF x hx
      (fun z _ => hVx z.2)
    obtain ⟨v, hv⟩ := exists_lift_chart bN p.2 (V.ι ≫ pullback.snd πF πG) cG hcG y hy
      (fun z _ => hVy z.2)
    have hcond : (u ≫ Proj.awayι (grading R M) (ι R M (bM p.1)) (ι_mem_grading_one _)
          Nat.zero_lt_one) ≫ affineProjectiveBundle.π R M =
        (v ≫ Proj.awayι (grading R N) (ι R N (bN p.2)) (ι_mem_grading_one _)
          Nat.zero_lt_one) ≫ affineProjectiveBundle.π R N := by
      rw [← cancel_mono o, Category.assoc, ← hπF, Category.assoc _ (affineProjectiveBundle.π R N),
        ← hπG, ← Category.assoc, hu, ← Category.assoc, hv, Category.assoc, Category.assoc,
        pullback.condition]
    let a : V.toScheme ⟶ pullback (affineProjectiveBundle.π R M) (affineProjectiveBundle.π R N) :=
      pullback.lift _ _ hcond
    have ha1 : a ≫ pullback.fst _ _ = _ := pullback.lift_fst _ _ hcond
    have ha2 : a ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ hcond
    obtain ⟨α, β, h1, h2, h3⟩ :=
      exists_hasCoordinates_affineSegreMorphism bM bN bP t ht hbP a p u v ha1 ha2
    have hs := hseg V.ι a (by rw [ha1]; exact hu.symm) (by rw [ha2]; exact hv.symm)
    refine ⟨α, β, ?_, ?_, ?_⟩
    · have e : V.ι ≫ pullback.fst πF πG ≫ x = (a ≫ pullback.fst _ _) ≫ coordMap bM := by
        rw [ha1, ← hx, ← Category.assoc, ← hu, Category.assoc]
      rw [e]
      exact h1
    · have e : V.ι ≫ pullback.snd πF πG ≫ y = (a ≫ pullback.snd _ _) ≫ coordMap bN := by
        rw [ha2, ← hy, ← Category.assoc, ← hv, Category.assoc]
      rw [e]
      exact h2
    · have e : V.ι ≫ seg ≫ h = (a ≫ affineSegreMorphism R M N ≫
          affineProjectiveBundle.map (RingHom.id R) t ht) ≫ coordMap bP := by
        rw [← hh, ← Category.assoc, hs]
        simp only [Category.assoc]
      rw [e]
      exact h3
  refine nonempty_pullback_twist_iso_of_ratios _ _ _ (fun p => ?_) (fun p q => ?_)
  · obtain ⟨α, β, -, -, h3⟩ := key p _ inf_le_left inf_le_right
    exact h3.le_preimage
  · obtain ⟨α, β, h1, h2, h3⟩ := key p _ inf_le_left inf_le_right
    apply (ConcreteCategory.bijective_of_isIso (Scheme.Opens.topIso _).inv).injective
    rw [map_mul]
    exact (h3.appLE_eq _ q).trans
      (congrArg₂ (· * ·) (h1.appLE_eq _ q.1) (h2.appLE_eq _ q.2)).symm

end General

section Relative

variable {T : Scheme.{u}} [IsAffine T]

/-- The affine open `T` of an affine scheme `T`. -/
private abbrev topAffine (T : Scheme.{u}) [IsAffine T] : T.affineOpens := ⟨⊤, isAffineOpen_top T⟩

/-- The inclusion into `P(F)` of its piece over the whole of an affine scheme `T`. -/
private noncomputable def topChart (F : T.Modules) [F.IsQuasicoherent] :
    affineProjectiveBundle Γ(T, ⊤) Γ(F, ⊤) ⟶ F.projectiveBundle :=
  (projectiveBundleGluingData F).cover.f (topAffine T)

private theorem isIso_topChart (F : T.Modules) [F.IsQuasicoherent] : IsIso (topChart F) :=
  HodgeAtoms.projectiveBundle_topChart_isIso T F

private theorem topChart_comp_basisComparison_inv (F : T.Modules) [F.IsQuasicoherent] {I : Type u}
    (b : Module.Basis I Γ(T, ⊤) Γ(F, ⊤)) :
    topChart F ≫ (affineBundleBasisComparison T F I b).inv = coordMap b :=
  (Iso.comp_inv_eq _).2 ((Iso.eq_inv_comp _).2 (affineBundleBasisComparison_hom_eq F I b).symm)

private theorem topChart_comp_π (F : T.Modules) [F.IsQuasicoherent] :
    topChart F ≫ F.projectiveBundleπ = affineProjectiveBundle.π Γ(T, ⊤) Γ(F, ⊤) ≫
      (affineOpens_isAffineOpen (topAffine T)).isoSpec.inv ≫ (⊤ : T.Opens).ι :=
  (projectiveBundleGluingData F).ι_toBase (topAffine T)

/-- **The Segre embedding pulls `𝒪(1)` back to `𝒪(1) ⊠ 𝒪(1)`.** Let `T` be affine and let `F`, `G`
be quasi-coherent of finite type with bases `bF`, `bG` of global sections; give `F ⊗ G` the basis
of the products. In the resulting coordinates the relative Segre embedding
`P(F) ×_T P(G) ⟶ P(F ⊗ G)` pulls the twisting sheaf `𝒪(1)` back to the tensor product of the
twisting sheaves pulled back from the two factors. -/
theorem relativeSegreEmbedding_pullback_twistingSheaf (F G : T.Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent]
    [SheafOfModules.IsFiniteType.{u} F] [SheafOfModules.IsFiniteType.{u} G]
    {I J : Type u} (bF : Module.Basis I Γ(T, ⊤) Γ(F, ⊤)) (bG : Module.Basis J Γ(T, ⊤) Γ(G, ⊤)) :
    Nonempty ((Scheme.Modules.pullback ((relativeSegreEmbedding T F G).val ≫
        (affineBundleBasisComparison T (F ⊗ G) (I × J) ((bF.tensorProduct bG).map
          (LinearEquiv.ofBijective (sectionsTensorMap T F G ⊤)
            (sections_tensor_bijective T F G ⟨⊤, isAffineOpen_top T⟩)))).inv)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (I × J) Γ(T, ⊤)) 1) ≅
      (Scheme.Modules.pullback (pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫
          (affineBundleBasisComparison T F I bF).inv)).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I Γ(T, ⊤)) 1) ⊗
        (Scheme.Modules.pullback (pullback.snd F.projectiveBundleπ G.projectiveBundleπ ≫
          (affineBundleBasisComparison T G J bG).inv)).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule J Γ(T, ⊤)) 1)) := by
  let t := LinearEquiv.ofBijective (sectionsTensorMap T F G ⊤)
    (sections_tensor_bijective T F G ⟨⊤, isAffineOpen_top T⟩)
  let bFG : Module.Basis (I × J) Γ(T, ⊤) Γ(F ⊗ G, ⊤) := (bF.tensorProduct bG).map t
  have ht : Submodule.span Γ(T, ⊤) (Set.range t.symm.toLinearMap) = ⊤ := by
    have hr : Set.range t.symm.toLinearMap = Set.univ := Set.range_eq_univ.mpr t.symm.surjective
    rw [hr]
    exact Submodule.span_univ
  have hbFG (p : I × J) : t.symm.toLinearMap (bFG p) = bF p.1 ⊗ₜ[Γ(T, ⊤)] bG p.2 := by
    refine (t.symm_apply_apply _).trans ?_
    exact Module.Basis.tensorProduct_apply' bF bG p
  exact nonempty_pullback_twist_iso_of_charts bF bG bFG t.symm.toLinearMap ht hbFG
    (topChart F) (topChart G) (topChart (F ⊗ G)) (isIso_topChart F) (isIso_topChart G)
    F.projectiveBundleπ G.projectiveBundleπ
    ((affineOpens_isAffineOpen (topAffine T)).isoSpec.inv ≫ (⊤ : T.Opens).ι) inferInstance
    (topChart_comp_π F) (topChart_comp_π G)
    (affineBundleBasisComparison T F I bF).inv (topChart_comp_basisComparison_inv F bF)
    (affineBundleBasisComparison T G J bG).inv (topChart_comp_basisComparison_inv G bG)
    (affineBundleBasisComparison T (F ⊗ G) (I × J) bFG).inv
    (topChart_comp_basisComparison_inv (F ⊗ G) bFG)
    (relativeSegreEmbedding T F G).val
    (fun z a h₁ h₂ => comp_relativeSegreEmbedding_eq T F G (topAffine T) z a h₁ h₂ ht)

end Relative

end HodgeAtoms.RelativeSegre
