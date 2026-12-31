module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal_public.gradedStructureMap_coequifibered
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading.extended_rees_special_fibre_associated_graded
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading.extended_rees_special_fibre_pure_dimension
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal (gradedStructureMap gradedStructureMap_coequifibered)

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency.types false in
/-- Pure dimension of the normal cone of a closed subscheme of a smooth, pure-dimensional
scheme over a field, together with local finiteness of type of its projection. -/
theorem schemeNormalCone_pureDimension_aux {k : Type u} [Field k] {W P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (i : W ⟶ P) [IsClosedImmersion i] (d : ℕ)
    (hP : IsPureDimensional d P) :
    IsPureDimensional d i.normalCone ∧ LocallyOfFiniteType (i.normalConeToBase ≫ i ≫ p) := by
  have affineCone {R : Type u} [CommRing R] [Algebra k R]
      [Algebra.FiniteType k R] (J : Ideal R)
      (hR : IsPureDimensional d (PrimeSpectrum R)) :
      Algebra.FiniteType R J.AssociatedGraded ∧
        IsPureDimensional d (PrimeSpectrum J.AssociatedGraded) := by
    let t : extendedReesAlgebra J := ⟨LaurentPolynomial.T 1, by
      intro m
      rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with hm
      · subst m
        simp
      · exact Ideal.zero_mem _⟩
    obtain ⟨e, he⟩ := extendedReesAlgebra.specialFibre_associatedGraded J t rfl
    have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
    have : Algebra.FiniteType R (extendedReesAlgebra J) :=
      extendedReesAlgebra.finiteType J (IsNoetherian.noetherian J)
    have : Algebra.FiniteType R (extendedReesAlgebra J ⧸ Ideal.span {t}) :=
      Algebra.FiniteType.trans ‹Algebra.FiniteType R (extendedReesAlgebra J)› inferInstance
    have hcomm : ∀ r : R, e.toFun (algebraMap R J.AssociatedGraded r) =
        algebraMap R (extendedReesAlgebra J ⧸ Ideal.span {t}) r := fun r => by
      rw [← Ideal.AssociatedGraded.mk_zero ⟨r, J.mem_pow_zero r⟩]
      exact he 0 ⟨r, J.mem_pow_zero r⟩ (algebraMap R (extendedReesAlgebra J) r) (by
        change LaurentPolynomial.C r = LaurentPolynomial.C r * LaurentPolynomial.T 0
        rw [LaurentPolynomial.T_zero, mul_one])
    let eAlg : J.AssociatedGraded ≃ₐ[R] (extendedReesAlgebra J ⧸ Ideal.span {t}) :=
      { e with
        map_smul' := fun r x => by
          have hmul : e.toFun (algebraMap R J.AssociatedGraded r * x) =
              e.toFun (algebraMap R J.AssociatedGraded r) * e.toFun x :=
            map_mul e _ _
          simp only [Algebra.smul_def, hmul, hcomm r]
          exact (Algebra.smul_def r (e.toFun x)).symm }
    exact ⟨.of_surjective eAlg.symm.toAlgHom eAlg.symm.surjective,
      (PrimeSpectrum.homeomorphOfRingEquiv e).isPureDimensional_iff.mpr
        (extendedReesAlgebra.specialFibre_isPureDimensional (k := k) J t rfl hR)⟩
  let D := Scheme.AffineZariskiSite.relativeGluingData
    (gradedStructureMap_coequifibered i.ker)
  let 𝒰 := D.cover
  have chartMap (a : 𝒰.I₀) :
      𝒰.f a ≫ D.toBase =
        Spec.map (CommRingCat.ofHom
          (algebraMap Γ(P, a.1) (i.ker.ideal a).AssociatedGraded)) ≫ a.2.fromSpec := by
    calc
      _ = D.natTrans.app a ≫ a.1.ι := D.ι_toBase a
      _ = _ := by
        change (Spec.map (CommRingCat.ofHom _) ≫ a.2.isoSpec.inv) ≫ a.1.ι = _
        rw [Category.assoc, a.2.isoSpec_inv_ι]
        rfl
  have chart (a : 𝒰.I₀) :
      LocallyOfFiniteType (𝒰.f a ≫ D.toBase ≫ p) ∧ IsPureDimensional d (𝒰.X a) := by
    let R := Γ(P, a.1)
    let J := i.ker.ideal a
    obtain ⟨ρ, hρ : Spec.map ρ = _⟩ := Spec.homEquiv.symm.surjective (a.2.fromSpec ≫ p)
    let : Algebra k R := ρ.hom.toAlgebra
    have hρft : LocallyOfFiniteType (Spec.map ρ) := by
      rw [hρ]
      infer_instance
    have : Algebra.FiniteType k R := HasRingHomProperty.Spec_iff.mp hρft
    have hR : IsPureDimensional d (PrimeSpectrum R) :=
      hP.of_isOpenEmbedding
        (fun Z hZ _ hO hZO =>
          TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType p hZ.1
            (isClosed_of_mem_irreducibleComponents Z hZ) hO hZO)
        a.2.fromSpec.isOpenEmbedding
    obtain ⟨hft, hd⟩ := affineCone J hR
    refine ⟨?_, hd⟩
    let α : R ⟶ CommRingCat.of J.AssociatedGraded := CommRingCat.ofHom
      (algebraMap R J.AssociatedGraded)
    have heq : 𝒰.f a ≫ D.toBase ≫ p = Spec.map (ρ ≫ α) := by
      have hmap : 𝒰.f a ≫ D.toBase = Spec.map α ≫ a.2.fromSpec := chartMap a
      calc
        _ = (𝒰.f a ≫ D.toBase) ≫ p := (Category.assoc _ _ _).symm
        _ = (Spec.map α ≫ a.2.fromSpec) ≫ p :=
          congrArg (fun f : 𝒰.X a ⟶ P => f ≫ p) hmap
        _ = Spec.map α ≫ a.2.fromSpec ≫ p := Category.assoc _ _ _
        _ = _ := by rw [← hρ, Spec.map_comp]
    have hα : α.hom.FiniteType :=
      (RingHom.finiteType_algebraMap (A := R) (B := J.AssociatedGraded)).mpr hft
    rw [heq]
    exact HasRingHomProperty.Spec_iff.mpr (hα.comp (HasRingHomProperty.Spec_iff.mp hρft))
  have chartFactors (a : 𝒰.I₀) : ∃ q : 𝒰.X a ⟶ W, q ≫ i = 𝒰.f a ≫ D.toBase := by
    let b : P.affineOpens := a
    let R := Γ(P, b.1)
    let J := i.ker.ideal b
    let σ : CommRingCat.of (R ⧸ J) ⟶ CommRingCat.of J.AssociatedGraded :=
      CommRingCat.ofHom (algebraMap (R ⧸ J) J.AssociatedGraded)
    let τ : R ⟶ CommRingCat.of (R ⧸ J) := CommRingCat.ofHom (Ideal.Quotient.mk J)
    let q : 𝒰.X a ⟶ W := Spec.map σ ≫ i.ker.subschemeCover.f b ≫ inv i.toImage
    refine ⟨q, ?_⟩
    have hi : inv i.toImage ≫ i = i.ker.subschemeι := by
      rw [IsIso.inv_comp_eq]
      exact i.toImage_imageι.symm
    have hτ : i.ker.subschemeCover.f b ≫ i.ker.subschemeι = Spec.map τ ≫ b.2.fromSpec :=
      (i.ker.subschemeCover_map_subschemeι b).trans (i.ker.glueDataObjι_ι b)
    have hστ : τ ≫ σ = CommRingCat.ofHom (algebraMap R J.AssociatedGraded) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      exact Ideal.AssociatedGraded.algebraMap_quotient_mk (I := J) r
    have hq : q ≫ i = Spec.map (τ ≫ σ) ≫ b.2.fromSpec := by
      calc
        q ≫ i = Spec.map σ ≫ (i.ker.subschemeCover.f b ≫ i.ker.subschemeι) := by
          simp only [q, Category.assoc, hi]
          rfl
        _ = Spec.map σ ≫ Spec.map τ ≫ b.2.fromSpec := congrArg (Spec.map σ ≫ ·) hτ
        _ = Spec.map (τ ≫ σ) ≫ b.2.fromSpec := by rw [Spec.map_comp, Category.assoc]
    exact hq.trans ((congrArg (fun f => Spec.map f ≫ b.2.fromSpec) hστ).trans (chartMap a).symm)
  let (a : 𝒰.I₀) : IsAffine (𝒰.X a) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (i.ker.ideal a).AssociatedGraded)))
  have : LocallyOfFiniteType (D.toBase ≫ p) :=
    HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType) 𝒰 fun a =>
      (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp (chart a).1
  let π : (pullback D.toBase i : Scheme) ⟶ D.glued := pullback.fst _ _
  let g := π ≫ (D.toBase ≫ p)
  have : LocallyOfFiniteType g := inferInstance
  let 𝒱 := Scheme.Pullback.openCoverOfLeft 𝒰 D.toBase i
  refine ⟨(asIso (normalConeAmbientGluingIso i).hom.left).hom.homeomorph.isPureDimensional_iff.mpr ?_, ?_⟩
  · refine (isPureDimensional_iff_forall_of_isOpenEmbedding
      (fun Z hZ _ hO hZO =>
        TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType g hZ.1
          (isClosed_of_mem_irreducibleComponents Z hZ) hO hZO)
      (fun a => 𝒱.f a) (fun a => (𝒱.f a).isOpenEmbedding)
      (fun x => (𝒱.exists_eq x).imp fun _ => id)).mpr ?_
    intro a
    obtain ⟨q, hq⟩ := chartFactors a
    change IsPureDimensional d (pullback (𝒰.f a ≫ D.toBase) i : Scheme)
    rw [← hq]
    exact (asIso (pullback.fst (q ≫ i) i)).hom.homeomorph.isPureDimensional_iff.mpr
      (chart a).2
  · -- finite type of `C_{W/P} ⟶ P ⟶ Spec k`
    let e : i.normalCone ⟶ pullback D.toBase i := (normalConeAmbientGluingIso i).hom.left
    have he : e ≫ pullback.snd D.toBase i = i.normalConeToBase :=
      Over.w (normalConeAmbientGluingIso i).hom
    have hg : e ≫ g = i.normalConeToBase ≫ i ≫ p := by
      calc e ≫ g = e ≫ pullback.fst D.toBase i ≫ (D.toBase ≫ p) := rfl
        _ = e ≫ pullback.snd D.toBase i ≫ i ≫ p := by
            rw [← Category.assoc (pullback.fst D.toBase i), pullback.condition,
              Category.assoc]
        _ = i.normalConeToBase ≫ i ≫ p := by
            rw [← Category.assoc, he]
    have hLFT : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (π ≫ (D.toBase ≫ p)))
    have hiso : IsIso e := inferInstanceAs (IsIso (normalConeAmbientGluingIso i).hom.left)
    rw [← hg]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @LocallyOfFiniteType)
      e g).mpr hLFT

/-- The normal cone of a closed subscheme of a smooth, pure-dimensional
scheme over a field has the dimension of the ambient scheme on each component. -/
@[blueprint "scheme_normal_cone_pure_dimension"]
theorem schemeNormalCone_pureDimension {k : Type u} [Field k] {W P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (i : W ⟶ P) [IsClosedImmersion i] (d : ℕ)
    (hP : IsPureDimensional d P) : IsPureDimensional d i.normalCone :=
  (schemeNormalCone_pureDimension_aux p i d hP).1

end HodgeAtoms
