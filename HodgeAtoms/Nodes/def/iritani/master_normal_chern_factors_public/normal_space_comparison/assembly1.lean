module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import HodgeConjecture.Definitions.Topology.Dimension.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.fibre
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.iso
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import Mathlib.CategoryTheory.Monoidal.Ring

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry BigOperators TensorProduct Manifold ContDiff Topology

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- The germ derivation restricted to the stalk ideal, as an `O_X`-linear map to `ℂ`
(where `ℂ` is an `O_X`-module via the stalk homomorphism at the embedded point). -/
noncomputable def germDerivIdealLinear
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (z : ComplexPoint Z[X,I]) :
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
      SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
    let i : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
    have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
    let emb : TauCeti.SmoothEmbedding
        𝓘(ℂ, Fin (TopologicalSpace.dim I.subscheme) → ℂ)
        𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω
        (ComplexPoint Z[X,I]) (ComplexPoint X) :=
      TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map i)
        (closedImmersion_complexPoint_isSmoothEmbedding i
          (TopologicalSpace.dim X.left) (TopologicalSpace.dim I.subscheme))
    letI : Algebra (X.left.presheaf.stalk (emb z).underlying) ℂ :=
      (emb z).stalkHom.hom.toAlgebra
    (TangentSpace 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) (emb z)) →
    (↥(I.stalkIdeal (emb z).underlying)) →ₗ[X.left.presheaf.stalk (emb z).underlying] ℂ :=
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
  let i : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  have hCI : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  let emb : TauCeti.SmoothEmbedding
      𝓘(ℂ, Fin (TopologicalSpace.dim I.subscheme) → ℂ)
      𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω
      (ComplexPoint Z[X,I]) (ComplexPoint X) :=
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map i)
      (closedImmersion_complexPoint_isSmoothEmbedding i
        (TopologicalSpace.dim X.left) (TopologicalSpace.dim I.subscheme))
  letI : Algebra (X.left.presheaf.stalk (emb z).underlying) ℂ :=
    (emb z).stalkHom.hom.toAlgebra
  fun v => by
    have hembz : emb z = Point.map i z :=
      TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ z
    have hpt : (emb z).underlying = I.subschemeι z.underlying := by
      rw [hembz]
      rfl
    have h0 : ∀ g : ↥(I.stalkIdeal (emb z).underlying),
        (emb z).stalkHom.hom g.val = 0 := by
      intro g
      let U : X.left.affineOpens :=
        ⟨(X.left.affineCover.f (X.left.affineCover.idx (emb z).underlying)).opensRange,
          isAffineOpen_opensRange _⟩
      have hxU : (emb z).underlying ∈ U.val := X.left.affineCover.covers _
      obtain ⟨f, hfI, t, ht, hfg⟩ :=
        (I.mem_stalkIdeal_iff U (emb z).underlying hxU g.val).mp g.property
      have happ : i.left.app U.val f = 0 := by
        have h1 : f ∈ (I.subschemeι.ker).ideal U := by
          rw [Scheme.IdealSheafData.ker_subschemeι]
          exact hfI
        have hfker : f ∈ RingHom.ker (I.subschemeι.app U.val).hom :=
          Scheme.IdealSheafData.ideal_ofIdeals_le
            (fun V => RingHom.ker (I.subschemeι.app V.val).hom) U h1
        exact RingHom.mem_ker.mp hfker
      have hevalf : Point.evaluate U.val f (emb z) = 0 := by
        rw [hembz, Point.evaluate_map, happ]
        have hm : I.subschemeι z.underlying ∈ U.val := hpt ▸ hxU
        rw [evaluate_of_mem _ _ _ hm]
        simp
      have hunit : IsUnit ((X.left.presheaf.germ U.val (emb z).underlying hxU).hom t) := by
        let := X.left.presheaf.algebra_section_stalk ⟨(emb z).underlying, hxU⟩
        let := U.property.isLocalization_stalk ⟨(emb z).underlying, hxU⟩
        have hg : algebraMap Γ(X.left, U.val) (X.left.presheaf.stalk (emb z).underlying) =
            (X.left.presheaf.germ U.val (emb z).underlying hxU).hom :=
          X.left.presheaf.stalk_open_algebraMap ⟨(emb z).underlying, hxU⟩
        rw [← hg]
        exact (IsLocalization.AtPrime.isUnit_to_map_iff _ _ _).mpr
          (Ideal.mem_primeCompl_iff.mpr ht)
      have hstalk_t : (emb z).stalkHom.hom
          ((X.left.presheaf.germ U.val (emb z).underlying hxU).hom t) ≠ 0 :=
        (hunit.map (emb z).stalkHom.hom).ne_zero
      have hmul : (emb z).stalkHom.hom g.val *
          (emb z).stalkHom.hom ((X.left.presheaf.germ U.val (emb z).underlying hxU).hom t) =
          0 := by
        rw [← map_mul, hfg, ← evaluate_of_mem _ _ _ hxU]
        exact hevalf
      exact (mul_eq_zero.mp hmul).resolve_right hstalk_t
    exact
      { toFun := fun g => germDerivation (TopologicalSpace.dim X.left) (emb z) v g.val,
        map_add' := by
          intro g1 g2
          simp only [germDerivation_apply]
          exact germDerivFun_add _ _ _ _ _
        map_smul' := by
          intro o g
          have hleib : germDerivFun (TopologicalSpace.dim X.left) (emb z) v (o * g.val) =
              o • germDerivFun (TopologicalSpace.dim X.left) (emb z) v g.val +
                g.val • germDerivFun (TopologicalSpace.dim X.left) (emb z) v o :=
            germDerivFun_mul _ _ _ _ _
          have h2 : (g.val • germDerivFun (TopologicalSpace.dim X.left) (emb z) v o) = 0 := by
            show (emb z).stalkHom.hom g.val *
                germDerivFun (TopologicalSpace.dim X.left) (emb z) v o = 0
            rw [h0 g, zero_mul]
          simp only [germDerivation_apply]
          show germDerivFun (TopologicalSpace.dim X.left) (emb z) v (o * g.val) =
            o • germDerivFun (TopologicalSpace.dim X.left) (emb z) v g.val
          rw [hleib, h2, add_zero] }

/-- The bilinear form underlying the ideal pairing: `B g d = d • (derivative of g)`. -/
noncomputable def idealPairingBilinear
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (z : ComplexPoint Z[X,I]) :
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
      SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
    let i : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
    have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
    let emb : TauCeti.SmoothEmbedding
        𝓘(ℂ, Fin (TopologicalSpace.dim I.subscheme) → ℂ)
        𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω
        (ComplexPoint Z[X,I]) (ComplexPoint X) :=
      TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map i)
        (closedImmersion_complexPoint_isSmoothEmbedding i
          (TopologicalSpace.dim X.left) (TopologicalSpace.dim I.subscheme))
    letI : Algebra (X.left.presheaf.stalk (emb z).underlying) ℂ :=
      (emb z).stalkHom.hom.toAlgebra
    (TangentSpace 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) (emb z)) →
    (↥(I.stalkIdeal (emb z).underlying)) →ₗ[X.left.presheaf.stalk (emb z).underlying]
      (ℂ →ₗ[X.left.presheaf.stalk (emb z).underlying] ℂ) :=
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
  let i : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  have hCI : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  let emb : TauCeti.SmoothEmbedding
      𝓘(ℂ, Fin (TopologicalSpace.dim I.subscheme) → ℂ)
      𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω
      (ComplexPoint Z[X,I]) (ComplexPoint X) :=
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map i)
      (closedImmersion_complexPoint_isSmoothEmbedding i
        (TopologicalSpace.dim X.left) (TopologicalSpace.dim I.subscheme))
  letI : Algebra (X.left.presheaf.stalk (emb z).underlying) ℂ :=
    (emb z).stalkHom.hom.toAlgebra
  fun v =>
    { toFun := fun g => (germDerivIdealLinear X I z v g) •
        (LinearMap.id : ℂ →ₗ[X.left.presheaf.stalk (emb z).underlying] ℂ),
      map_add' := by
        intro g1 g2
        simp [map_add, add_smul]
      map_smul' := by
        intro o g
        ext c
        show (germDerivIdealLinear X I z v (o • g)) * c =
          (emb z).stalkHom.hom o * (germDerivIdealLinear X I z v g * c)
        rw [map_smul]
        show (emb z).stalkHom.hom o * germDerivIdealLinear X I z v g * c =
          (emb z).stalkHom.hom o * (germDerivIdealLinear X I z v g * c)
        rw [mul_assoc] }

/-- The ideal pairing as an `O_X`-linear functional on the tensor product of the stalk
ideal with `ℂ`, sending `g ⊗ d` to `d` times the derivative of the germ `g`. -/
noncomputable def idealPairingOX
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (z : ComplexPoint Z[X,I]) :
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
      SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
    let i : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
    have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
    let emb : TauCeti.SmoothEmbedding
        𝓘(ℂ, Fin (TopologicalSpace.dim I.subscheme) → ℂ)
        𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω
        (ComplexPoint Z[X,I]) (ComplexPoint X) :=
      TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map i)
        (closedImmersion_complexPoint_isSmoothEmbedding i
          (TopologicalSpace.dim X.left) (TopologicalSpace.dim I.subscheme))
    letI : Algebra (X.left.presheaf.stalk (emb z).underlying) ℂ :=
      (emb z).stalkHom.hom.toAlgebra
    (TangentSpace 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) (emb z)) →
    (↥(I.stalkIdeal (emb z).underlying) ⊗[X.left.presheaf.stalk (emb z).underlying] ℂ)
      →ₗ[X.left.presheaf.stalk (emb z).underlying] ℂ :=
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
  let i : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  have hCI : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  let emb : TauCeti.SmoothEmbedding
      𝓘(ℂ, Fin (TopologicalSpace.dim I.subscheme) → ℂ)
      𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω
      (ComplexPoint Z[X,I]) (ComplexPoint X) :=
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map i)
      (closedImmersion_complexPoint_isSmoothEmbedding i
        (TopologicalSpace.dim X.left) (TopologicalSpace.dim I.subscheme))
  letI : Algebra (X.left.presheaf.stalk (emb z).underlying) ℂ :=
    (emb z).stalkHom.hom.toAlgebra
  fun v => TensorProduct.lift (idealPairingBilinear X I z v)

/-- The ideal pairing on a pure tensor is the derivative of the germ times the scalar. -/
theorem idealPairingOX_tmul
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (z : ComplexPoint Z[X,I]) :
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
      SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
    let i : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
    have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
    let emb : TauCeti.SmoothEmbedding
        𝓘(ℂ, Fin (TopologicalSpace.dim I.subscheme) → ℂ)
        𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω
        (ComplexPoint Z[X,I]) (ComplexPoint X) :=
      TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map i)
        (closedImmersion_complexPoint_isSmoothEmbedding i
          (TopologicalSpace.dim X.left) (TopologicalSpace.dim I.subscheme))
    letI : Algebra (X.left.presheaf.stalk (emb z).underlying) ℂ :=
      (emb z).stalkHom.hom.toAlgebra
    ∀ (v : TangentSpace 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) (emb z))
      (α : ↥(I.stalkIdeal (emb z).underlying)) (c : ℂ),
      idealPairingOX X I z v (α ⊗ₜ[X.left.presheaf.stalk (emb z).underlying] c) =
        germDerivFun (TopologicalSpace.dim X.left) (emb z) v α.val * c := by
  intro i _hCI emb v α c
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X,I].hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.hom
  letI : Algebra (X.left.presheaf.stalk (emb z).underlying) ℂ :=
    (emb z).stalkHom.hom.toAlgebra
  show germDerivation (TopologicalSpace.dim X.left) (emb z) v α.val * c =
    germDerivFun (TopologicalSpace.dim X.left) (emb z) v α.val * c
  rw [germDerivation_apply]

end HodgeAtoms
