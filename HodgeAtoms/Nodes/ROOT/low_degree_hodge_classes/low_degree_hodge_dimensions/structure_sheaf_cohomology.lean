module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.fixed_cubic_conormal_sequence.twist_ideal_iso
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.api
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.twists
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# Cohomology of the structure sheaf of a smooth cubic fourfold

For a smooth cubic hypersurface `X = V(F) ⊆ P^5_C`, `H^0(X, O_X) ≅ C` and
`H^q(X, O_X) = 0` for every `q > 0`. Cohomology is Tau Ceti's sheaf cohomology of a sheaf of
modules on a scheme, with its native `ℂ`-module structure from the structure morphism
`X → Spec C`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Let `F` be a nonzero homogeneous cubic in six complex variables whose zero locus
`X = Proj(C[x_0,...,x_5]/(F))` is smooth over `C`. Then `H^0(X, O_X)` is isomorphic to `C` as a
`C`-vector space, and `H^q(X, O_X) = 0` for every `q > 0`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology"]
theorem cubicHypersurface_structureSheaf_cohomology
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : Smooth («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
    let O : X.left.Modules := SheafOfModules.unit X.left.ringCatSheaf
    Nonempty (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology O 0 ≃ₗ[ℂ] ℂ) ∧
      ∀ q : ℕ, 0 < q → Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology O q) := by
  have _hsmooth := hsmooth
  intro X O
  let : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
    MvPolynomial.gradedAlgebra
  let A := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let : (Proj A).Over (Spec (.of ℂ)) := ⟨(relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) A).hom⟩
  -- Closed immersion `i : X → P` and its ideal sheaf `I = ker(i)` with `I.sheaf ≅ O_P(-3)`.
  let i := cubicHypersurfaceInclusion F hF hhom
  let : IsClosedImmersion i := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  let I := i.ker
  obtain ⟨eI, -⟩ := fixed_cubic_twist_ideal_iso F hF hhom
  -- Structure over `Spec ℂ` for `I.subscheme` and `i.toImage : X ≅ I.subscheme`.
  let : I.subscheme.Over (Spec (.of ℂ)) := ⟨I.subschemeι ≫ (Proj A ↘ Spec (.of ℂ))⟩
  let : I.subschemeι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  let : i.toImage.IsOver (Spec (.of ℂ)) := ⟨by
    change i.toImage ≫ I.subschemeι ≫ (Proj A ↘ Spec (.of ℂ)) = X.hom
    rw [← CategoryTheory.Category.assoc, Scheme.Hom.toImage_imageι]
    have hi : i = (scheme_hypersurface_subscheme _ A F 3 hhom).ι := by
      rw [scheme_hypersurface_subscheme_ι_eq_proj_map] <;> rfl
    rw [cubicHypersurface_structureMap_eq, hi]
    rfl⟩
  -- Identify `H^q(X, O_X)` with `H^q(P, I.pushforwardSubscheme)` linearly over `ℂ`.
  let eX (q : ℕ) :
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology O q ≃ₗ[ℂ]
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology I.pushforwardSubscheme q :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ
        (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial_obj X.left) ≪≫
          TauCeti.SheafOfModules.freePUnitIsoUnit X.left.ringCatSheaf).symm q).trans
      ((Scheme.Hom.cohomologyTrivialBaseLinearEquivOfIsIso i.toImage ℂ q).trans
        ((Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ
          (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial_obj I.subscheme) ≪≫
            TauCeti.SheafOfModules.freePUnitIsoUnit I.subscheme.ringCatSheaf) q).trans
        (Scheme.Hom.cohomologyPushforwardBaseLinearEquiv I.subschemeι ℂ
          (SheafOfModules.unit I.subscheme.ringCatSheaf) q).symm))
  -- Transfer cohomology of `O_P(m)` on `Proj A` to `Proj Sym(ℂ^6)`.
  let bSym := Pi.basisFun ℂ (Fin 6)
  let fSym := (basisProjComparison ℂ (Fin 6 → ℂ) (Fin 6) bSym).inv
  let : fSym.IsOver (Spec (.of ℂ)) := projMvPolynomialIsoProjSym_inv_isOver ℂ 5
  have hTwistIso (m : ℤ) (q : ℕ) :
      Nonempty (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (Proj.twistingSheaf A m) q ≃ₗ[ℂ]
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 6 → ℂ)) m) q) := by
    obtain ⟨τ⟩ := twistingSheaf_iso_pushforward_projSym ℂ 5 m
    exact ⟨(Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ τ q).trans
      (Scheme.Hom.cohomologyPushforwardBaseLinearEquiv fSym ℂ _ q)⟩
  -- Cohomology of `I.sheaf ≅ O_P(-3)` vanishes in all degrees `q ≥ 0`.
  have hI_van (q : ℕ) :
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology I.sheaf q) := by
    obtain ⟨eSym⟩ := hTwistIso (-3) q
    have hSym : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 6 → ℂ)) (-3)) q) := by
      cases q with
      | zero =>
        exact TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg
          (by omega : (-3 : ℤ) < 0) bSym
      | succ q' =>
        exact bSym.subsingleton_cohomology_twistingSheaf_of_neg_card_lt
          (by simp : -(Fintype.card (Fin 6) : ℤ) < -3) (Nat.succ_pos q')
    exact ((Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ eI q).symm.trans eSym).toEquiv.subsingleton
  -- Cohomology of `O_P ≅ O_P(0)`: `H^0 ≃ ℂ` and `H^q = 0` for `q > 0`.
  have hO_zero :
      Nonempty (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (Scheme.Modules.unit (Proj A)) 0 ≃ₗ[ℂ] ℂ) := by
    obtain ⟨eSym⟩ := hTwistIso 0 0
    have e0 := (TauCeti.SymmetricAlgebra.cohomologyZeroTwistingSheafBasis 0 bSym).equivFun.trans
      (LinearEquiv.funUnique (Sym (Fin 6) 0) ℂ ℂ)
    exact ⟨(Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ
      (Proj.unitIsoTwistingSheafZero A) 0).trans (eSym.trans e0)⟩
  have hO_pos (q : ℕ) (hq : 0 < q) :
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (Scheme.Modules.unit (Proj A)) q) := by
    obtain ⟨eSym⟩ := hTwistIso 0 q
    have hSym : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 6 → ℂ)) 0) q) :=
      bSym.subsingleton_cohomology_twistingSheaf_of_neg_card_lt
        (by simp : -(Fintype.card (Fin 6) : ℤ) < 0) hq
    exact ((Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ
      (Proj.unitIsoTwistingSheafZero A) q).trans eSym).toEquiv.subsingleton
  -- Apply the long exact sequence of `0 ⟶ I.sheaf ⟶ O_P ⟶ I.pushforwardSubscheme ⟶ 0`.
  let Sseq := CategoryTheory.ShortComplex.mk I.sheafι I.toPushforwardSubscheme
    I.sheafι_toPushforwardSubscheme
  have hSE : Sseq.ShortExact := I.shortExact_toPushforwardSubscheme
  constructor
  · obtain ⟨e0⟩ := hO_zero
    let g0 := Scheme.Modules.cohomologyMapBaseLinear ℂ (Proj A) Sseq.g 0
    have hg0_inj : Function.Injective g0 := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hx' : TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyMap Sseq.g 0 x = 0 := by
        simpa only [← TauCeti.AlgebraicGeometry.Scheme.Modules.coe_cohomologyMapBaseLinear ℂ (Proj A)]
          using hx
      obtain ⟨y, rfl⟩ :=
        (TauCeti.AlgebraicGeometry.Scheme.Modules.exact_cohomologyMap_cohomologyMap hSE 0 x).mp hx'
      rw [(hI_van 0).elim y 0, map_zero]
    have hg0_surj : Function.Surjective g0 := by
      rw [show ⇑g0 = ⇑(TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyMap Sseq.g 0) from
        TauCeti.AlgebraicGeometry.Scheme.Modules.coe_cohomologyMapBaseLinear ℂ (Proj A) Sseq.g 0]
      exact TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyMap_surjective hSE 0 1 rfl (hI_van 1)
    exact ⟨(eX 0).trans ((LinearEquiv.ofBijective g0 ⟨hg0_inj, hg0_surj⟩).symm.trans e0)⟩
  · intro q hq
    have hsub := TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₃ hSE q (q + 1)
      rfl (hO_pos q hq) (hI_van (q + 1))
    exact (eX q).toEquiv.subsingleton

end HodgeAtoms

end
