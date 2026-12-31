module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import Hironaka.Resolution.Standard.Algebraic
public import Mathlib.AlgebraicGeometry.Birational.Birational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.SuccPred.Fin
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.RingTheory.KrullDimension.FiniteType

public section

open CategoryTheory AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.projective_resolution_of_integral_variety"]
theorem projective_resolution_of_integral_variety
    (V : AlgebraicGeometry.Scheme)
    (f : V ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    (hV : «def.projective_variety» V f)
    (k : ℕ)
    (h_dim : topologicalKrullDim V = (k : WithBot ℕ∞)) :
    ∃ (Vtilde : AlgebraicGeometry.Scheme) (r : Vtilde ⟶ V),
      «def.projective_variety» Vtilde (r ≫ f) ∧
      AlgebraicGeometry.SmoothOfRelativeDimension k (r ≫ f) ∧
      ConnectedSpace Vtilde ∧
      topologicalKrullDim Vtilde = (k : WithBot ℕ∞) ∧
      IsProjective r ∧
      (∃ (p : AlgebraicGeometry.Scheme.PartialIso Vtilde V),
        p.iso.hom ≫ p.target.ι = p.source.ι ≫ r) ∧
      (V = AlgebraicGeometry.Spec (CommRingCat.of ℂ) →
        AlgebraicGeometry.SmoothOfRelativeDimension k (𝟙 V ≫ f) ∧
        ConnectedSpace V ∧
        topologicalKrullDim V = (k : WithBot ℕ∞) ∧
        IsProjective (𝟙 V) ∧
        ∃ (p : AlgebraicGeometry.Scheme.PartialIso V V),
          p.iso.hom ≫ p.target.ι = p.source.ι ≫ 𝟙 V) := by
  obtain ⟨hVint, hVproj⟩ := hV
  haveI : AlgebraicGeometry.IsIntegral V := hVint
  haveI : IsProjective f := hVproj
  let Valg : AlgebraicGeometry.AlgScheme ℂ :=
    AlgebraicGeometry.AlgScheme.ofHom f inferInstance inferInstance
  haveI : AlgebraicGeometry.IsIntegral Valg.left := hVint
  haveI : IsProjective Valg.hom := hVproj
  obtain ⟨S, hS⟩ := AlgebraicGeometry.exists_strong_resolution (k := ℂ) Valg
  rcases HodgeAtoms.hironakaResolutionResidualBridge k Valg h_dim S hS with
    ⟨hYInt, hYConn, hYProj, hYDim, _hBir, hRProj, hYSmooth, hPartial, _hSpec⟩
  obtain ⟨p, _hOver, hp⟩ := hPartial
  refine ⟨S.last, S.composite, ⟨hYInt, hYProj⟩, hYSmooth, hYConn, hYDim, hRProj,
    ⟨p, hp⟩, ?_⟩
  intro hVspec
  subst hVspec
  have hk0 : k = 0 := by
    have h0 : topologicalKrullDim (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) = 0 := by
      rw [AlgebraicGeometry.Scheme.topologicalKrullDim_eq_orderKrullDim]
      exact Order.krullDim_eq_zero_of_unique
    rw [h0] at h_dim
    exact_mod_cast h_dim.symm
  subst hk0
  have zariski_gen : ∀ {k L : Type} [Field k] [Field L] (ψ : k →+* L),
      ψ.FiniteType → ψ.Finite := by
    intro k L _ _ ψ hψ
    letI : Algebra k L := ψ.toAlgebra
    haveI : Algebra.FiniteType k L := hψ
    obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k L
    have hdim : ringKrullDim L = (Nat.card (Fin s) : WithBot ℕ∞) :=
      TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial g.toRingHom hinj hint
    rw [ringKrullDim_eq_zero_of_field] at hdim
    have hs : s = 0 := by
      have hcard : Nat.card (Fin s) = s := Nat.card_eq_fintype_card.trans (Fintype.card_fin s)
      rw [hcard] at hdim
      exact_mod_cast hdim.symm
    subst hs
    have hC : (MvPolynomial.C : k →+* MvPolynomial (Fin 0) k).IsIntegral := by
      rw [← MvPolynomial.isEmptyAlgEquiv_symm_toRingHom]
      exact RingHom.isIntegral_of_surjective _
        (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.surjective
    have hψeq : ψ = g.toRingHom.comp MvPolynomial.C := by
      ext x
      have h1 : g (MvPolynomial.C x) = algebraMap k L x := by
        have h2 : g (algebraMap k (MvPolynomial (Fin 0) k) x) = algebraMap k L x := g.commutes x
        have h3 : algebraMap k (MvPolynomial (Fin 0) k) = MvPolynomial.C :=
          MvPolynomial.algebraMap_eq k (Fin 0)
        rw [h3] at h2
        exact h2
      show ψ x = g (MvPolynomial.C x)
      rw [h1, RingHom.algebraMap_toAlgebra]
    have hψint : ψ.IsIntegral := by
      rw [hψeq]
      exact RingHom.isIntegral_stableUnderComposition MvPolynomial.C g.toRingHom hC hint
    exact RingHom.finite_iff_isIntegral_and_finiteType.mpr ⟨hψint, hψ⟩
  have zariski : ∀ ψ : ℂ →+* ℂ, ψ.FiniteType → Function.Bijective ψ := by
    intro ψ hψ
    have hψfin : ψ.Finite := zariski_gen ψ hψ
    haveI : @Module.Finite ℂ ℂ _ _ ψ.toAlgebra.toModule := hψfin
    letI : Algebra ℂ ℂ := ψ.toAlgebra
    have halg : Algebra.IsAlgebraic ℂ ℂ := inferInstance
    have hsurj : Function.Surjective ψ := by
      have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (k := ℂ) (K := ℂ)
        (⊤ : IntermediateField ℂ ℂ)
      intro y
      have hytop : y ∈ (⊤ : IntermediateField ℂ ℂ) := IntermediateField.mem_top
      have hy : y ∈ (⊥ : IntermediateField ℂ ℂ) := hbot ▸ hytop
      obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hy
      exact ⟨x, hx⟩
    exact ⟨RingHom.injective ψ, hsurj⟩
  have hSRD : AlgebraicGeometry.SmoothOfRelativeDimension 0
      (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) ≫ f) := by
    rw [Category.id_comp]
    rw [AlgebraicGeometry.smoothOfRelativeDimension_iff]
    intro x
    refine ⟨⊤, AlgebraicGeometry.isAffineOpen_top (AlgebraicGeometry.Spec (CommRingCat.of ℂ)), ⊤,
      AlgebraicGeometry.isAffineOpen_top (AlgebraicGeometry.Spec (CommRingCat.of ℂ)),
      Set.mem_univ x, le_top, ?_⟩
    have hfin : (f.appLE ⊤ ⊤ le_top).hom.FiniteType :=
      AlgebraicGeometry.LocallyOfFiniteType.finiteType_appLE f
        (AlgebraicGeometry.isAffineOpen_top _) (AlgebraicGeometry.isAffineOpen_top _) le_top
    let e : Γ(AlgebraicGeometry.Spec (CommRingCat.of ℂ), ⊤) ≃+* ℂ :=
      (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv
    let ψ' : ℂ →+* ℂ := e.toRingHom.comp
      ((f.appLE ⊤ ⊤ le_top).hom.comp e.symm.toRingHom)
    have hfin' : ψ'.FiniteType := by
      have h1 : e.symm.toRingHom.FiniteType :=
        RingHom.FiniteType.of_surjective _ e.symm.surjective
      have h2 : ((f.appLE ⊤ ⊤ le_top).hom.comp e.symm.toRingHom).FiniteType :=
        RingHom.finiteType_stableUnderComposition e.symm.toRingHom
          (f.appLE ⊤ ⊤ le_top).hom h1 hfin
      have h3 : e.toRingHom.FiniteType :=
        RingHom.FiniteType.of_surjective _ e.surjective
      exact RingHom.finiteType_stableUnderComposition
        ((f.appLE ⊤ ⊤ le_top).hom.comp e.symm.toRingHom) e.toRingHom h2 h3
    have hbij' : Function.Bijective ψ' := zariski ψ' hfin'
    have h1 := RingHom.IsStandardSmoothOfRelativeDimension.equiv e
    have h2 := RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (RingEquiv.ofBijective ψ' hbij')
    have h3 := RingHom.IsStandardSmoothOfRelativeDimension.equiv e.symm
    have h123 := h3.comp (h2.comp h1)
    have h123' : RingHom.IsStandardSmoothOfRelativeDimension 0
        (e.symm.toRingHom.comp (ψ'.comp e.toRingHom)) := h123
    have hEq : e.symm.toRingHom.comp (ψ'.comp e.toRingHom) = (f.appLE ⊤ ⊤ le_top).hom := by
      ext y
      simp [ψ']
    rw [hEq] at h123'
    exact h123'
  have hConn : ConnectedSpace (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) := inferInstance
  have hProjId : IsProjective
      (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of ℂ))) :=
    HodgeAtoms.complexSpecIdentity_isProjective
  have hPartialId : ∃ (p : AlgebraicGeometry.Scheme.PartialIso
        (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))),
      p.iso.hom ≫ p.target.ι = p.source.ι ≫
        𝟙 (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    ⟨AlgebraicGeometry.Scheme.PartialIso.refl _, by
      show (𝟙 ((⊤ : (AlgebraicGeometry.Spec (CommRingCat.of ℂ)).Opens).toScheme)) ≫
          (⊤ : (AlgebraicGeometry.Spec (CommRingCat.of ℂ)).Opens).ι =
        (⊤ : (AlgebraicGeometry.Spec (CommRingCat.of ℂ)).Opens).ι
      exact Category.id_comp _⟩
  exact ⟨hSRD, hConn, h_dim, hProjId, hPartialId⟩
