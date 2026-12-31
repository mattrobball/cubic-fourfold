module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_equation
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.fppf_factor
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_test
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api
public section

open Ideal.extendedReesAlgebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A signed polynomial frame satisfies the cone equation locally
in the fppf topology precisely on the closed cone quotient. -/
theorem coneSpecialization_frameRestriction {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsAffine c.P] {n : ℕ}
    (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    {N₀ N : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N.carrier)
    (s : Fin n → N.carrier.val.obj (op c.point))
    {R G σ : Type} [CommRing R] [CommRing G] (idx : Fin n ≃ σ)
    (k : Γ(c.P, ⊤) ≃+* R) (I : Ideal R)
    (hk : (c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩).map k.toRingHom = I)
    (α : σ → R) (ha : ∀ i, α i ∈ I)
    (π : I.extendedReesAlgebra →+* G) (sur : Function.Surjective π)
    (ker : RingHom.ker π = Ideal.span {tInv I})
    (f : MvPolynomial σ (R ⧸ I) →+* G)
    (hf : Function.Surjective f)
    (fc : ∀ a, f (MvPolynomial.C (Ideal.Quotient.mk I a)) = π (algebraMap R _ a))
    (fx : ∀ i z, tInv I * z = algebraMap R _ (α i) → f (MvPolynomial.X i) = π z)
    {x : X.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base] (φ : x ⟶ c.point)
    (m : N.carrier.val.obj (op x))
    (y : x.base ⟶ Spec (.of (MvPolynomial σ (R ⧸ I)))) :
    letI := c.isClosedImmersion
    let T := Over.mk (c.pointBase φ)
    let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x)
    let F := fun u : Fin n → Γ(T.left, ⊤) => ∑ i, (show O from u i) •
      (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op (s i))
    let J := c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩
    let u := ((Scheme.ΓSpecIso (.of (MvPolynomial σ (R ⧸ I)))).inv ≫ y.appTop).hom
    ∀ (r : σ → ↥(J ^ 1)) (_ : ∀ i, k (r i) = α i)
      (_ : ∀ i, w i = Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
        (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk (r (idx i)).val
          ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge
            ((pow_one J).le (r (idx i)).property)))))
      (_ : ∀ a, (T.hom ≫ c.i).appTop a = u (MvPolynomial.C (Ideal.Quotient.mk I (k a))))
      (V : QuasicoherentSheaf c.U) (d : c.i.conormal.obj ⟶ V.obj)
      (_ : IsChartCotangentDifferential hS a c V.obj d)
      (_ : m = -F (fun i => u (MvPolynomial.X (idx i))))
      (_ : ∀ (z : X.toSchPseudofunctor.CoGrothendieck) (ψ : z ⟶ c.point) [IsAffine z.base],
        let T := Over.mk (c.pointBase ψ)
        let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op z)
        let F := fun u : Fin n → Γ(T.left, ⊤) => ∑ i, (show O from u i) •
          (show N.carrier.val.obj (op z) from N.carrier.val.map ψ.op (s i))
        Function.Injective F ∧ ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj V.obj ⟶ 𝟙_ T.left.Modules,
          δ.val.app (op z) b = F (fun i =>
            ((Scheme.Modules.pullback T.hom).map d ≫ v).app ⊤
              (T.hom.pullbackSections c.i.conormal.obj ⊤ (w i)))),
      (∃ C ∈ Scheme.fppfTopology x.base, ∀ ⦃U : Scheme.{0}⦄ (g : U ⟶ x.base), C g →
        ConePointEquationAt c w δ s (restrictPointMap x g ≫ φ)
          (N.carrier.val.map (restrictPointMap x g).op m)) ↔
      ∃ b : x.base ⟶ Spec (.of G), b ≫ Spec.map (CommRingCat.ofHom f) = y := by
  let := c.isClosedImmersion
  intro T O F J u r hr hw hh V d hd hm tan
  constructor
  · rintro ⟨C,hC,h⟩
    apply coneSpecialization_fppfFactor f hf y C hC
    intro U g hg hU
    let z := restrictPoint x g
    let e := restrictPointMap x g
    let ψ := e ≫ φ
    letI : IsAffine z.base := hU
    obtain ⟨inj,hb⟩ := tan z ψ
    refine (coneSpecialization_polynomialEquation hS a c w δ s idx k I hk α ha π sur ker
      f fc fx ψ (N.carrier.val.map e.op m) (g ≫ y) r hr hw ?_ V d hd inj ?_ hb).mp (h g hg)
    · intro a'
      change ((g ≫ T.hom) ≫ c.i).appTop a' = _
      rw [Category.assoc, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop g y]
      exact congrArg g.appTop (hh a')
    · rw [hm, map_neg, map_sum, Scheme.Hom.comp_appTop]
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro i _
      refine (PresheafOfModules.map_smul N.carrier.val e.op _ _).trans ?_
      exact congrArg (fun t : N.carrier.val.obj (op z) =>
        (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op z)
          from g.appTop (u (MvPolynomial.X (idx i)))) • t)
        (PresheafOfModules.map_comp_apply N.carrier.val φ.op e.op (s i)).symm
  · intro h
    obtain ⟨inj,hb⟩ := tan x φ
    have he := (coneSpecialization_polynomialEquation hS a c w δ s idx k I hk α ha π sur ker
      f fc fx φ m y r hr hw hh V d hd inj hm hb).mpr h
    exact ⟨⊤, Scheme.fppfTopology.top_mem _, fun _ g _ => he.restrict (restrictPointMap x g)⟩
end HodgeAtoms.Stack
