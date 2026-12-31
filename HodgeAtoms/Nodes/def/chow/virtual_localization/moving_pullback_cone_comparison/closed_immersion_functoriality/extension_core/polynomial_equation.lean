module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_coordinates
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_values
public section

open Ideal.extendedReesAlgebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Polynomial coordinates turn the fixed frame equation into
factorization through the special fibre on the same test scheme. -/
theorem coneSpecialization_polynomialEquation {X S : StackInGroupoids.{0}}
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
    (fc : ∀ a, f (MvPolynomial.C (Ideal.Quotient.mk I a)) = π (algebraMap R _ a))
    (fx : ∀ i z, tInv I * z = algebraMap R _ (α i) → f (MvPolynomial.X i) = π z)
    {x : X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ c.point)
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
      (_ : Function.Injective F) (_ : m = -F (fun i => u (MvPolynomial.X (idx i))))
      (_ : ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj V.obj ⟶ 𝟙_ T.left.Modules,
        δ.val.app (op x) b = F (fun i =>
          ((Scheme.Modules.pullback T.hom).map d ≫ v).app ⊤
            (T.hom.pullbackSections c.i.conormal.obj ⊤ (w i)))),
      ConePointEquationAt c w δ s φ m ↔
      ∃ b : x.base ⟶ Spec (.of G), b ≫ Spec.map (CommRingCat.ofHom f) = y := by
  let := c.isClosedImmersion
  intro T O F J u r hr hw hh V d hd inj hm hb
  refine (coneSpecialization_frameCoordinates hS a c w δ s φ m V d hd inj
    (fun i => u (MvPolynomial.X (idx i))) hm hb).trans ?_
  refine Iff.trans ?_ (coneSpecialization_polynomialValues c.i k I hk α ha π sur ker f fc fx
    T y hh r hr).symm
  apply exists_congr
  intro z
  constructor
  · intro h i
    obtain ⟨l,rfl⟩ := idx.surjective i
    have hl := h l
    rw [hw] at hl
    exact hl
  · intro h i
    rw [hw]
    exact h (idx i)

end HodgeAtoms.Stack
