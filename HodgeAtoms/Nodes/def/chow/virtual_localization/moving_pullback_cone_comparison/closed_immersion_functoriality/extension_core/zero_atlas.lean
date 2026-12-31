module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_bundle
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_retract
import TauCeti.AlgebraicGeometry.Morphisms.Separated
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- A polynomial bundle chart with its zero-section arrow chosen compatibly
with the projection used to express the tautological section. -/
theorem coneSpecialization_zeroAtlas {M : StackInGroupoids.{0}} {hM : IsDeligneMumford M}
    {r : ℕ} {Q : StackFiniteLocallyFreeModule M}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection M hM r Q)
    {U : Scheme.{0}} [IsAffine U] (t : StackInGroupoids.Hom (schemeStack U) M)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    {σ : Type} [Fintype σ] (b : Module.Basis σ Γ(U, ⊤) (Q.carrier.val.obj (op (schemePointObject t)))) :
    let R := Γ(U, ⊤)
    let P := Spec (.of (MvPolynomial σ R))
    let π := Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := σ) (R := R)))
    let s := Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : σ => 0)))
    let e := (Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
      ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))
    ∃ v : StackInGroupoids.Hom (schemeStack P) D.total,
      let w := schemePointObject v
      let x := (map D.proj).obj w
      let O := (ringCatSheaf (StackBigFlatSite.structureSheaf M.toSchPseudofunctor M.isGroupoid)).obj.obj (op x)
      IsRepresentableWith (HoldsViaSome @Etale) v ∧
      ∃ (l : x ⟶ schemePointObject t) (c : (map D.zero).obj (schemePointObject t) ⟶ w),
        l.base = π ≫ U.isoSpec.inv ∧ c.base = U.isoSpec.hom ≫ s ∧
        AlgebraicGeometry.IsClosedImmersion (show U ⟶ P from c.base) ∧
        Nonempty (IsTerminal (CostructuredArrow.mk c)) ∧
        (eqToHom (Functor.congr_obj e (schemePointObject t)).symm ≫ (map D.proj).map c) ≫ l = 𝟙 _ ∧
        D.universal.1 (op w) = -(∑ i, (show O from (Scheme.ΓSpecIso (.of (MvPolynomial σ R))).inv (MvPolynomial.X i)) •
            (show Q.carrier.val.obj (op x) from Q.carrier.val.map l.op (b i))) := by
  intro R P π s e
  obtain ⟨_,v,_,he,cart,_,_,ev⟩ := coneSpecialization_polynomialBundle D t ht (RingEquiv.refl R) b
  have eh : Spec.map (CommRingCat.ofHom (RingEquiv.refl R).symm.toRingHom) ≫ U.isoSpec.inv =
      U.isoSpec.inv := by
    change Spec.map (𝟙 (.of R)) ≫ _ = _
    rw [Spec.map_id, Category.id_comp]
  rw [eh] at cart ev
  obtain ⟨l,hl,hu⟩ := ev P (𝟙 P)
  rw [Category.id_comp] at hl
  have hs : s ≫ π = 𝟙 _ := by
    unfold s π
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact MvPolynomial.eval₂Hom_C _ _ x
  have hb : U.isoSpec.hom ≫ s ≫ l.base = 𝟙 U := by
    rw [hl, ← Category.assoc s, hs, Category.id_comp, U.isoSpec.hom_inv_id]
  obtain ⟨c,hc,term,hb'⟩ := coneSpecialization_zeroRetract D v _ s cart (schemePointObject t)
    l U.isoSpec hb
  have hi : AlgebraicGeometry.IsClosedImmersion (show U ⟶ P from c.base) := by
    have : IsSeparated (show P ⟶ U from l.base) := by infer_instance
    apply Scheme.Hom.isClosedImmersion_of_comp_eq_id _ (f := (show P ⟶ U from l.base))
    rw [hc, Category.assoc]
    exact hb
  refine ⟨v,he,l,c,hl,hc,hi,term,hb',?_⟩
  simp only [Scheme.Hom.id_appTop] at hu
  exact hu
end HodgeAtoms.Stack
