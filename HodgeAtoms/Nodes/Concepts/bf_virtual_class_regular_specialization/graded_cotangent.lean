module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_points
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.translated_equation
public import TauCeti.RingTheory.Ideal.AssociatedGraded.SymmetricAlgebra

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "IT" j:arg => (Scheme.IdealSheafData.ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩)

/-- Scheme cone points in all conormal coordinates are precisely the
degree-one parts of graded algebra points over the base. -/
theorem regularSpecialization_gradedCotangent {Z Q : Scheme.{0}} [IsAffine Q] (j : Z ⟶ Q)
    [IsClosedImmersion j] (T : Over Z)
    (e : (IT j).Cotangent → Γ(j.conormal.obj, ⊤))
    (he : ∀ x : IT j, e ((IT j).toCotangent x) =
      Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (j.pullbackSections j.ker.sheaf ⊤ (j.ker.sectionMk x
          ((Scheme.IdealSheafData.sections_eq_ideal j.ker ⟨⊤, isAffineOpen_top Q⟩).ge x.property))))
    [Algebra (Γ(Q, ⊤) ⧸ IT j) Γ(T.left, ⊤)]
    (h : ∀ r : Γ(Q, ⊤), algebraMap (Γ(Q, ⊤) ⧸ IT j) Γ(T.left, ⊤)
      (Ideal.Quotient.mk (IT j) r) = (T.hom ≫ j).appTop r)
    (m : (IT j).Cotangent → Γ(T.left, ⊤)) :
    (∃ c : T ⟶ Over.mk j.normalConeToBase, ∀ x, normalConeSectionValue j T c (e x) = m x) ↔
    ∃ ρ : (IT j).AssociatedGraded →ₐ[Γ(Q, ⊤) ⧸ IT j] Γ(T.left, ⊤),
      ∀ x, ρ (Ideal.AssociatedGraded.ofCotangent (IT j) x) = m x := by
  let a : ↥((IT j) ^ 1) → IT j := fun x => ⟨x.val, (pow_one (IT j)).le x.property⟩
  have H := regularSpecialization_gradedPoints j T (fun x => m ((IT j).toCotangent (a x)))
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨ρ, hρ, hx⟩ := H.mp ⟨c, fun x => (he (a x) ▸ hc ((IT j).toCotangent (a x)))⟩
    have hh : ∀ r, ρ (algebraMap (Γ(Q, ⊤) ⧸ IT j) (IT j).AssociatedGraded r) =
        algebraMap (Γ(Q, ⊤) ⧸ IT j) Γ(T.left, ⊤) r := by
      intro r
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [Ideal.AssociatedGraded.algebraMap_quotient_mk, hρ, h]
    refine ⟨{ ρ with commutes' := hh }, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := (IT j).toCotangent_surjective x
    rw [Ideal.AssociatedGraded.ofCotangent_toCotangent]
    exact hx ⟨y.val, (pow_one (IT j)).ge y.property⟩
  · rintro ⟨ρ, hρ⟩
    have H' : ∀ r : Γ(Q, ⊤), ρ (algebraMap _ (IT j).AssociatedGraded r) = (T.hom ≫ j).appTop r := by
      intro r
      rw [← Ideal.AssociatedGraded.algebraMap_quotient_mk, AlgHom.commutes, h]
    obtain ⟨c, hc⟩ := H.mpr ⟨ρ.toRingHom, H', fun x => by
      have hy := hρ ((IT j).toCotangent (a x))
      rw [Ideal.AssociatedGraded.ofCotangent_toCotangent] at hy
      exact hy⟩
    refine ⟨c, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := (IT j).toCotangent_surjective x
    rw [he]
    exact hc ⟨y.val, (pow_one (IT j)).ge y.property⟩

/-- Translation by the chart tangent action preserves graded algebra points. -/
theorem regularSpecialization_gradedTranslation
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i]
    (hI : (c.i.conormal.obj).IsQuasicoherent) (V : QuasicoherentSheaf c.U)
    (d : c.i.conormal.obj ⟶ V.obj) (hd : IsChartCotangentDifferential hS a c V.obj d)
    (T : Over c.U) (v : (Scheme.Modules.pullback T.hom).obj V.obj ⟶ 𝟙_ T.left.Modules)
    {P : Type} [CommRing P] (I : Ideal P) [Algebra (P ⧸ I) Γ(T.left, ⊤)]
    (e : I.Cotangent → Γ(c.i.conormal.obj, ⊤))
    (H : ∀ m : I.Cotangent → Γ(T.left, ⊤),
      (∃ z : T ⟶ Over.mk c.i.normalConeToBase, ∀ x, normalConeSectionValue c.i T z (e x) = m x) ↔
      ∃ ρ : I.AssociatedGraded →ₐ[P ⧸ I] Γ(T.left, ⊤),
        ∀ x, ρ (Ideal.AssociatedGraded.ofCotangent I x) = m x)
    (ρ : I.AssociatedGraded →ₐ[P ⧸ I] Γ(T.left, ⊤)) :
    ∃ ρ' : I.AssociatedGraded →ₐ[P ⧸ I] Γ(T.left, ⊤), ∀ x,
      ρ' (Ideal.AssociatedGraded.ofCotangent I x) =
        ρ (Ideal.AssociatedGraded.ofCotangent I x) +
          (show Γ(T.left, ⊤) from ((Scheme.Modules.pullback T.hom).map d ≫ v).app ⊤
            (T.hom.pullbackSections c.i.conormal.obj ⊤ (e x))) := by
  obtain ⟨z, hz⟩ := (H (fun x => ρ (Ideal.AssociatedGraded.ofCotangent I x))).mpr ⟨ρ, fun _ => rfl⟩
  obtain ⟨y, hy⟩ := normalConeSectionValue_translate hS a c hI V d hd T v z
  refine (H _).mp ⟨y, fun x => ?_⟩
  rw [hy, hz, add_comm]

end HodgeAtoms.Stack
