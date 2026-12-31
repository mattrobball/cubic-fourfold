module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.lower_geometry_of_symbols
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The quotient by the extended centre ideal gives a common base for
the product cone and the ambient chart. -/
theorem regularSpecialization_centreQuotient {U T H : Scheme.{0}} [IsAffine T] {k : U ⟶ T} [AlgebraicGeometry.IsClosedImmersion k]
    {π : H ⟶ U} 
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R)
    (f : Γ(T, ⊤) →+* S)
    (ef : I.map (algebraMap R S) = (k.ker.ideal ⟨⊤, isAffineOpen_top T⟩).map f) :
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
    let L := I.map (algebraMap R S)
    let V := Spec (.of (I.AssociatedGraded ⊗[R] S))
    let u := Spec.map (CommRingCat.ofHom f) ≫ T.isoSpec.inv
    let b : V ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
    let σ := Ideal.Quotient.mk L
    ∀ (q : V ⟶ H), IsPullback q b (π ≫ k) u →
      ∃ (w : Spec (.of (S ⧸ L)) ⟶ U)
        (d : S ⧸ L →+* (I.AssociatedGraded ⊗[R] S)),
        d.comp σ = Algebra.TensorProduct.includeRight.toRingHom ∧
        w ≫ k = Spec.map (CommRingCat.ofHom σ) ≫ u ∧
        q ≫ π = Spec.map (CommRingCat.ofHom d) ≫ w := by
  intro L V u b σ q sq
  let : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
  let : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
  let ρ : S →+* I.AssociatedGraded ⊗[R] S := Algebra.TensorProduct.includeRight.toRingHom
  have hρ : L ≤ RingHom.ker ρ := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have hx' : algebraMap R I.AssociatedGraded x = 0 := by
      rw [← RingHom.mem_ker, Ideal.AssociatedGraded.ker_algebraMap]
      exact hx
    change (1 : I.AssociatedGraded) ⊗ₜ[R] (algebraMap R S x) = 0
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one, hx', TensorProduct.zero_tmul]
  let d := Ideal.Quotient.lift L ρ hρ
  have hd : d.comp σ = ρ := Ideal.Quotient.lift_comp_mk _ _ _
  obtain ⟨_, hs⟩ := AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine k
  have hk : RingHom.ker k.appTop.hom ≤ RingHom.ker (σ.comp f) := by
    rw [Scheme.Hom.ker_appTop_eq_ideal_ker]
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (Ideal.map_le_iff_le_comap.mp ef.ge) hx
  let a := k.appTop.hom.liftOfSurjective hs ⟨σ.comp f, hk⟩
  let w := Spec.map (CommRingCat.ofHom a) ≫ U.isoSpec.inv
  have hw : w ≫ k = Spec.map (CommRingCat.ofHom σ) ≫ u := by
    dsimp only [w, u]
    rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Category.assoc, ← Spec.map_comp,
      ← Category.assoc, ← Spec.map_comp]
    exact congrArg (fun z => Spec.map z ≫ T.isoSpec.inv)
      (CommRingCat.hom_ext (RingHom.liftOfSurjective_comp k.appTop.hom hs ⟨σ.comp f, hk⟩))
  have he : q ≫ π = Spec.map (CommRingCat.ofHom d) ≫ w := by
    apply (cancel_mono k).mp
    rw [Category.assoc, sq.w, Category.assoc, hw]
    conv_rhs => rw [← Category.assoc, ← Spec.map_comp]
    exact congrArg (fun z : CommRingCat.of S ⟶ CommRingCat.of (I.AssociatedGraded ⊗[R] S) =>
      Spec.map z ≫ u) (CommRingCat.hom_ext hd.symm)
  exact ⟨w, d, hd, hw, he⟩

end HodgeAtoms.Stack
