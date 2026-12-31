module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.centre_quotient
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stack_chart_tools
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The quotient by the extended centre ideal gives a common base for
the product cone and the ambient chart. -/
theorem regularSpecialization_centreLift {W Z N : StackInGroupoids.{0}}
    {i : StackInGroupoids.Hom W Z} {l : StackInGroupoids.Hom N W}
    {U T H : Scheme.{0}} [IsAffine T] {k : U ⟶ T} [AlgebraicGeometry.IsClosedImmersion k]
    {π : H ⟶ U} {t : StackInGroupoids.Hom (schemeStack T) Z}
    {j : StackInGroupoids.Hom (schemeStack U) W} {n : StackInGroupoids.Hom (schemeStack H) N}
    (hj : IsTwoCartesian j (schemeStackMap k) i t)
    (hn : IsTwoCartesian n (schemeStackMap π) l j)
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
      ∃ (p : StackInGroupoids.Hom (schemeStack (Spec (.of (S ⧸ L)))) W)
        (d : S ⧸ L →+* (I.AssociatedGraded ⊗[R] S)),
        d.comp σ = Algebra.TensorProduct.includeRight.toRingHom ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (p.vcomp i) ((schemeStackMap (Spec.map (CommRingCat.ofHom σ) ≫ u)).vcomp t)) ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (((schemeStackMap q).vcomp n).vcomp l) ((schemeStackMap (Spec.map (CommRingCat.ofHom d))).vcomp p)) := by
  intro L V u b σ q sq
  obtain ⟨w, d, hd, hw, he⟩ := regularSpecialization_centreQuotient (k := k) I f ef q sq
  refine ⟨(schemeStackMap w).vcomp j, d, hd, ?_, ?_⟩
  · rw [← hw, schemeStackMap_comp_eq]
    exact nonempty_vcomp_iso_of_isTwoCartesian hj (schemeStackMap w)
  · rw [← strongTrans_vcomp_assoc, ← schemeStackMap_comp_eq, ← he, schemeStackMap_comp_eq]
    exact nonempty_vcomp_iso_of_isTwoCartesian hn (schemeStackMap q)

end HodgeAtoms.Stack
