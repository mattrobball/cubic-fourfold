module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.concept_local_complete_intersection_morphism
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_morphism_syntomic.child2.polynomial_field_presentation_koszul_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_morphism_syntomic.child2.flat_polynomial_relations_koszul_regular_of_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_morphism_syntomic.child2.koszul_regular_sequence_map_ring_equiv

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line

/-- A syntomic morphism of relative dimension one locally factors as a Koszul-regular closed
immersion into a scheme smooth over the base. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_morphism_syntomic.child2"]
theorem syntomic_implies_localCompleteIntersection
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 f] :
    HodgeAtoms.isLocalCompleteIntersectionMorphism f := by
  intro x
  obtain ⟨U, V, hx, e, hstd⟩ :=
    TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension.exists_isStandardSyntomicOfRelativeDimension
      (n := 1) (f := f) x
  let R := Γ(Y, U)
  let S := Γ(X, V)
  let : Algebra R S := (f.appLE U V e).hom.toAlgebra
  have hS : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 R S :=
    (TauCeti.isStandardSyntomicOfRelativeDimension_iff 1 (f.appLE U V e).hom).mp hstd
  obtain ⟨ι, σ, hι, hσ, Q₀, hcard₀⟩ := hS.exists_presentation
  let : Fintype σ := Fintype.ofFinite σ
  let m := Fintype.card σ
  let Q := Q₀.reindex (Equiv.refl ι) (Fintype.equivFin σ).symm
  have hcard : Nat.card ι = 1 + m := by
    simpa only [m, Nat.card_eq_fintype_card] using hcard₀
  let A := CommRingCat.of (MvPolynomial ι R)
  let α : Γ(Y, U) ⟶ A := CommRingCat.ofHom (algebraMap R (MvPolynomial ι R))
  let β : A ⟶ Γ(X, V) := CommRingCat.ofHom (MvPolynomial.aeval Q.val).toRingHom
  have hβα : α ≫ β = f.appLE U V e := by
    ext r
    exact (MvPolynomial.aeval Q.val).commutes r
  have hβ : Function.Surjective β.hom := Q.aeval_val_surjective
  have hclosed : IsClosedImmersion (Spec.map β) := IsClosedImmersion.spec_of_surjective β hβ
  have hsmooth : Smooth (Spec.map α) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have hU : IsAffineOpen U.val := U.property
  have hV : IsAffineOpen V.val := V.property
  let i := hV.isoSpec.hom ≫ Spec.map β
  let p := Spec.map α ≫ hU.fromSpec
  have hp : Smooth p := by
    dsimp only [p]
    exact smooth_comp (Spec.map α) hU.fromSpec
  have hi : IsClosedImmersion i := by
    dsimp only [i]
    infer_instance
  have hcomp : V.val.ι ≫ f = i ≫ p := by
    dsimp only [i, p]
    rw [Category.assoc, ← Category.assoc (Spec.map β), ← Spec.map_comp, hβα,
      IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e,
      ← Category.assoc, hV.isoSpec_hom_fromSpec]
  refine ⟨V.val, hx, Spec A, p, hp, i, hi, hcomp, ?_⟩
  let γ := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  let s : Fin m → Γ(Spec A, ⊤) := fun j ↦ γ (Q.relation j)
  have happ :
      (Scheme.ΓSpecIso A).inv ≫ i.appTop =
        β ≫ (Scheme.ΓSpecIso S).inv ≫ hV.isoSpec.hom.appTop := by
    dsimp only [i]
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc]
  have hkerMap : RingHom.ker i.appTop.hom = (RingHom.ker β.hom).map γ.toRingHom := by
    apply Ideal.comap_injective_of_surjective γ.toRingHom γ.surjective
    rw [Ideal.comap_map_of_bijective γ.toRingHom γ.bijective, RingHom.comap_ker]
    change RingHom.ker (((Scheme.ΓSpecIso A).inv ≫ i.appTop).hom) = _
    rw [happ, CommRingCat.hom_comp, RingHom.ker_comp_of_injective]
    have : IsIso hV.isoSpec.hom.appTop := by
      rw [hV.isoSpec_hom_appTop]
      infer_instance
    exact (ConcreteCategory.bijective_of_isIso
      ((Scheme.ΓSpecIso S).inv ≫ hV.isoSpec.hom.appTop)).injective
  have hspan : Ideal.span (Set.range s) = i.ker.ideal ⟨⊤, isAffineOpen_top _⟩ := by
    change Ideal.span (Set.range (γ.toRingHom ∘ Q.relation)) = _
    rw [Set.range_comp, ← Ideal.map_span, Q.span_range_relation_eq_ker,
      Q.ker_eq_ker_aeval_val]
    change (RingHom.ker β.hom).map γ.toRingHom = _
    rw [← hkerMap, Scheme.ker_of_isAffine]
    simp
  have hfib (q : Ideal R) [q.IsPrime] :
      HodgeAtoms.isKoszulRegularSequence (MvPolynomial ι q.ResidueField) m
        (fun j ↦ MvPolynomial.map (algebraMap R q.ResidueField) (Q.relation j)) := by
    exact HodgeAtoms.polynomial_field_presentation_koszul_regular (Q.baseChange q.ResidueField)
      hcard (TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.ringKrullDim_fiber_le
        (n := 1) (S := S) q)
  have hfibTensor (q : Ideal R) [q.IsPrime] :
      HodgeAtoms.isKoszulRegularSequence
        (TensorProduct R (MvPolynomial ι R) q.ResidueField) m
        (fun j ↦ @Algebra.TensorProduct.includeLeft R R (MvPolynomial ι R) q.ResidueField
          _ _ _ _ _ _ _ _ (Q.relation j)) := by
    let e : TensorProduct R (MvPolynomial ι R) q.ResidueField ≃+* MvPolynomial ι q.ResidueField :=
      ((Algebra.TensorProduct.comm R (MvPolynomial ι R) q.ResidueField).toRingEquiv).trans
        (MvPolynomial.algebraTensorAlgEquiv R q.ResidueField).toRingEquiv
    have hmap (x : MvPolynomial ι R) :
        e.symm (MvPolynomial.map (algebraMap R q.ResidueField) x) =
          @Algebra.TensorProduct.includeLeft R R (MvPolynomial ι R) q.ResidueField
            _ _ _ _ _ _ _ _ x := by
      apply e.injective
      simp [e]
    simpa only [hmap] using
      HodgeAtoms.koszul_regular_sequence_map_ring_equiv e.symm
        (fun j ↦ MvPolynomial.map (algebraMap R q.ResidueField) (Q.relation j)) (hfib q)
  have : Module.Flat R S := hS.flat
  have hreg : HodgeAtoms.isKoszulRegularSequence (Γ(Spec A, ⊤)) m s :=
    HodgeAtoms.koszul_regular_sequence_map_ring_equiv γ Q.relation
      (HodgeAtoms.flat_polynomial_relations_koszul_regular_of_fibres
        (R := R) (A := MvPolynomial ι R) (m := m) (f := Q.relation) hfibTensor)
  exact fun y ↦ ⟨⟨⊤, isAffineOpen_top _⟩, TopologicalSpace.Opens.mem_top y, m, s, hspan, hreg⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line
