module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps.normalization_chart

import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite_public.generic_residue_field_coproduct_quasi_compact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite_public.generic_residue_field_coproduct_quasi_separated
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch_public.concept_normalization_branch

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace HodgeAtoms

universe u

set_option maxHeartbeats 2000000 in
/-- For the canonical normalization of the coproduct of the generic residue-field points of
the irreducible components, each ordinary node has two actual normalization points. The points
are closed, both residue fields are canonically identified with `K` by their structure morphisms
to `Spec K`, and the canonical transported residue-field map at each branch is a `K`-algebra
isomorphism with respect to the `K`-algebra structures induced by the two structure morphisms
to `Spec K`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps"]
theorem two_branches_and_residue_maps
    (K : Type u) [Field K] [IsAlgClosed K] (D : Scheme.{u})
    (rho : D ⟶ Scheme.Spec.obj (op (CommRingCat.of K)))
    [IsReduced D] [LocallyOfFiniteType rho] [QuasiCompact rho] :
    let g := Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint)
    letI : QuasiCompact g := generic_residue_field_coproduct_quasi_compact K D rho
    letI : QuasiSeparated g := generic_residue_field_coproduct_quasi_separated K D rho
    let Dtilde := Scheme.Hom.normalization g
    let ν : Dtilde ⟶ D := Scheme.Hom.fromNormalization g
    ∀ q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho,
      Function.Bijective (((rho.residueFieldMap q.1).hom.comp
        (Scheme.Spec.residueFieldIsoOfField (rho q.1)).inv.hom)) ∧
      Nonempty (Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1) ∧
      ∀ b : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1,
        IsClosed ({b.val} : Set Dtilde) ∧
        Function.Bijective (((D.residueFieldCongr b.property).inv ≫ ν.residueFieldMap b.val).hom.comp (((rho.residueFieldMap q.1).hom.comp
          (Scheme.Spec.residueFieldIsoOfField (rho q.1)).inv.hom))) ∧
        Function.Bijective ((((ν ≫ rho).residueFieldMap b.val).hom.comp
          (Scheme.Spec.residueFieldIsoOfField ((ν ≫ rho) b.val)).inv.hom)) ∧
        ((Scheme.Spec.residueFieldIsoOfField (rho q.1)).inv ≫ rho.residueFieldMap q.1) ≫
            ((D.residueFieldCongr b.property).inv ≫ ν.residueFieldMap b.val) =
          (Scheme.Spec.residueFieldIsoOfField ((ν ≫ rho) b.val)).inv ≫
            (ν ≫ rho).residueFieldMap b.val ∧
        (∃ e_q : @AlgEquiv K K (D.residueField q.1) _ _ _ _ (Algebra.id K).toSMul
            (RingHom.toAlgebra (((rho.residueFieldMap q.1).hom.comp
              (Scheme.Spec.residueFieldIsoOfField (rho q.1)).inv.hom))).toSMul,
          ∀ c : K, e_q c = (((rho.residueFieldMap q.1).hom.comp
            (Scheme.Spec.residueFieldIsoOfField (rho q.1)).inv.hom)) c) ∧
        (∃ e_r : @AlgEquiv K K (Dtilde.residueField b.val) _ _ _ _ (Algebra.id K).toSMul
            (RingHom.toAlgebra ((((ν ≫ rho).residueFieldMap b.val).hom.comp
              (Scheme.Spec.residueFieldIsoOfField ((ν ≫ rho) b.val)).inv.hom))).toSMul,
          ∀ c : K, e_r c = ((((ν ≫ rho).residueFieldMap b.val).hom.comp
            (Scheme.Spec.residueFieldIsoOfField ((ν ≫ rho) b.val)).inv.hom)) c) ∧
        ∃ e : @AlgEquiv K (D.residueField q.1)
            (Dtilde.residueField b.val)
            _ _ _ _
            (RingHom.toAlgebra (((rho.residueFieldMap q.1).hom.comp
              (Scheme.Spec.residueFieldIsoOfField (rho q.1)).inv.hom))).toSMul
            (RingHom.toAlgebra
              ((((ν ≫ rho).residueFieldMap b.val).hom.comp
                (Scheme.Spec.residueFieldIsoOfField ((ν ≫ rho) b.val)).inv.hom))).toSMul,
          (∀ x, e x = ((D.residueFieldCongr b.property).inv ≫
            ν.residueFieldMap b.val).hom x) := by
  intro g Dtilde ν q
  let _ : QuasiCompact g := generic_residue_field_coproduct_quasi_compact K D rho
  let _ : QuasiSeparated g := generic_residue_field_coproduct_quasi_separated K D rho
  have hfin : IsFinite ν := normalization_finite_at_generic_residue_field_coproduct K D rho
  -- at a closed point of a `K`-scheme locally of finite type, `K → κ(x)` is bijective
  have key : ∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
      (x : X), IsClosed ({x} : Set X) →
      Function.Bijective ((f.residueFieldMap x).hom.comp
        (Scheme.Spec.residueFieldIsoOfField (f x)).inv.hom) := by
    intro X f _ x hx
    have hdeg := f.residueDegree_ne_zero_of_isClosed hx
    have hF : (f.residueFieldMap x).hom.Finite := (f.residueDegree_ne_zero_iff x).mp hdeg
    have hφ : ((f.residueFieldMap x).hom.comp
        (Scheme.Spec.residueFieldIsoOfField (f x)).inv.hom).Finite :=
      hF.comp (RingHom.Finite.of_surjective _
        (Scheme.Spec.residueFieldIsoOfField (f x)).symm.commRingCatIsoToRingEquiv.surjective)
    algebraize [((f.residueFieldMap x).hom.comp
        (Scheme.Spec.residueFieldIsoOfField (f x)).inv.hom)]
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := X.residueField x)
  -- a closed point of the base has closed preimages under the finite map `ν`
  have hclosedOf : ∀ r : Dtilde, IsClosed ({ν r} : Set D) → IsClosed ({r} : Set Dtilde) := by
    intro r hr
    have hS : IsClosed (ν ⁻¹' {ν r}) := hr.preimage ν.continuous
    have hdisc := (locallyQuasiFinite_iff_isDiscrete_preimage_singleton (f := ν)).mp
      inferInstance (ν r)
    have : DiscreteTopology (ν ⁻¹' {ν r}) := hdisc.to_subtype
    have h := hS.isClosedEmbedding_subtypeVal.isClosedMap
      ({⟨r, rfl⟩} : Set (ν ⁻¹' {ν r})) (isClosed_discrete _)
    simpa using h
  have hcompatAll : ∀ (r : Dtilde) (x : D) (h : ν r = x),
      ((Scheme.Spec.residueFieldIsoOfField (rho x)).inv ≫ rho.residueFieldMap x) ≫
        ((D.residueFieldCongr h).inv ≫ ν.residueFieldMap r) =
      (Scheme.Spec.residueFieldIsoOfField ((ν ≫ rho) r)).inv ≫
        (ν ≫ rho).residueFieldMap r := by
    intro r x h
    subst h
    simp [Scheme.residueFieldMap_comp]
  have hAlg : ∀ {L : Type u} [Field L] (φ : K →+* L), Function.Bijective φ →
      ∃ e : @AlgEquiv K K L _ _ _ _ (Algebra.id K).toSMul φ.toAlgebra.toSMul, ∀ c : K, e c = φ c := by
    intro L _ φ hφ
    let _ := φ.toAlgebra
    exact ⟨AlgEquiv.ofBijective (Algebra.ofId K L) hφ, fun _ => rfl⟩
  have hAlg2 : ∀ {L M : Type u} [Field L] [Field M] (φ : K →+* L) (φ' : K →+* M) (ψ : L →+* M),
      Function.Bijective φ → Function.Bijective φ' → ψ.comp φ = φ' →
      ∃ e : @AlgEquiv K L M _ _ _ _ φ.toAlgebra.toSMul φ'.toAlgebra.toSMul, ∀ x, e x = ψ x := by
    intro L M _ _ φ φ' ψ hφ hφ' h
    subst h
    let _ := φ.toAlgebra
    let _ := (ψ.comp φ).toAlgebra
    have hψ : Function.Bijective ψ := ⟨ψ.injective, fun y => by
      obtain ⟨c, rfl⟩ := hφ'.2 y
      exact ⟨φ c, rfl⟩⟩
    exact ⟨AlgEquiv.ofBijective { ψ with commutes' := fun _ => rfl } hψ, fun _ => rfl⟩
  have hq : Function.Bijective (((rho.residueFieldMap q.1).hom.comp
      (Scheme.Spec.residueFieldIsoOfField (rho q.1)).inv.hom)) := key rho q.1 q.2.1
  have htwo : Nonempty (Fin 2 ≃ {r : g.normalization // g.fromNormalization r = q.1}) := by
    have hNoeth : IsNoetherian D := by
      have : IsLocallyNoetherian (Scheme.Spec.obj (op (CommRingCat.of K))) :=
        inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of K)))
      have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian rho
      have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace rho
      exact {}
    have hfin' : IsFinite g.fromNormalization := hfin
    have hprime : (rho q.1).asIdeal.IsPrime := (rho q.1).isPrime
    let _ : Algebra K (D.presheaf.stalk q.1) :=
      RingHom.toAlgebra ((rho.stalkMap q.1).hom.comp
        ((Spec.stalkIso (CommRingCat.of K) (rho q.1)).inv.hom.comp
          (algebraMap K (Localization.AtPrime (rho q.1).asIdeal))))
    obtain ⟨e⟩ : Nonempty (AlgEquiv K
        (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk q.1)) (D.presheaf.stalk q.1))
        (MvPowerSeries (Fin 2) K ⧸ Ideal.span
          ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 * MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
            Set (MvPowerSeries (Fin 2) K)))) := q.2.2
    exact normalization_fiber_two (k := K) D g rfl q.1 q.2.1 e.toRingEquiv
  refine ⟨hq, htwo.map (fun e => e.trans («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch».equivSubtype g q.1).symm), ?_⟩
  intro b
  have hclosed : IsClosed ({b.val} : Set Dtilde) :=
    hclosedOf b.val (by rw [show ν b.val = q.1 from b.property]; exact q.2.1)
  have hb : Function.Bijective (((ν ≫ rho).residueFieldMap b.val).hom.comp
      (Scheme.Spec.residueFieldIsoOfField ((ν ≫ rho) b.val)).inv.hom) :=
    key (ν ≫ rho) b.val hclosed
  have hcompat := hcompatAll b.val q.1 b.property
  have hcomp : ((D.residueFieldCongr b.property).inv ≫ ν.residueFieldMap b.val).hom.comp
      ((rho.residueFieldMap q.1).hom.comp (Scheme.Spec.residueFieldIsoOfField (rho q.1)).inv.hom) =
      ((ν ≫ rho).residueFieldMap b.val).hom.comp
        (Scheme.Spec.residueFieldIsoOfField ((ν ≫ rho) b.val)).inv.hom :=
    congrArg CommRingCat.Hom.hom hcompat
  refine ⟨hclosed, ?_, hb, hcompat, hAlg _ hq, hAlg _ hb, hAlg2 _ _ _ hq hb hcomp⟩
  rw [hcomp]
  exact hb

end HodgeAtoms
