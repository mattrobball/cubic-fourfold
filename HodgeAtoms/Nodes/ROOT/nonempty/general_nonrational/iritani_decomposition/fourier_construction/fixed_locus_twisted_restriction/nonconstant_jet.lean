module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scalar_jet
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_component
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.exists_finite_space_quotient.etale_slice_cover.section_closed_of_separated
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

public section
open CategoryTheory AlgebraicGeometry IsLocalRing
namespace HodgeAtoms

/-- Every rational point on a nontrivial separated integral branch
locally of finite type admits a nonconstant relative dual number test. -/
theorem bigJFixed_nonconstant_jet {K : Type} [Field K] {X : Scheme.{0}}
    [IsIntegral X] [Nontrivial X] (p : X ⟶ Spec (.of K)) [IsSeparated p]
    [LocallyOfFiniteType p] (s : Spec (.of K) ⟶ X) (hs : s ≫ p = 𝟙 _) :
    ∃ u : Spec (.of (TrivSqZeroExt K K)) ⟶ X,
      u ≫ p = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)) ∧
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫ u = s ∧
      u ≫ p ≫ s ≠ u := by
  let x := s (closedPoint K)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsClosedImmersion s := Stack.isClosedImmersion_of_isSeparated_section p s hs
  have nf : ¬IsField (X.presheaf.stalk x) := by
    intro hf
    have hx := Scheme.eq_genericPoint_of_isField_stalk (X := X) (x := x) hf
    have ran : Set.range s = {x} := by
      ext y
      exact ⟨fun ⟨t,ht⟩ => ht ▸ congrArg s (Subsingleton.elim t (closedPoint K)),
        fun h => ⟨closedPoint K,(Set.mem_singleton_iff.mp h).symm⟩⟩
    have cl := s.isClosedEmbedding.isClosed_range
    rw [ran,hx] at cl
    have all := cl.closure_eq.symm.trans (genericPoint_closure X)
    obtain ⟨y,hy⟩ := exists_ne (genericPoint X)
    exact hy (Set.mem_singleton_iff.mp (show y ∈ ({genericPoint X} : Set X) by rw [all]; trivial))
  let ε : X.presheaf.stalk x ⟶ CommRingCat.of K := Scheme.stalkClosedPointTo s
  have eq : Spec.map ε ≫ X.fromSpecStalk x = s := Scheme.Spec_stalkClosedPointTo_fromSpecStalk s
  obtain ⟨a,ha⟩ := Spec.map_surjective (X.fromSpecStalk x ≫ p)
  have ae : a ≫ ε = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,ha,← Category.assoc,eq,hs,Spec.map_id]
  have ker : RingHom.ker ε.hom = maximalIdeal (X.presheaf.stalk x) :=
    ker_eq_maximalIdeal _ (fun k => ⟨a.hom k,DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ae) k⟩)
  have proj : Spec.map (ε ≫ a) ≫ X.fromSpecStalk x = X.fromSpecStalk x ≫ p ≫ s := by
    rw [Spec.map_comp,Category.assoc,eq,ha,Category.assoc]
  by_contra bad
  have fix := bigJFixed_stalk_augmentation p s hs (p ≫ s)
    (by
      intro N v hv hz
      let : Module (MulOpposite K) N := Module.compHom N (RingEquiv.toOpposite K).symm.toRingHom
      let : IsCentralScalar K N := ⟨fun _ _ => rfl⟩
      by_contra ne
      exact bad (bigJFixed_scalar_jet p s (p ≫ s)
        (by rw [← Category.assoc,hs,Category.id_comp]) v hv hz ne))
    (ε ≫ a) proj
  apply (maximalIdeal_sq_lt_maximalIdeal _ |>.mpr nf).not_ge
  intro u hu
  rw [← ker] at hu
  have h := fix u
  change a.hom (ε.hom u) - u ∈ _ at h
  rw [RingHom.mem_ker.mp hu,map_zero,zero_sub] at h
  exact neg_mem_iff.mp h

end HodgeAtoms
