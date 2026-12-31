module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.geometric_fibre_injective
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.normalization_iso
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Isomorphism

/-!
# A proper model morphism is an isomorphism when its geometric fibres are subsingleton

Step 1 of assessment #427 for valuative uniqueness: injectivity on points from
geometric fibres (proved in `geometric_fibre_injective`), then Zariski's main
theorem in the form of Mathlib's `IsFinite.of_isProper_of_locallyQuasiFinite`
argument, combined with `isIso_fromNormalization_of_isReduced_specialFiber`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

universe u

namespace HodgeAtoms.Stack

/-- A proper morphism of models with reduced target special fibre is an isomorphism
if every geometric fibre has subsingleton fibres over closed points. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.model_iso_of_geometric_fibres"]
theorem isIso_model_of_subsingleton_geometric_fibres
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)} {M N : TauCeti.Model R K C toK} (p : M ⟶ N)
    [IsProper p.hom] [IsSeparated N.toBase]
    [AlgebraicGeometry.IsReduced (N.toBase.fiber (closedPoint (CommRingCat.of R)))]
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of R)),
      ∀ y : ↥(pullback N.toBase s), IsClosed ({y} : Set ↥(pullback N.toBase s)) →
        ∀ x₁ x₂ : ↥(pullback M.toBase s),
          Stacks.AlgebraicGeometry.baseChangeHom p.hom M.toBase N.toBase s p.overBase x₁ = y →
          Stacks.AlgebraicGeometry.baseChangeHom p.hom M.toBase N.toBase s p.overBase x₂ = y → x₁ = x₂) :
    IsIso p := by
  have hinj : Function.Injective p.hom :=
    injective_of_subsingleton_geometric_fibres p.hom p.overBase h
  haveI : LocallyQuasiFinite p.hom := by
    rw [locallyQuasiFinite_iff_finite_preimage_singleton]
    intro y
    apply Set.Subsingleton.finite
    intro a ha b hb
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb
    exact hinj (ha.trans hb.symm)
  haveI : IsIso p.hom.toNormalization :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩
  haveI : IsIso p.hom.fromNormalization :=
    isIso_fromNormalization_of_isReduced_specialFiber p
  haveI : IsIso p.hom := by
    rw [← p.hom.toNormalization_fromNormalization]
    infer_instance
  exact (TauCeti.Model.isIso_iff_isIso_hom p).mpr inferInstance

end HodgeAtoms.Stack
