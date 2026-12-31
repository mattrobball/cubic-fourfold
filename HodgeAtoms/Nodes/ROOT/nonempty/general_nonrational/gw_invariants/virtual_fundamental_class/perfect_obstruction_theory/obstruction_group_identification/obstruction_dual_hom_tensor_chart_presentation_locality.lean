module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_situations
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.affine_etale_object_is_scheme_etale_obj
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

theorem qcoh_of_schemeEtaleChart_refinements (T : Scheme.{u})
    (M : SheafOfModules.{u+1} (structureSheaf (schemeStack T).toSchPseudofunctor))
    (h : ∀ (B : Scheme.{u}) [IsAffine B] (e : B ⟶ T) [Etale e],
      ∃ (ι : Type u) (V : ι → AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
        (f : ∀ i, V i ⟶ schemeEtaleObj T e),
        Sieve.ofArrows V f ∈ etaleTopology (schemeStack T).toSchPseudofunctor (schemeEtaleObj T e) ∧
        ∀ i, (M.over (V i)).IsQuasicoherent) : M.IsQuasicoherent := by
  let J := etaleTopology (schemeStack T).toSchPseudofunctor
  let A := {V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor //
    (M.over V).IsQuasicoherent}
  let F : A → AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor := Subtype.val
  haveI : ∀ i, (M.over (F i)).IsQuasicoherent := fun i => i.property
  apply SheafOfModules.IsQuasicoherent.of_coversTop M F
  intro U
  obtain ⟨ι, W, f, hcov, ha⟩ := etale_hasEnoughObjects (X := schemeStack T) U
  refine J.transitive hcov _ ?_
  intro Y g hg
  obtain ⟨i, a, _⟩ := (Sieve.mem_ofArrows_iff W f g).mp hg
  obtain ⟨B, hB, e, he, ⟨j⟩⟩ :=
    exists_schemeEtaleObj_iso_of_isAffineEtaleObject (T := T) (W i) (ha i)
  obtain ⟨κ, V, k, hk, hqc⟩ := h B e
  refine J.superset_covering ?_ (J.pullback_stable (a ≫ j.hom) hk)
  intro Z p hp
  obtain ⟨l, b, _⟩ := (Sieve.mem_ofArrows_iff V k (p ≫ a ≫ j.hom)).mp hp
  exact ⟨⟨V l, hqc l⟩, ⟨b⟩⟩

end HodgeAtoms.Stack
