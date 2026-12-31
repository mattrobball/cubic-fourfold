module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_retract.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.bundle_splitting
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.rank_partition
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.finite_sum_rank
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory



local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] smallEtaleHasDerivedCategory

/-- A torus-linearized finite locally free module with a complete moving weight presentation has rank equal to the rank of its invariant submodule plus the sum of the moving ranks. -/
theorem fixedMovingWeightRankSum
    (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (M : DifferentialStackModules (Base(G)).X)
    (hM : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (Base(G)).X.toSchPseudofunctor)) M)
    (hQ : _) (l : _) (N : MovingWeightBundlePresentation 1 G hG.1 M hQ l) (a : ℕ)
    (hz : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison (Base(G)).X).inv).obj
        (moduleWeightSubsheaf 1 G hG.1 M hQ l 1)) a)
    (hm : ∀ χ (hχ : χ ∈ N.characters), EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison (Base(G)).X).inv).obj
        (moduleWeightSubsheaf 1 G hG.1 M hQ l (Multiplicative.ofAdd χ))) (N.rank ⟨χ, hχ⟩)) :
    EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison (Base(G)).X).inv).obj M)
      (a + (N.characters.attach.map N.rank).sum) := by
  classical
  obtain ⟨idem, orth, -, hsum, -⟩ := splitTorus_moduleWeightProjectors 1 G hG.1
  let c : Option {χ // χ ∈ N.characters} → TauCeti.SplitTorus.characterGroup (Fin 1) :=
    fun j => j.elim 1 fun χ => Multiplicative.ofAdd χ.1
  have hc : Function.Injective c := by
    rintro (_ | ⟨χ, hχ⟩) (_ | ⟨χ', hχ'⟩) h
    · rfl
    · exact absurd (Multiplicative.ofAdd.injective h ▸ hχ' : (0 : Fin 1 →₀ ℤ) ∈ _) N.moving
    · exact absurd (Multiplicative.ofAdd.injective h ▸ hχ : (0 : Fin 1 →₀ ℤ) ∈ _) N.moving
    · obtain rfl : χ = χ' := Multiplicative.ofAdd.injective h
      rfl
  let e := moduleWeightProjector 1 G hG.1 M hQ l
  have hidem : ∀ χ, Limits.image.ι (e χ) ≫ Limits.factorThruImage (e χ) = 𝟙 _ := fun χ => by
    rw [← cancel_epi (Limits.factorThruImage (e χ)), ← cancel_mono (Limits.image.ι (e χ))]
    simpa [e] using idem M hQ l χ
  have horth : ∀ χ χ', χ ≠ χ' →
      Limits.image.ι (e χ) ≫ Limits.factorThruImage (e χ') = 0 := fun χ χ' h => by
    rw [← cancel_epi (Limits.factorThruImage (e χ)), ← cancel_mono (Limits.image.ι (e χ'))]
    simpa [e] using orth M hQ l χ χ' h
  have hone : ∑ j, Limits.factorThruImage (e (c j)) ≫ Limits.image.ι (e (c j)) = 𝟙 M := by
    have := hsum M hQ l
    rw [← cancel_epi (Limits.Sigma.desc
      (fun χ : ULift.{1} (TauCeti.SplitTorus.characterGroup (Fin 1)) =>
        Limits.image.ι (moduleWeightProjector 1 G hG.1 M hQ l χ.down)))]
    refine Limits.Sigma.hom_ext _ _ fun ⟨χ⟩ => ?_
    rw [Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_comp_desc_assoc, Category.comp_id]
    change Limits.image.ι (e χ) ≫ _ = Limits.image.ι (e χ)
    by_cases h : ∃ j, c j = χ
    · obtain ⟨j, rfl⟩ := h
      rw [Preadditive.comp_sum, Finset.sum_eq_single j, ← Category.assoc, hidem, Category.id_comp]
      · intro k _ hk
        rw [← Category.assoc, horth _ _ (fun h => hk (hc h).symm), Limits.zero_comp]
      · exact fun h => (h (Finset.mem_univ j)).elim
    · refine Limits.IsZero.eq_of_src (N.complete (Multiplicative.toAdd χ) (fun h0 => h ⟨none, ?_⟩)
        (fun hm => h ⟨some ⟨_, hm⟩, rfl⟩)) _ _
      exact (congrArg Multiplicative.ofAdd h0).symm
  let R := SheafOfModules.restrictScalars (structureSheafComparison (Base(G)).X).inv
  have key := etaleModuleHasRank_of_finite_sum
    (fun j => R.obj (moduleWeightSubsheaf 1 G hG.1 M hQ l (c j)))
    (fun j => j.elim a N.rank) (by rintro (_ | ⟨χ, hχ⟩); exacts [hz, hm χ hχ])
    (Finset.univ_nonempty (α := Option {χ // χ ∈ N.characters})) (R.obj M)
    (fun j => R.map (Limits.image.ι (e (c j)))) (fun j => R.map (Limits.factorThruImage (e (c j))))
    (fun j => by rw [← R.map_comp, hidem]; exact R.map_id _)
    (fun j k h => by rw [← R.map_comp, horth _ _ (fun h' => h (hc h')), R.map_zero])
    (by simp_rw [← R.map_comp]; rw [← R.map_sum, hone, R.map_id])
  have hs : ∑ j : Option {χ // χ ∈ N.characters}, j.elim a N.rank =
      a + (N.characters.attach.map N.rank).sum := by
    rw [Fintype.sum_option, ← List.sum_toFinset _ (List.nodup_attach.2 N.distinct)]
    congr 1

  exact hs ▸ key

end HodgeAtoms
