module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "PB" => stackFiniteLocallyFree_pullback

/-- Express a surviving line as successive pullbacks along the three projections. -/
theorem bigJFixed_survivor_repull {Q H K F B : StackInGroupoids.{0}} {n : ℕ}
    (a : StackInGroupoids.Hom Q H) (k : StackInGroupoids.Hom H K) (l : StackInGroupoids.Hom K F)
    (p : StackInGroupoids.Hom Q F)
    (hp : @Iso _ Pseudofunctor.StrongTrans.homCategory p ((a.vcomp k).vcomp l))
    (E : StackFiniteLocallyFreeModule F) {x : St Q ⟶ St B} {v : x ≅ x}
    {b : St B ⟶ markedCurveStack n} {i : Fin n}
    {r : ∀ R : CommRingCat.{0}, (St Q).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤)}
    (h : BigJFixedSurvivor x v b i (PB p E) r) :
    BigJFixedSurvivor x v b i (PB a (PB k (PB l E))) r := by
  obtain ⟨hG,hS,L,hL,⟨e⟩,hl⟩ := (BigJFixedSurvivor_iff ..).mp h
  obtain ⟨t⟩ := pullback_carrier_iso_of_modification (X := Q) hp E
  exact (BigJFixedSurvivor_iff ..).mpr ⟨hG,hS,L,hL,⟨
    stackFiniteLocallyFree_pullbackCompIso a k (PB l E) ≪≫
    stackFiniteLocallyFree_pullbackCompIso (W := Q) (Z := K) (Y := F) (a.vcomp k) l E ≪≫
    t ≪≫ e⟩,hl⟩
end HodgeAtoms.Stack
