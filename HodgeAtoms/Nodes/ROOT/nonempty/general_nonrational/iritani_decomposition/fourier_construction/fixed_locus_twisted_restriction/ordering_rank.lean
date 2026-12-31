module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_scheme_base_change
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.CoproductFold
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FpqcLocalAtTarget
import StacksFrontier.AlgebraicGeometry.Descent.EtaleFpqcLocalAtTarget
import StacksFrontier.AlgebraicGeometry.FiniteEtaleColimits.SplitLocal
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleColimits
import Mathlib.Data.Fintype.Perm

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack Stacks.Morphisms
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

/-- A finite trivialization over an étale atlas gives an étale map of rank the cardinality of the index set on every scheme base change. -/
theorem bigJFixed_ordering_rank_of_fintype {S W : StackInGroupoids.{u}}
    (ν : StackInGroupoids.Hom S W) {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (I : Type) [Fintype I] (R : SpaceRep ν p)
    (hR : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅
      Over.mk R.toBase))
    {T Z : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) W) (RT : SpaceRep ν t)
    (g : Z ⟶ T) (hZ : Nonempty (Over.mk (yoneda.map g) ≅ Over.mk RT.toBase)) :
    Etale g ∧ IsFiniteLocallyFreeOfRank g (Fintype.card I) := by
  classical
  let fold (X : Scheme.{u}) := Sigma.desc fun _ : I => 𝟙 X
  have localRank (x : T) : ∃ (V : Scheme.{u}) (v : V ⟶ T), Etale v ∧ x ∈ Set.range v ∧
      Etale (pullback.snd g v) ∧ IsFiniteLocallyFreeOfRank (pullback.snd g v) (Fintype.card I) := by
    obtain ⟨V, v, u, hV, hv, he, ⟨φ⟩⟩ := exists_affine_etale_lift_through_atlas p hpEt hpSurj t x
    obtain ⟨Ru, ⟨ψu⟩⟩ := exists_spaceRep_schemeStackMap_vcomp ν p R u
    obtain ⟨Rv, ⟨ψv⟩⟩ := exists_spaceRep_schemeStackMap_vcomp ν t RT v
    let P : BaseHomProperty.{u} := fun _ T' f =>
      Nonempty (Over.mk (yoneda.map (fold T')) ≅ Over.mk f)
    have hPu : P Ru.toBase := by
      let pb := (Stacks.Etale.isPullback_sigmaDesc_id (ι := I) u).flip
      let O : Over.mk (yoneda.map (fold V)) ≅
          Over.mk (pullback.snd (yoneda.map (fold U)) (yoneda.map u)) :=
        Over.isoMk (yoneda.mapIso pb.isoPullback ≪≫ PreservesPullback.iso yoneda (fold U) u)
          (by simp only [Over.mk_hom, Iso.trans_hom, Category.assoc, PreservesPullback.iso_hom_snd,
            Functor.mapIso_hom, ← Functor.map_comp]
              exact congrArg yoneda.map pb.isoPullback_hom_snd)
      exact ⟨O ≪≫ (Over.pullback (yoneda.map u)).mapIso hR.some ≪≫ ψu.symm⟩
    obtain ⟨R', ⟨η⟩⟩ := SpaceRep.iso_congr_point (P := P) φ.symm Ru hPu
    obtain ⟨ε, hε⟩ := space_representation_iso_over_base Rv R'
    let O₀ : Over.mk (yoneda.map (pullback.snd g v)) ≅ Over.mk (pullback.snd (yoneda.map g) (yoneda.map v)) :=
      Over.isoMk (PreservesPullback.iso yoneda g v) (by simp)
    let O := O₀ ≪≫
        (Over.pullback (yoneda.map v)).mapIso hZ.some ≪≫ ψv.symm
    let O₁ : Over.mk Rv.toBase ≅ Over.mk R'.toBase := Over.isoMk ε hε
    let D := O ≪≫ O₁ ≪≫ η.symm
    let i := yoneda.preimageIso ((Over.forget _).mapIso D)
    have hi : i.hom ≫ fold V = pullback.snd g v := by
      apply yoneda.map_injective
      rw [Functor.map_comp]
      change yoneda.map (yoneda.preimage D.hom.left) ≫ _ = _
      rw [Functor.map_preimage]
      exact Over.w D.hom
    have hf : Etale (fold V) :=
      (Stacks.FundamentalGroup.finiteEtale_sigmaDesc (f := fun _ : I => 𝟙 V)
        (fun _ => ⟨inferInstance, inferInstance⟩)).2
    refine ⟨V, v, hv, he, ?_⟩
    rw [← hi]
    refine ⟨inferInstance, isFiniteLocallyFreeOfRank_precomp i _ ?_⟩
    simpa only [Nat.card_eq_fintype_card] using
      (Stacks.AlgebraicGeometry.isFiniteLocallyFreeOfRank_sigmaDesc_id (X := V) I)
  choose V v hv he het hr using localRank
  have cov : Presieve.ofArrows V v ∈ Scheme.fpqcPrecoverage T := by
    refine Scheme.fppfPrecoverage_le_fpqcPrecoverage _ ?_
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun x => ⟨x, he x⟩, fun i => ⟨inferInstance, inferInstance⟩⟩
  constructor
  · refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd (P := @Etale) cov ?_
    rintro _ _ _ ⟨i⟩
    exact het i
  · refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
      (P := IsFiniteLocallyFreeOfRank.property (Fintype.card I)) cov ?_
    rintro _ _ _ ⟨i⟩
    exact hr i

/-- A trivialization by orderings over one étale atlas determines both
étaleness and the degree on every scheme representing a base change. -/
theorem bigJFixed_ordering_rank {S W : StackInGroupoids.{u}}
    (ν : StackInGroupoids.Hom S W) {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (m : ℕ) (R : SpaceRep ν p)
    (hR : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : Equiv.Perm (Fin m) => 𝟙 U)) ≅
      Over.mk R.toBase))
    {T Z : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) W) (RT : SpaceRep ν t)
    (g : Z ⟶ T) (hZ : Nonempty (Over.mk (yoneda.map g) ≅ Over.mk RT.toBase)) :
    Etale g ∧ IsFiniteLocallyFreeOfRank g m.factorial := by
  simpa only [Fintype.card_perm, Fintype.card_fin] using
    bigJFixed_ordering_rank_of_fintype ν p hpEt hpSurj (Equiv.Perm (Fin m)) R hR t RT g hZ

end HodgeAtoms
