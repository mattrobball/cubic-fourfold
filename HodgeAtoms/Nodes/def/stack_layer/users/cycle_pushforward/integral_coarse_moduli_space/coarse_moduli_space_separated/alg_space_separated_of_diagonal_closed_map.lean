module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Diagonal
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Separatedness of an algebraic space morphism from diagonal closedness

For any algebraic space `M` and morphism `q : M ⟶ B` to a scheme `B`, the relative diagonal
`Δ_q : M ⟶ M ×_{h_B} M` is representable by monomorphisms of schemes that are locally of finite
type, locally quasi-finite and separated (by base change of the absolute diagonal of `M`). If every
scheme base change `P ⟶ V` of `Δ_q` is a closed map, then each such `P ⟶ V` is universally closed
and injective, hence a closed embedding, hence quasi-compact, hence proper and a monomorphism, hence
a closed immersion.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `M` be an algebraic space and `q : M ⟶ B` a morphism to a scheme `B` regarded as an
algebraic space. If every scheme base change `P ⟶ V` of the relative diagonal `M ⟶ M ×_{h_B} M`
is a closed map, then `q.hom : M ⟶ h_B` is separated. -/
@[blueprint "alg_space_separated_of_diagonal_closed_map"]
theorem algSpace_isSeparatedHom_of_diagonal_isClosedMap {B : Scheme.{u}}
    (M : AlgSpace.{u}) (q : M ⟶ AlgSpace.ofScheme.obj B)
    (hclosed : ∀ (V P : Scheme.{u}) (g : yoneda.obj V ⟶ pullback q.hom q.hom)
      (fst : yoneda.obj P ⟶ M.obj) (snd : P ⟶ V),
      IsPullback fst (yoneda.map snd) (pullback.diagonal q.hom) g →
      IsClosedMap snd) :
    IsSeparatedHom q.hom := by
  -- Step 1: The relative diagonal `pullback.diagonal q.hom` is a pullback of the absolute diagonal
  -- `diag M.obj` along the monomorphism `ι : pullback q.hom q.hom ⟶ M.obj ⨯ M.obj`.
  let ι : pullback q.hom q.hom ⟶ M.obj ⨯ M.obj :=
    prod.lift (pullback.fst q.hom q.hom) (pullback.snd q.hom q.hom)
  have hι_mono : Mono ι := by
    refine ⟨fun {Z} f₁ f₂ h => ?_⟩
    apply pullback.hom_ext
    · have h1 := congrArg (· ≫ prod.fst) h
      simpa [ι, Category.assoc] using h1
    · have h2 := congrArg (· ≫ prod.snd) h
      simpa [ι, Category.assoc] using h2
  have hdiag_comm : 𝟙 M.obj ≫ diag M.obj = pullback.diagonal q.hom ≫ ι := by
    apply prod.hom_ext
    · simp [ι]
    · simp [ι]
  have hpb_diag : IsPullback (𝟙 M.obj) (pullback.diagonal q.hom) (diag M.obj) ι := by
    refine IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk (𝟙 M.obj) (pullback.diagonal q.hom) hdiag_comm)
        fun s => ?_)
    have hs : s.fst ≫ pullback.diagonal q.hom = s.snd := by
      apply (cancel_mono ι).1
      rw [Category.assoc, ← hdiag_comm, Category.id_comp]
      exact s.condition
    exact ⟨s.fst, Category.comp_id s.fst, hs, fun hm _ => (Category.comp_id _).symm.trans hm⟩
  -- Step 2: By `IsAlgebraicSpace.diagonal_locallyQuasiFinite`, `diag M.obj` is representable by
  -- schemes that are locally of finite type, locally quasi-finite, separated, and monomorphisms.
  have hd := M.property.diagonal_locallyQuasiFinite
  have hrep := MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb_diag hd.rep
  refine ⟨hrep, fun V P g fst snd hpb => ?_⟩
  have hprops := hd.property (g ≫ ι) (fst ≫ 𝟙 M.obj) snd (hpb.paste_horiz hpb_diag)
  have hlft : LocallyOfFiniteType snd := hprops.1.1.1
  have hsep : IsSeparated snd := hprops.1.2
  have hmono : Mono snd := hprops.2
  -- Step 3: `snd` is universally closed because every base change of `snd` is again a base change
  -- of `pullback.diagonal q.hom`.
  have huc : UniversallyClosed snd := by
    refine ⟨fun P' W i₁ i₂ f' hpbW => ?_⟩
    have hpbY : IsPullback (yoneda.map i₁) (yoneda.map f') (yoneda.map snd) (yoneda.map i₂) :=
      hpbW.flip.map yoneda
    exact hclosed W P' (yoneda.map i₂ ≫ g) (yoneda.map i₁ ≫ fst) f' (hpbY.paste_horiz hpb)
  -- Step 4: Since `snd` is a monomorphism, it is injective; combined with being continuous and
  -- closed, it is a closed embedding, hence quasi-compact.
  have hUI : UniversallyInjective snd := inferInstance
  have hinj : Function.Injective snd :=
    hUI.universally_injective (𝟙 P) (𝟙 V) snd (IsPullback.of_id_snd (f := snd))
  have hclosed_snd : IsClosedMap snd := hclosed V P g fst snd hpb
  have hemb : Topology.IsClosedEmbedding snd :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap snd.continuous hinj hclosed_snd
  have hqc : QuasiCompact snd := by
    rw [quasiCompact_iff]
    intro U _ hUcomp
    exact hemb.isCompact_preimage hUcomp
  have hprop : IsProper snd := ⟨⟩
  exact (IsClosedImmersion.iff_isProper_and_mono snd).mpr ⟨hprop, hmono⟩

end HodgeAtoms.Stack
