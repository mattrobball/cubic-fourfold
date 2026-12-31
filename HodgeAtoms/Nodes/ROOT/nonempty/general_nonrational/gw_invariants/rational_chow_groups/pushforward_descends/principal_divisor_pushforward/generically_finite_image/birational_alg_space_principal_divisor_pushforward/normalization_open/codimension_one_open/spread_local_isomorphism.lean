module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.isomorphism_over_dvr_point.generic_fibre_point
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.SpreadingOut
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- Let `W` and `W'` be integral schemes with `W` Noetherian and let `h : W' ⟶ W` be a proper
birational morphism: the generic point of `W'` maps to the generic point of `W` and the stalk
map at the generic points is an isomorphism. If the base change of `h` along
`Spec 𝒪_{W,y} ⟶ W` is an isomorphism, then there is an open subset `V` of `W` containing `y`
such that the restriction `h ∣_ V` is an isomorphism. -/
@[blueprint "birational_alg_space.codimension_one_open.spread_local_isomorphism"]
theorem birational_algSpace_codimension_one_open_spread_local_isomorphism
    (W W' : Scheme.{u}) [IsIntegral W] [IsIntegral W'] [IsNoetherian W]
    (h : W' ⟶ W) [IsProper h]
    (hgen : h.base (genericPoint W') = genericPoint W)
    (hbir : IsIso (h.stalkMap (genericPoint W')))
    (y : W) (hiso : IsIso (pullback.snd h (W.fromSpecStalk y))) :
    ∃ V : W.Opens, y ∈ V ∧ IsIso (h ∣_ V) := by
  haveI hIsIso : IsIso (pullback.snd h (W.fromSpecStalk y)) := hiso
  -- the induced point over the local scheme spreads out to a section `g` of `h` over an open
  have hσc : (inv (pullback.snd h (W.fromSpecStalk y)) ≫
      pullback.fst h (W.fromSpecStalk y)) ≫ h = W.fromSpecStalk y ≫ (𝟙 W) := by
    rw [Category.assoc, pullback.condition (f := h) (g := W.fromSpecStalk y),
      IsIso.inv_hom_id_assoc]
    rfl
  obtain ⟨σ, hσeq⟩ : ∃ σ : Spec (W.presheaf.stalk y) ⟶ W',
      σ ≫ h = W.fromSpecStalk y ≫ (𝟙 W) :=
    ⟨inv (pullback.snd h (W.fromSpecStalk y)) ≫ pullback.fst h (W.fromSpecStalk y), hσc⟩
  obtain ⟨V, hyV, g, -, hg⟩ :=
    @spread_out_of_isGermInjective' W W' W (𝟙 W) h _ y _ σ hσeq
  have hgι : g ≫ h = V.ι ≫ (𝟙 W) := hg
  -- the section, transported into the pullback `pullback h V.ι`
  have hw : g ≫ h = (𝟙 V.toScheme) ≫ V.ι := by
    rw [hgι, Category.comp_id, Category.id_comp]
  let hb : V.toScheme ⟶ pullback h V.ι := pullback.lift g (𝟙 V.toScheme) hw
  have hhbfst : hb ≫ pullback.fst h V.ι = g := pullback.lift_fst _ _ _
  have hhbsnd : hb ≫ pullback.snd h V.ι = 𝟙 _ := pullback.lift_snd _ _ _
  -- the generic point of `W` lies in every nonempty open, hence in `V`
  have hgpV : genericPoint W ∈ V.carrier := by
    by_contra hcon
    have hcl2 : IsClosed ((V.carrier)ᶜ : Set W) := by
      simpa using V.isOpen.isClosed_compl
    have hsub : (Set.univ : Set W) ⊆ ((V.carrier)ᶜ : Set W) := by
      rw [← (genericPoint_spec W).def]
      exact hcl2.closure_subset_iff.2 (by simpa using hcon)
    exact absurd (hsub (a := y) trivial) (by simpa using hyV)
  have hgpV' : h.base (genericPoint W') ∈ V := by
    rw [hgen]; exact hgpV
  -- the value of `g` at the lifted generic point is the generic point of `W'`
  have hgv₀ : g ⟨h.base (genericPoint W'), hgpV'⟩ = genericPoint W' := by
    refine birational_algSpace_codimension_one_open_isomorphism_over_dvr_point_generic_fibre_point
      W W' h hgen hbir _ ?_
    have e1 := congr($(hgι).base ⟨h.base (genericPoint W'), hgpV'⟩)
    simp only [Scheme.Hom.comp_base, TopCat.comp_app, Category.comp_id, Category.id_comp] at e1
    have e2 : V.ι ⟨h.base (genericPoint W'), hgpV'⟩ = h.base (genericPoint W') := rfl
    exact e1.trans (e2.trans hgen)
  -- `hb` is a closed immersion (a section of the separated morphism `pullback.snd h V.ι`)
  have hclhb : IsClosedImmersion hb := by
    haveI h1 : IsClosedImmersion (pullback.lift (𝟙 V.toScheme) hb
        (Category.id_comp (hb ≫ pullback.snd h V.ι))) := by infer_instance
    haveI hci : IsClosedImmersion (hb ≫ pullback.snd h V.ι) := by
      rw [hhbsnd]; infer_instance
    have h2 : hb = pullback.lift (𝟙 V.toScheme) hb
        (Category.id_comp (hb ≫ pullback.snd h V.ι)) ≫
        pullback.snd (hb ≫ pullback.snd h V.ι) (pullback.snd h V.ι) :=
      (pullback.lift_snd _ _ _).symm
    rw [h2]
    infer_instance
  -- the generic point of `W'`, as a point of the pullback, is dense
  obtain ⟨ξ, hξfst, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := h) (g := V.ι)
    (genericPoint W') (⟨h.base (genericPoint W'), hgpV'⟩ : V.toScheme) rfl
  have hgenξ : IsGenericPoint ξ Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro z
    simp only [Set.mem_univ, iff_true]
    rw [← (pullback.fst h V.ι).isOpenEmbedding.toIsEmbedding.isInducing.specializes_iff,
      hξfst]
    exact (genericPoint_spec W').specializes trivial
  -- `hb` is surjective: its image is closed and contains the dense generic point
  haveI hsurjhb : Surjective hb := by
    refine ⟨fun z => ?_⟩
    have hclosed : IsClosed (Set.range hb.base) := hb.isClosedEmbedding.isClosed_range
    have hmem : ξ ∈ Set.range hb.base := by
      refine ⟨⟨h.base (genericPoint W'), hgpV'⟩, ?_⟩
      apply (pullback.fst h V.ι).isOpenEmbedding.injective
      have heq : (hb ≫ pullback.fst h V.ι) ⟨h.base (genericPoint W'), hgpV'⟩
          = pullback.fst h V.ι ξ := by
        rw [hhbfst, hgv₀, hξfst]
      exact heq
    have hdense : closure {ξ} = Set.univ := hgenξ.def
    have hrange : Set.range hb.base = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      rw [← hdense]
      exact hclosed.closure_subset_iff.2 (by simpa using hmem)
    exact (hrange ▸ Set.mem_univ z : z ∈ Set.range hb.base)
  -- hence `hb` is an isomorphism with inverse `pullback.snd h V.ι`
  haveI hred : IsReduced (pullback h V.ι) :=
    isReduced_of_isOpenImmersion (pullback.fst h V.ι)
  haveI hgiso : IsIso hb := isIso_of_isClosedImmersion_of_surjective hb
  have key : hb ≫ (pullback.snd h V.ι ≫ hb) = hb ≫ (𝟙 (pullback h V.ι)) := by
    rw [← Category.assoc, hhbsnd, Category.id_comp, Category.comp_id]
  have hsndhb : pullback.snd h V.ι ≫ hb = 𝟙 _ := (cancel_epi hb).mp key
  have hsndIso : IsIso (pullback.snd h V.ι) := ⟨⟨hb, hsndhb, hhbsnd⟩⟩
  -- and `h ∣_ V` differs from `pullback.snd h V.ι` by the restriction isomorphism
  refine ⟨V, hyV, ?_⟩
  show IsIso ((pullbackRestrictIsoRestrict h V).inv ≫ pullback.snd h V.ι)
  exact IsIso.comp_isIso' (inferInstanceAs (IsIso (pullbackRestrictIsoRestrict h V).inv)) hsndIso

end HodgeAtoms.Stack
