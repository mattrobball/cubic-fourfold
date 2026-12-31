module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.affine_etale_atlas_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.birational_cover.chow_cover.stacks_088U_bridge
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A fibre product over `F` is the pullback of the diagonal of `q : F ⟶ S` along the fibre product
over `S`. -/
theorem isPullback_diagonal_of_isPullback {C : Type*} [Category C] [HasPullbacks C]
    {F S U V P W : C} (q : F ⟶ S) (a : U ⟶ F) (b : V ⟶ F) {p₁ : P ⟶ U} {p₂ : P ⟶ V}
    (h : IsPullback p₁ p₂ a b) {w₁ : W ⟶ U} {w₂ : W ⟶ V}
    (hW : IsPullback w₁ w₂ (a ≫ q) (b ≫ q)) (l : P ⟶ W) (h₁ : l ≫ w₁ = p₁) (h₂ : l ≫ w₂ = p₂) :
    IsPullback (p₁ ≫ a) l (pullback.diagonal q)
      (pullback.lift (w₁ ≫ a) (w₂ ≫ b) (by simpa using hW.w)) := by
  have hw : (p₁ ≫ a) ≫ pullback.diagonal q =
      l ≫ pullback.lift (w₁ ≫ a) (w₂ ≫ b) (by simpa using hW.w) := by
    apply pullback.hom_ext
    · simp [← h₁]
    · simpa [← h₂] using h.w
  have hs₁ : ∀ s : PullbackCone (pullback.diagonal q)
      (pullback.lift (w₁ ≫ a) (w₂ ≫ b) (by simpa using hW.w)), s.fst = (s.snd ≫ w₁) ≫ a := by
    intro s; simpa using congrArg (· ≫ pullback.fst q q) s.condition
  have hs₂ : ∀ s : PullbackCone (pullback.diagonal q)
      (pullback.lift (w₁ ≫ a) (w₂ ≫ b) (by simpa using hW.w)), s.fst = (s.snd ≫ w₂) ≫ b := by
    intro s; simpa using congrArg (· ≫ pullback.snd q q) s.condition
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
    (fun s => h.lift (s.snd ≫ w₁) (s.snd ≫ w₂) ((hs₁ s).symm.trans (hs₂ s))) ?_ ?_ ?_⟩⟩
  · intro s
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ a) (h.lift_fst _ _ _)).trans (hs₁ s).symm)
  · intro s
    apply hW.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (h.lift_fst _ _ _))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (h.lift_snd _ _ _))
  · intro s m _ hm
    apply h.hom_ext
    · exact (congrArg (m ≫ ·) h₁.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ w₁) hm).trans (h.lift_fst _ _ _).symm))
    · exact (congrArg (m ≫ ·) h₂.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ w₂) hm).trans (h.lift_snd _ _ _).symm))

/-- When the diagonal of `q : F ⟶ h_B` is a closed immersion, a scheme fibre product over `F` is a
closed subscheme of the fibre product over `B`. -/
theorem isClosedImmersion_lift_of_diagonal {B U V P : Scheme.{u}} {F : SchemePresheaf.{u}}
    (q : F ⟶ yoneda.obj B)
    (hq : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (pullback.diagonal q))
    (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ F) (u : U ⟶ B) (v : V ⟶ B)
    (hu : yoneda.map u = a ≫ q) (hv : yoneda.map v = b ≫ q) {p₁ : P ⟶ U} {p₂ : P ⟶ V}
    (h : IsPullback (yoneda.map p₁) (yoneda.map p₂) a b) (l : P ⟶ pullback u v)
    (h₁ : l ≫ pullback.fst u v = p₁) (h₂ : l ≫ pullback.snd u v = p₂) :
    AlgebraicGeometry.IsClosedImmersion l := by
  have hW : IsPullback (yoneda.map (pullback.fst u v)) (yoneda.map (pullback.snd u v))
      (a ≫ q) (b ≫ q) := by
    rw [← hu, ← hv]
    exact (IsPullback.of_hasPullback u v).map yoneda
  exact hq.property _ _ l (isPullback_diagonal_of_isPullback q a b h hW (yoneda.map l)
    (by rw [← yoneda.map_comp, h₁]) (by rw [← yoneda.map_comp, h₂]))

/-- A scheme finite over a sheaf `F` whose diagonal over `B` is a closed immersion is separated
over `B`. -/
theorem isSeparated_of_finite_of_diagonal {B X₀ : Scheme.{u}} {F : SchemePresheaf.{u}}
    (q : F ⟶ yoneda.obj B)
    (hq : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (pullback.diagonal q))
    (p : yoneda.obj X₀ ⟶ F) (hp : MorphismProperty.presheaf @IsFinite p)
    (x : X₀ ⟶ B) (hx : yoneda.map x = p ≫ q) : IsSeparated x := by
  let p₁ := hp.rep.fst' p
  let p₂ := hp.rep.snd p
  have hpb : IsPullback (yoneda.map p₁) (yoneda.map p₂) p p := hp.rep.isPullback' p
  have hc : p₁ ≫ x = p₂ ≫ x := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, hx, ← Category.assoc, ← Category.assoc, hpb.w]
  let l := pullback.lift p₁ p₂ hc
  have hl : AlgebraicGeometry.IsClosedImmersion l :=
    isClosedImmersion_lift_of_diagonal q hq p p x x hx hx hpb l
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hp₂ : IsFinite p₂ := hp.property_snd p
  let δ : X₀ ⟶ hp.rep.pullback p := hp.rep.lift' (𝟙 X₀) (𝟙 X₀) rfl
  have hδ₁ : δ ≫ p₁ = 𝟙 X₀ := hp.rep.lift'_fst _ _ _
  have hδ₂ : δ ≫ p₂ = 𝟙 X₀ := hp.rep.lift'_snd _ _ _
  have hδ : AlgebraicGeometry.IsClosedImmersion δ := by
    have : AlgebraicGeometry.IsClosedImmersion (δ ≫ p₂) := by rw [hδ₂]; infer_instance
    exact AlgebraicGeometry.IsClosedImmersion.of_comp δ p₂
  have hd : pullback.diagonal x = δ ≫ l := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hδ₁, pullback.diagonal_fst]
    · rw [Category.assoc, pullback.lift_snd, hδ₂, pullback.diagonal_snd]
  exact ⟨by rw [hd]; infer_instance⟩

/-- **A finite scheme cover of an algebraic space** (Stacks 09YC (1)): an algebraic space separated
and of finite type over a Noetherian scheme receives a finite surjective morphism from a scheme,
which is itself separated and of finite type over the base. -/
theorem algSpace_exists_finiteSurjective_scheme {B : Scheme.{u}} [IsNoetherian B]
    (M : Over (AlgSpace.ofScheme.obj B))
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M)) :
    ∃ (S : Scheme.{u}) (s : yoneda.obj S ⟶ M.left.obj),
      MorphismProperty.presheaf @IsFinite s ∧ MorphismProperty.presheaf @Surjective s ∧
        IsSeparated (yoneda.preimage (s ≫ M.hom.hom)) ∧
        LocallyOfFiniteType (yoneda.preimage (s ≫ M.hom.hom)) ∧
        QuasiCompact (yoneda.preimage (s ≫ M.hom.hom)) := by
  let q : M.left.obj ⟶ yoneda.obj B := M.hom.hom
  have hq : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (pullback.diagonal q) :=
    (algebraic_space_agreement_separated M).mp hSep
  obtain ⟨U₀, a₀, het, hsurj, hU₀, hlft⟩ := exists_affine_etale_atlas_presheaf M hFT
  let u : U₀ ⟶ B := yoneda.preimage (a₀ ≫ q)
  have hu : yoneda.map u = a₀ ≫ q := yoneda.map_preimage _
  have hu_lft : LocallyOfFiniteType u := hlft
  have hu_qc : QuasiCompact u := quasiCompact_of_compactSpace u
  have hR : QuasiCompact (het.rep.fst' a₀) := by
    have hpb := het.rep.isPullback' a₀
    have hc : het.rep.fst' a₀ ≫ u = het.rep.snd a₀ ≫ u := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_comp, hu, ← Category.assoc, ← Category.assoc, hpb.w]
    have hl := isClosedImmersion_lift_of_diagonal q hq a₀ a₀ u u hu hu hpb
      (pullback.lift _ _ hc) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    rw [← pullback.lift_fst (f := u) (g := u) _ _ hc]
    infer_instance
  obtain ⟨X₀, p, hfin, hsur⟩ := exists_finite_surjective_scheme_cover M.left.obj
    M.left.property.isSheaf
    (Functor.relativelyRepresentable.diag_iff.2
      (representableDiagonal_iff.1 M.left.property.representableDiagonal))
    U₀ a₀ het hsurj hR
  let x : X₀ ⟶ B := yoneda.preimage (p ≫ q)
  have hx : yoneda.map x = p ≫ q := yoneda.map_preimage _
  have hP := het.rep.isPullback' p
  have hPfin : IsFinite (het.rep.fst' p) := hfin.property a₀ _ _ hP.flip
  have hPet : Etale (het.rep.snd p) := het.property_snd p
  have hPsurj : Surjective (het.rep.snd p) := hsurj.property_snd p
  have hcomp : het.rep.snd p ≫ x = het.rep.fst' p ≫ u := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, hu, hx, ← Category.assoc, ← Category.assoc, hP.w]
  have hx_lft : LocallyOfFiniteType x :=
    locallyOfFiniteType_of_etale_surjective_comp _ _ _ (het.rep.snd p) x hPet hPsurj
      (by rw [hcomp]; infer_instance)
  have hX₀ : CompactSpace X₀ := by
    have : CompactSpace (het.rep.pullback p) :=
      QuasiCompact.compactSpace_of_compactSpace (het.rep.fst' p)
    refine isCompact_univ_iff.mp ?_
    rw [← Set.range_eq_univ.2 hPsurj.surj]
    exact isCompact_range (het.rep.snd p).continuous
  exact ⟨X₀, p, hfin, hsur, isSeparated_of_finite_of_diagonal q hq p hfin x hx, hx_lft,
    quasiCompact_of_compactSpace x⟩

end HodgeAtoms.Stack
