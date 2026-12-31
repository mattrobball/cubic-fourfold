module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionStructureSheaf
import StacksFrontier.AlgebraicGeometry.RegularImmersion.BaseChange
import StacksFrontier.AlgebraicGeometry.RegularImmersion.Relative
import StacksFrontier.AlgebraicGeometry.Conormal.SquareEpi
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.EpiIso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf

universe u

namespace HodgeAtoms.SchemeGRR

/-- A regular closed immersion between schemes which are flat over a base stays regular, of the
same codimension, after any base change. -/
@[blueprint "scheme_grr.regular_base_change"]
theorem isRegularClosedImmersionOfCodim_baseChange {X P V X' P' T : Scheme.{u}}
    [IsLocallyNoetherian V] [IsLocallyNoetherian T] (i : X ⟶ P) [IsClosedImmersion i]
    (f : P ⟶ V) [Flat f] [LocallyOfFiniteType f] [Flat (i ≫ f)] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) (i' : X' ⟶ P') (f' : P' ⟶ T) (a : X' ⟶ X)
    (b : P' ⟶ P) (t : T ⟶ V) (sq : IsPullback a i' i b) (sq' : IsPullback b f' f t) :
    IsRegularClosedImmersionOfCodim i' r := by
  haveI : IsClosedImmersion i' := MorphismProperty.of_isPullback sq inferInstance
  haveI : Flat f' := MorphismProperty.of_isPullback sq' inferInstance
  haveI : LocallyOfFiniteType f' := MorphismProperty.of_isPullback sq' inferInstance
  haveI : Flat (i' ≫ f') := MorphismProperty.of_isPullback (sq.paste_vert sq') inferInstance
  haveI : LocallyOfFinitePresentation f' := inferInstance
  rw [isRegularClosedImmersionOfCodim_iff_kerGeneratedBy]
  intro x' hx'
  have hrange : x' ∈ Set.range i'.base := by
    rw [← i'.isClosedEmbedding.isClosed_range.closure_eq]
    exact hx'
  obtain ⟨z', rfl⟩ := hrange
  have hbi : b (i' z') = i (a z') := congrArg (fun F : X' ⟶ P => F.base z') sq.w.symm
  have ht : t (f' (i' z')) = f (b (i' z')) :=
    congrArg (fun F : P' ⟶ V => F.base (i' z')) sq'.w.symm
  obtain ⟨U₀, hxU₀, r₀, s₀, hker₀, hr₀, hwr₀⟩ :=
    (isRegularClosedImmersionOfCodim_iff_kerGeneratedBy i r).mp hreg (i (a z'))
      (subset_closure ⟨a z', rfl⟩)
  obtain ⟨V₀, hV₀, hxV₀, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp V.isBasis_affineOpens
    (show f (i (a z')) ∈ (⊤ : V.Opens) from trivial)
  obtain ⟨U, hU, hxU, hUle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp P.isBasis_affineOpens
    (show b (i' z') ∈ U₀.val ⊓ f ⁻¹ᵁ V₀ from ⟨by rw [hbi]; exact hxU₀, by rw [hbi]; exact hxV₀⟩)
  have hUU₀ : U ≤ U₀.val := hUle.trans inf_le_left
  have hUV : U ≤ f ⁻¹ᵁ V₀ := hUle.trans inf_le_right
  obtain ⟨W, hW, hzW, hWV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
    (show f' (i' z') ∈ t ⁻¹ᵁ V₀ from by change t (f' (i' z')) ∈ V₀; rw [ht, hbi]; exact hxV₀)
  set s : Fin r₀ → Γ(P, U) := fun k => P.presheaf.map (homOfLE hUU₀).op (s₀ k) with hsdef
  have hgen : IsGeneratedByOn P.toRingedSpace (definingIdealOfHom i) U s :=
    isGeneratedByOn_of_le U₀.val s₀
      (AlgebraicGeometry.isGeneratedByOn_definingIdealOfHom_of_ker_app_eq_span i U₀.property s₀ hker₀) U hUU₀
  have hqrs : RingTheory.Sequence.IsQuasiRegular Γ(P, U) (List.ofFn s) := by
    refine (forall_isQuasiRegularRel_germ_iff P U hU s).mp fun y hy => ?_
    rw [hsdef, germFamily_res U₀.val U hUU₀ s₀ y hy]
    exact (forall_isQuasiRegularRel_germ_iff P U₀.val U₀.property s₀).mpr
      (AlgebraicGeometry.isQuasiRegular_of_isWeaklyRegular _ hwr₀) y (hUU₀ hy)
  set U' : P'.Opens := b ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ W with hU'def
  have hU' : IsAffineOpen U' :=
    AlgebraicGeometry.isAffineOpen_inf_preimage_of_isPullback sq' hV₀ hU hW hUV hWV
  have hyU' : i' z' ∈ U' := ⟨hxU, hzW⟩
  have hU'U : U' ≤ b ⁻¹ᵁ U := inf_le_left
  have hPY := AlgebraicGeometry.isPushout_appLE_of_isPullback_affineOpens sq' hV₀ hU hW hUV hWV
    (Q := U') hU'def
  have hTU' : i' ⁻¹ᵁ U' ≤ a ⁻¹ᵁ (i ⁻¹ᵁ U) := by
    have hcomp : i' ⁻¹ᵁ (b ⁻¹ᵁ U) = a ⁻¹ᵁ (i ⁻¹ᵁ U) := by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq.w]
    exact hcomp.le.trans' (i'.preimage_mono hU'U)
  have hPZ := AlgebraicGeometry.isPushout_appLE_of_isPullback_affineOpens sq hU (hU.preimage i) hU'
    le_rfl hU'U (Q := i' ⁻¹ᵁ U') (inf_eq_right.mpr hTU').symm
  have hkerU : RingHom.ker (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom = Ideal.span (Set.range s) := by
    rw [Scheme.Hom.appLE_eq_app]
    exact AlgebraicGeometry.ker_app_eq_span_range i hU s hgen
  have hsurj : Function.Surjective (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom := by
    rw [Scheme.Hom.appLE_eq_app]
    exact i.app_surjective U hU
  have hflat : ((f.appLE V₀ U hUV) ≫ i.appLE U (i ⁻¹ᵁ U) le_rfl).hom.Flat := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact (i ≫ f).flat_appLE hV₀ (hU.preimage i) _
  have hqr' := (AlgebraicGeometry.isQuasiRegular_and_isH1Regular_of_isPushout_of_ker_eq_span
    (f.appLE V₀ U hUV) (t.appLE V₀ W hWV) (i.appLE U (i ⁻¹ᵁ U) le_rfl)
    hPY hsurj hflat s hkerU).1 hqrs
  have hkerU' : RingHom.ker (i'.app U').hom =
      Ideal.span (Set.range fun k => (b.appLE U U' hU'U).hom (s k)) := by
    have hk := Stacks.Flatness.ker_inl_of_isPushout hPZ.flip hsurj
    rw [Scheme.Hom.appLE_eq_app (f := i') (U := U')] at hk
    rw [hk, hkerU, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨V', hV', hx'V', slen, c, hgenV, hwrV⟩ :=
    AlgebraicGeometry.exists_affineOpen_isWeaklyRegular_generators f' i' hU'
      (fun k => (b.appLE U U' hU'U).hom (s k))
      (AlgebraicGeometry.isGeneratedByOn_definingIdealOfHom_of_ker_app_eq_span i' hU' _ hkerU') hqr' hyU'
  have hkerV : RingHom.ker (i'.app V').hom = Ideal.span (Set.range c) :=
    AlgebraicGeometry.ker_app_eq_span_range i' hV' c hgenV
  have hqrV : RingTheory.Sequence.IsQuasiRegular Γ(P', V') (List.ofFn c) :=
    AlgebraicGeometry.isQuasiRegular_of_isWeaklyRegular _ hwrV
  have hfr1 := Stacks.Conormal.fiberRank_conormalSheaf_eq_of_isQuasiRegular i' hU'
    (by rw [Conormal.coborderRange_eq_top]; exact le_top) _ hqr' hkerU' hyU'
  have hfr2 := Stacks.Conormal.fiberRank_conormalSheaf_eq_of_isQuasiRegular i' hV'
    (by rw [Conormal.coborderRange_eq_top]; exact le_top) c hqrV hkerV hx'V'
  exact ⟨⟨V', hV'⟩, hx'V', slen, c, hkerV, hfr2.symm.trans (hfr1.trans hr₀), hwrV⟩

/-- The conormal module of a regular closed immersion commutes with every base change along which
the immersion stays regular of the same codimension. -/
@[blueprint "scheme_grr.conormal_base_change"]
theorem conormalModule_baseChange {X P X' P' : Scheme.{u}} [IsLocallyNoetherian P]
    [IsLocallyNoetherian P'] (i : X ⟶ P) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) (i' : X' ⟶ P') [IsClosedImmersion i']
    (hreg' : IsRegularClosedImmersionOfCodim i' r) (a : X' ⟶ X) (b : P' ⟶ P)
    (sq : IsPullback a i' i b) :
    Nonempty ((Scheme.Modules.pullback a).obj (conormalModule i) ≅ conormalModule i') := by
  haveI := hreg.isFiniteLocallyFreeOfRank_conormalModule i
  haveI := hreg'.isFiniteLocallyFreeOfRank_conormalModule i'
  have hΦepi := Stacks.Immersion.epi_immersionConormalSheafMap i' i a b sq.flip
  haveI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((RingedSpaceModuleAdjunction.modulePullback a.toLRSHom.toShHom).obj
        (Stacks.ClosedImmersion.conormalSheaf i.liftCoborder.toLRSHom.toShHom)) r :=
    AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback a (conormalModule i) r
  haveI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (Stacks.ClosedImmersion.conormalSheaf i'.liftCoborder.toLRSHom.toShHom) r :=
    hreg'.isFiniteLocallyFreeOfRank_conormalModule i'
  have hiso := @AlgebraicGeometry.SheafOfModules.isIso_of_epi_of_isFiniteLocallyFreeOfRank X'
    _ _ (Stacks.Immersion.immersionConormalSheafMap i' i a b
      (Stacks.Immersion.toShHom_square sq.flip.w)) hΦepi r _ _
  exact ⟨@CategoryTheory.asIso _ _ _ _ (Stacks.Immersion.immersionConormalSheafMap i' i a b
    (Stacks.Immersion.toShHom_square sq.flip.w)) hiso⟩

end HodgeAtoms.SchemeGRR
