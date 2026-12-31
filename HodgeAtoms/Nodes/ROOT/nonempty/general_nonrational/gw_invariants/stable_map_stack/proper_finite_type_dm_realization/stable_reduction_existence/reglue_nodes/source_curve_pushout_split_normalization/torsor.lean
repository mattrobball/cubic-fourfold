module

public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.curve_points
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules TopologicalSpace Opposite

universe u

/-- A genus-zero quasi-compact quasi-separated scheme over a field has no first cohomology of the
structure sheaf. -/
theorem subsingleton_cohomology_one_of_genusZero {K : Type u} [Field K] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of K)) [CompactSpace X] [QuasiSeparatedSpace X] (h : GenusZero π) :
    Subsingleton (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) := by
  let s : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  letI : X.Over (Spec (.of K)) := ⟨π⟩
  letI : (pullback π s).Over (Spec (.of (AlgebraicClosure K))) := ⟨pullback.snd π s⟩
  have H : IsPullback (pullback.fst π s) (pullback π s ↘ Spec (.of (AlgebraicClosure K)))
      (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) :=
    IsPullback.of_hasPullback π s
  exact (subsingleton_cohomology_unit_iff_of_isPullback H 1).1 (h (AlgebraicClosure K) s)

/-- Local sections upstairs whose differences come from downstairs differ from one global section
by sections from downstairs, when the first cohomology of the structure sheaf vanishes. -/
private theorem exists_global_section_of_subsingleton_cohomology_one {X Y : Scheme.{u}} (ν : Y ⟶ X)
    (hinj : ∀ U : X.Opens, Function.Injective (ν.app U).hom)
    [Subsingleton (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)]
    {α : Type u} (U : α → X.Opens) (hU : ⨆ a, U a = ⊤) (m : ∀ a, Γ(Y, ν ⁻¹ᵁ U a))
    (h : ∀ a b, ∃ w : Γ(X, U a ⊓ U b), (ν.app (U a ⊓ U b)).hom w =
      (Y.presheaf.map (homOfLE (ν.preimage_mono inf_le_left)).op).hom (m a) -
      (Y.presheaf.map (homOfLE (ν.preimage_mono inf_le_right)).op).hom (m b)) :
    ∃ s : Γ(Y, ⊤), ∀ a, ∃ w : Γ(X, U a), (ν.app (U a)).hom w =
      (Y.presheaf.map (homOfLE (le_top : ν ⁻¹ᵁ U a ≤ ⊤)).op).hom s - m a := by
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let N : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let f : M ⟶ (Scheme.Modules.pushforward ν).obj N :=
    SheafOfModules.unitToPushforwardObjUnit ν.toRingCatSheafHom
  have hf : ∀ (V : X.Opens) (w : Γ(X, V)), (f.app V) w = (ν.app V).hom w := fun V w => rfl
  have hfm : Mono f := by
    have : Mono ((Scheme.Modules.toPresheaf X).map f) := by
      have : ∀ V, Mono (((Scheme.Modules.toPresheaf X).map f).app V) := fun V => by
        rw [AddCommGrpCat.mono_iff_injective]
        exact hinj V.unop
      exact NatTrans.mono_of_mono_app _
    exact (Scheme.Modules.toPresheaf X).mono_of_mono_map this
  let S : ShortComplex X.Modules := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  have hex : ∀ (V : X.Opens) (z : Γ(S.X₂, V)), (S.g.app V) z = 0 →
      ∃ w : Γ(S.X₁, V), (S.f.app V) w = z := by
    intro V z hz
    let F : X.Modules ⥤ AddCommGrpCat.{u} :=
      Scheme.Modules.toPresheaf X ⋙ (evaluation _ _).obj (op V)
    have : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    have : Mono S.f := hfm
    have hF : (S.map F).Exact :=
      hS.exact.map_of_mono_of_preservesKernel F inferInstance inferInstance
    exact (ShortComplex.ab_exact_iff _).1 hF z hz
  have hnat : ∀ {V W : X.Opens} (i : V ⟶ W) (z : Γ(S.X₂, W)),
      (S.g.app V) (S.X₂.presheaf.map i.op z) = S.X₃.presheaf.map i.op ((S.g.app W) z) :=
    fun i z => ConcreteCategory.congr_hom
      (((Scheme.Modules.toPresheaf X).map S.g).naturality i.op) z
  let m' : ∀ a, Γ(S.X₂, U a) := m
  let c : ∀ a, Γ(S.X₃, U a) := fun a => (S.g.app (U a)) (m' a)
  have hc : TopCat.Presheaf.IsCompatible S.X₃.presheaf U c := by
    intro a b
    obtain ⟨w, hw⟩ := h a b
    have hw' : (S.f.app (U a ⊓ U b)) w =
        S.X₂.presheaf.map (Opens.infLELeft (U a) (U b)).op (m' a) -
        S.X₂.presheaf.map (Opens.infLERight (U a) (U b)).op (m' b) := hw
    have h0 : (S.g.app (U a ⊓ U b)) ((S.f.app (U a ⊓ U b)) w) = 0 :=
      ConcreteCategory.congr_hom (congrArg (fun φ => Scheme.Modules.Hom.app φ (U a ⊓ U b))
        S.zero) w
    rw [hw', map_sub, sub_eq_zero] at h0
    exact (hnat _ (m' a)).symm.trans (h0.trans (hnat _ (m' b)))
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨S.X₃.presheaf, S.X₃.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} X) U ⊤
    (fun a => homOfLE le_top) (le_of_eq hU.symm) c hc
  obtain ⟨s, hs⟩ := sections_surjective hS (by
    change Subsingleton (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)
    infer_instance) t
  refine ⟨s, fun a => ?_⟩
  obtain ⟨w, hw⟩ := hex (U a)
    (S.X₂.presheaf.map (homOfLE (le_top : U a ≤ ⊤)).op s - m' a) (by
    rw [map_sub, hnat, hs, sub_eq_zero]
    exact ht a)
  exact ⟨w, hw⟩

/-- The same as `exists_global_section_of_subsingleton_cohomology_one`, for a finite family of
morphisms from reduced schemes which jointly detect functions. -/
theorem exists_global_sections_of_subsingleton_cohomology_one {X : Scheme.{u}} {ι : Type u}
    [Finite ι] {Y : ι → Scheme.{u}} [∀ i, AlgebraicGeometry.IsReduced (Y i)] (ν : ∀ i, Y i ⟶ X)
    (hinj : ∀ (U : X.Opens) (w w' : Γ(X, U)),
      (∀ i, ((ν i).app U).hom w = ((ν i).app U).hom w') → w = w')
    [Subsingleton (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)]
    {α : Type u} (U : α → X.Opens) (hU : ⨆ a, U a = ⊤) (m : ∀ a i, Γ(Y i, ν i ⁻¹ᵁ U a))
    (h : ∀ a b, ∃ w : Γ(X, U a ⊓ U b), ∀ i, ((ν i).app (U a ⊓ U b)).hom w =
      ((Y i).presheaf.map (homOfLE ((ν i).preimage_mono inf_le_left)).op).hom (m a i) -
      ((Y i).presheaf.map (homOfLE ((ν i).preimage_mono inf_le_right)).op).hom (m b i)) :
    ∃ s : ∀ i, Γ(Y i, ⊤), ∀ a, ∃ w : Γ(X, U a), ∀ i, ((ν i).app (U a)).hom w =
      ((Y i).presheaf.map (homOfLE (le_top : ν i ⁻¹ᵁ U a ≤ ⊤)).op).hom (s i) - m a i := by
  let d : (∐ Y) ⟶ X := Sigma.desc ν
  have hd : ∀ i, Sigma.ι Y i ≫ d = ν i := fun i => Sigma.ι_comp_desc _ _
  have hle : ∀ (i : ι) (V : X.Opens), ν i ⁻¹ᵁ V ≤ Sigma.ι Y i ⁻¹ᵁ (d ⁻¹ᵁ V) := fun i V => by
    rw [← Scheme.Hom.comp_preimage, hd]
  have hge : ∀ (i : ι) (V : X.Opens), Sigma.ι Y i ⁻¹ᵁ (d ⁻¹ᵁ V) ≤ ν i ⁻¹ᵁ V := fun i V => by
    rw [← Scheme.Hom.comp_preimage, hd]
  have happ : ∀ (i : ι) (V : X.Opens) (w : Γ(X, V)),
      ((Sigma.ι Y i).appLE (d ⁻¹ᵁ V) (ν i ⁻¹ᵁ V) (hle i V)).hom ((d.app V).hom w) =
        ((ν i).app V).hom w := by
    intro i V w
    have : d.app V ≫ (Sigma.ι Y i).appLE (d ⁻¹ᵁ V) (ν i ⁻¹ᵁ V) (hle i V) = (ν i).app V := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.app_eq_appLE]
      simp only [hd]
    exact ConcreteCategory.congr_hom this w
  have hdisj : ∀ i j (y : Y i) (y' : Y j), Sigma.ι Y i y = Sigma.ι Y j y' → i = j := by
    intro i j y y' e
    by_contra hij
    have h1 := (disjoint_opensRange_sigmaι Y i j hij).le_bot
      (show Sigma.ι Y i y ∈ (Sigma.ι Y i).opensRange ⊓ (Sigma.ι Y j).opensRange from
        ⟨⟨y, rfl⟩, ⟨y', e.symm⟩⟩)
    exact h1.elim
  have hsurj : ∀ z : (∐ Y : Scheme.{u}), ∃ i y, Sigma.ι Y i y = z := fun z => by
    obtain ⟨⟨i, y⟩, h⟩ := (sigmaMk Y).surjective z
    exact ⟨i, y, by rw [← h, sigmaMk_mk]⟩
  have : AlgebraicGeometry.IsReduced (∐ Y) := by
    have hY : ∀ i, AlgebraicGeometry.IsReduced (Y i) := inferInstance
    have : ∀ i, AlgebraicGeometry.IsReduced ((sigmaOpenCover Y).X i) := fun i => hY i
    exact AlgebraicGeometry.IsReduced.of_openCover (∐ Y) (sigmaOpenCover Y)
  have hglue : ∀ (V : X.Opens) (t : ∀ i, Γ(Y i, ν i ⁻¹ᵁ V)),
      ∃ s : Γ(∐ Y, d ⁻¹ᵁ V), ∀ i,
        ((Sigma.ι Y i).appLE (d ⁻¹ᵁ V) (ν i ⁻¹ᵁ V) (hle i V)).hom s = t i := by
    intro V t
    obtain ⟨s, hs⟩ := exists_app_eq_of_le_of_isOpenImmersion (Sigma.ι Y) ⊤
      (fun i j y y' e _ => hdisj i j y y' e) hsurj (d ⁻¹ᵁ V) le_top
      (fun i => ((Y i).presheaf.map (homOfLE (hge i V)).op).hom (t i))
    refine ⟨s, fun i => ?_⟩
    change ((Y i).presheaf.map (homOfLE (hle i V)).op).hom (((Sigma.ι Y i).app (d ⁻¹ᵁ V)).hom s)
      = t i
    rw [hs, ← CommRingCat.comp_apply, ← Functor.map_comp]
    exact ConcreteCategory.congr_hom ((Y i).presheaf.map_id _) (t i)
  have hext : ∀ (V : X.Opens) (s s' : Γ(∐ Y, d ⁻¹ᵁ V)),
      (∀ i, ((Sigma.ι Y i).appLE (d ⁻¹ᵁ V) (ν i ⁻¹ᵁ V) (hle i V)).hom s =
        ((Sigma.ι Y i).appLE (d ⁻¹ᵁ V) (ν i ⁻¹ᵁ V) (hle i V)).hom s') → s = s' := by
    intro V s s' e
    refine eq_of_app_eq_of_jointly_surjective (Sigma.ι Y) hsurj _ _ _ fun i => ?_
    have := congrArg ((Y i).presheaf.map (homOfLE (hge i V)).op).hom (e i)
    have hcomp : (Sigma.ι Y i).appLE (d ⁻¹ᵁ V) (ν i ⁻¹ᵁ V) (hle i V) ≫
        (Y i).presheaf.map (homOfLE (hge i V)).op = (Sigma.ι Y i).app (d ⁻¹ᵁ V) := by
      rw [Scheme.Hom.appLE_map, Scheme.Hom.app_eq_appLE]
    rw [← hcomp]
    exact this
  choose μ hμ using fun a => hglue (U a) (m a)
  have hnatι : ∀ (i : ι) {V V' : X.Opens} (hV : V ≤ V') (b : Γ(∐ Y, d ⁻¹ᵁ V')),
      ((Sigma.ι Y i).appLE (d ⁻¹ᵁ V) (ν i ⁻¹ᵁ V) (hle i V)).hom
          (((∐ Y).presheaf.map (homOfLE (d.preimage_mono hV)).op).hom b) =
        ((Y i).presheaf.map (homOfLE ((ν i).preimage_mono hV)).op).hom
          (((Sigma.ι Y i).appLE (d ⁻¹ᵁ V') (ν i ⁻¹ᵁ V') (hle i V')).hom b) := by
    intro i V V' hV b
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
      Scheme.Hom.appLE_map]
  obtain ⟨s, hs⟩ := exists_global_section_of_subsingleton_cohomology_one d
    (fun V w w' e => hinj V w w' fun i => by
      rw [← happ, ← happ]
      exact congrArg _ e) U hU μ (fun a b => by
    obtain ⟨w, hw⟩ := h a b
    refine ⟨w, hext _ _ _ fun i => ?_⟩
    rw [happ, map_sub, hnatι i (inf_le_left : U a ⊓ U b ≤ U a),
      hnatι i (inf_le_right : U a ⊓ U b ≤ U b), hμ, hμ]
    exact hw i)
  refine ⟨fun i => ((Sigma.ι Y i).appLE ⊤ ⊤ le_top).hom s, fun a => ?_⟩
  obtain ⟨w, hw⟩ := hs a
  refine ⟨w, fun i => ?_⟩
  rw [← happ, hw, map_sub, hμ]
  congr 1
  dsimp only
  rw [← CommRingCat.comp_apply ((∐ Y).presheaf.map _), Scheme.Hom.map_appLE]
  exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map (Sigma.ι Y i)
    (le_top : (⊤ : (Y i).Opens) ≤ Sigma.ι Y i ⁻¹ᵁ ⊤) (homOfLE le_top).op) s).symm

end HodgeAtoms.Stack
