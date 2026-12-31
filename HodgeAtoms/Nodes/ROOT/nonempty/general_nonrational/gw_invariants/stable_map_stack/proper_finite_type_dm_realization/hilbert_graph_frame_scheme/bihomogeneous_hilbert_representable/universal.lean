module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SchemeRepresentation
public import StacksFrontier.AlgebraicGeometry.Quot.PolarizedHilbertFunctionComparison
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotClosedSubschemeBaseChange
import StacksFrontier.AlgebraicGeometry.Flatness.FlatteningFunctor.WeilRestriction
import StacksFrontier.AlgebraicGeometry.Flatness.RelativelyPure.ProperSupport
import StacksFrontier.AlgebraicGeometry.Flatness.PureModules.PurityIffUniversalPurity
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change

public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.ProjectiveQuot

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- The Hilbert scheme of `ℙⁿ` over an arbitrary base, for one Hilbert polynomial, is proper
over the base and carries a universal member of `Quot^Q`. -/
private theorem exists_hilbertScheme (V : Scheme.{u}) (n : ℕ) (Q : Polynomial ℚ) :
    ∃ (H : Scheme.{u}) (h : H ⟶ V) (K₀ : Subobject (freeModule n 1 H)), IsProper h ∧
      K₀ ∈ hilbertFamilies n 1 Q H ∧
      ∀ (T : Scheme.{u}) (t : T ⟶ V) (K : Subobject (freeModule n 1 T)),
        K ∈ hilbertFamilies n 1 Q T →
          ∃! a : T ⟶ H, a ≫ h = t ∧ Stacks.AlgebraicGeometry.ProjectiveQuot.baseChange a K₀ = K := by
  obtain ⟨X, hX, ⟨e⟩⟩ := exists_isProper_iso_hilbertFunctor.{u} n 1 le_rfl Q
  set H := pullback (terminal.from X) (terminal.from V) with hH
  set x : H ⟶ X := pullback.fst _ _ with hx
  set K₀ := (e.app (op H)).inv (ULift.up x) with hK₀
  have key : ∀ {T : Scheme.{u}} (a : T ⟶ H),
      (e.app (op T)).hom (((hilbertFunctor n 1 Q).map a.op) K₀) = ULift.up (a ≫ x) := by
    intro T a
    have hnat := NatTrans.naturality_apply e.hom a.op K₀
    have h1 : (e.hom.app (op H)) K₀ = ULift.up x := (e.app (op H)).inv_hom_id_apply _
    change (e.hom.app (op T)) (((hilbertFunctor n 1 Q).map a.op) K₀) = _
    rw [hnat, h1]
    rfl
  refine ⟨H, pullback.snd _ _, K₀.1, inferInstance, K₀.2, fun T t K hK => ?_⟩
  set y : T ⟶ X := ((e.app (op T)).hom ⟨K, hK⟩).down with hy
  refine ⟨pullback.lift y t (terminal.hom_ext _ _), ⟨pullback.lift_snd _ _ _, ?_⟩, ?_⟩
  · have h2 : ((hilbertFunctor n 1 Q).map (pullback.lift y t (terminal.hom_ext _ _)).op) K₀ =
        ⟨K, hK⟩ := by
      apply (e.app (op T)).toEquiv.injective
      change (e.app (op T)).hom _ = (e.app (op T)).hom _
      rw [key, hx, pullback.lift_fst]
      rfl
    exact congrArg Subtype.val h2
  · rintro a ⟨ha, haK⟩
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      have h2 : ((hilbertFunctor n 1 Q).map a.op) K₀ = ⟨K, hK⟩ := Subtype.ext haK
      have h3 := key a
      rw [h2] at h3
      exact (congrArg ULift.down h3).symm
    · rw [pullback.lift_snd]
      exact ha

/-- The sheaf of ideals of the member of `Quot` read off a finitely presented closed immersion
is the kernel of the closed immersion. -/
private theorem idealSheafDataOfFamily_familyOfClosedImmersion {n : ℕ} {T Z : Scheme.{u}}
    (j : Z ⟶ projectiveSpaceOver n T) [IsClosedImmersion j]
    (hfp : (quotient (familyOfClosedImmersion j)).IsFinitePresentation) :
    idealSheafDataOfFamily (familyOfClosedImmersion j) hfp = j.ker := by
  refine Stacks.IdealSheaf.eq_of_pushforwardUnit_iso ?_
  have hj : j.toImage ≫ j.imageι = j := j.toImage_imageι
  exact pushforwardUnitSubschemeOfFamilyIso (familyOfClosedImmersion j) hfp ≪≫
    quotientFamilyOfClosedImmersionIso j ≪≫
    (Scheme.Modules.pushforwardCongr hj.symm).app _ ≪≫
    ((Scheme.Modules.pushforwardComp j.toImage j.imageι).app _).symm ≪≫
    (Scheme.Modules.pushforward j.imageι).mapIso
      (HodgeAtoms.pushforwardUnitIsoOfIso (asIso j.toImage))

/-- A member of `Quot_{𝒪/ℙⁿ/ℤ}` is determined by its sheaf of ideals. -/
private theorem eq_of_idealSheafDataOfFamily_eq {n : ℕ} {T : Scheme.{u}}
    (K K' : Subobject (freeModule n 1 T)) (hK : (quotient K).IsFinitePresentation)
    (hK' : (quotient K').IsFinitePresentation)
    (h : idealSheafDataOfFamily K hK = idealSheafDataOfFamily K' hK') : K = K' := by
  have h1 := @Stacks.Divisors.submodule_eq_ker_structureSheafProjection _ (idealOfFamily K)
    (isQuasicoherent_idealOfFamily K hK)
  have h2 := @Stacks.Divisors.submodule_eq_ker_structureSheafProjection _ (idealOfFamily K')
    (isQuasicoherent_idealOfFamily K' hK')
  have h3 : idealOfFamily K = idealOfFamily K' := by
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact congrArg (fun I : (projectiveSpaceOver n T).IdealSheafData =>
      Stacks.SheafOfModules.Submodule.ker (Stacks.ClosedSubscheme.structureSheafProjection I)) h
  have h5 : unitSubobject K = unitSubobject K' := by
    rw [← Scheme.Modules.submoduleSubobject_subobjectSubmodule (unitSubobject K),
      ← Scheme.Modules.submoduleSubobject_subobjectSubmodule (unitSubobject K')]
    exact congrArg Scheme.Modules.submoduleSubobject h3
  refine Subobject.map_obj_injective (freeModuleOneIso n T).hom ?_
  have h6 : ∀ S : Subobject (freeModule n 1 T),
      (Subobject.map (freeModuleOneIso n T).hom).obj S = unitSubobject S := by
    intro S
    conv_lhs => rw [← Subobject.mk_arrow S]
    exact Subobject.map_mk _ _
  rw [h6, h6, h5]

/-- The member of `Quot` cut out by the sheaf of ideals of a member is that member. -/
private theorem familyOfClosedImmersion_subschemeOfFamily {n : ℕ} {T : Scheme.{u}}
    (K : Subobject (freeModule n 1 T)) (hK : (quotient K).IsFinitePresentation) :
    familyOfClosedImmersion (subschemeOfFamilyι K hK) = K := by
  have h' : (quotient (familyOfClosedImmersion (subschemeOfFamilyι K hK))).IsFinitePresentation :=
    Stacks.SheafOfModules.IsFinitePresentation.of_iso hK
      (pushforwardUnitSubschemeOfFamilyIso K hK).symm |>
      fun h => Stacks.SheafOfModules.IsFinitePresentation.of_iso h
        (quotientFamilyOfClosedImmersionIso (subschemeOfFamilyι K hK)).symm
  refine eq_of_idealSheafDataOfFamily_eq _ _ h' hK ?_
  rw [idealSheafDataOfFamily_familyOfClosedImmersion]
  exact Scheme.IdealSheafData.ker_subschemeι _

/-- The base change of a closed immersion along a morphism is an isomorphism exactly when the
morphism factors through the closed immersion. -/
private theorem isIso_closedSubschemeBaseChange_iff {Y X S : Scheme.{u}} (i : Y ⟶ X)
    [IsClosedImmersion i] (f : X ⟶ S) (T : Over S) :
    IsIso (Stacks.Flatness.WeilRestriction.closedSubschemeBaseChange i f T) ↔
      ∃ l : pullback f T.hom ⟶ Y, l ≫ i = pullback.fst f T.hom := by
  set b := Stacks.Flatness.WeilRestriction.closedSubschemeBaseChange i f T with hb
  have hfst : b ≫ pullback.fst f T.hom = pullback.fst (i ≫ f) T.hom ≫ i := by
    simp [hb, Stacks.Flatness.WeilRestriction.closedSubschemeBaseChange]
  have hsnd : b ≫ pullback.snd f T.hom = pullback.snd (i ≫ f) T.hom := by
    simp [hb, Stacks.Flatness.WeilRestriction.closedSubschemeBaseChange]
  constructor
  · intro _
    exact ⟨inv b ≫ pullback.fst (i ≫ f) T.hom, by rw [Category.assoc, ← hfst, IsIso.inv_hom_id_assoc]⟩
  · rintro ⟨l, hl⟩
    have hw : l ≫ i ≫ f = pullback.snd f T.hom ≫ T.hom := by
      rw [← Category.assoc, hl, pullback.condition]
    set s : pullback f T.hom ⟶ pullback (i ≫ f) T.hom := pullback.lift l (pullback.snd f T.hom) hw
    have hsb : s ≫ b = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [Category.assoc, hfst, pullback.lift_fst_assoc, hl, Category.id_comp]
      · rw [Category.assoc, hsnd, pullback.lift_snd, Category.id_comp]
    have : Mono b := by
      refine ⟨fun {A} x y hxy => ?_⟩
      apply pullback.hom_ext
      · rw [← cancel_mono i, Category.assoc, Category.assoc, ← hfst, reassoc_of% hxy]
      · rw [← hsnd, reassoc_of% hxy]
    have : IsSplitEpi b := IsSplitEpi.mk' ⟨s, hsb⟩
    exact isIso_of_mono_of_isSplitEpi b

/-- For a flat closed subscheme `U` of `ℙⁿ_H` proper over `H`, the condition that a base change
of it lies inside a fixed closed subscheme is represented by a closed subscheme of `H`. -/
private theorem exists_containmentLocus {n : ℕ} {H : Scheme.{u}}
    (U E : (projectiveSpaceOver n H).IdealSheafData)
    [Flat (U.subschemeι ≫ (projectiveSpaceOver n H ↘ H))]
    [LocallyOfFinitePresentation (U.subschemeι ≫ (projectiveSpaceOver n H ↘ H))] :
    ∃ (H' : Scheme.{u}) (c : H' ⟶ H), IsClosedImmersion c ∧
      ∀ (T : Scheme.{u}) (a : T ⟶ H),
        (∃ b : T ⟶ H', b ≫ c = a) ↔
          E.comap (projectiveSpaceOverMap n a) ≤ U.comap (projectiveSpaceOverMap n a) := by
  have hP : IsProper (projectiveSpaceOver n H ↘ H) := isProper_projectiveSpaceOver n H
  set f : U.subscheme ⟶ H := U.subschemeι ≫ (projectiveSpaceOver n H ↘ H) with hf
  have : IsProper f := by rw [hf]; infer_instance
  set i : pullback E.subschemeι U.subschemeι ⟶ U.subscheme := pullback.snd _ _ with hi
  have hpure : Stacks.AlgebraicGeometry.IsSchemePureRelative f :=
    Stacks.AlgebraicGeometry.isPureRelative_of_isUniversallyPureRelative f
      (SheafOfModules.unit U.subscheme.ringCatSheaf)
      (h := Stacks.AlgebraicGeometry.isSchemeUniversallyPureRelative_of_isProper f)
  obtain ⟨W, hW, ⟨rep⟩⟩ :=
    Stacks.Flatness.weilRestriction_representableBy_closedImmersion_of_affineTests i f hpure
  refine ⟨W.left, W.hom, hW, fun T a => ?_⟩
  have h1 : (∃ b : T ⟶ W.left, b ≫ W.hom = a) ↔
      IsIso (Stacks.Flatness.WeilRestriction.closedSubschemeBaseChange i f (Over.mk a)) := by
    constructor
    · rintro ⟨b, hb⟩
      exact (rep.homEquiv (Over.homMk b hb : Over.mk a ⟶ W)).down
    · intro h
      let g := rep.homEquiv.symm (⟨h⟩ : (Stacks.Flatness.weilRestrictionFunctor i f).obj
        (op (Over.mk a)))
      exact ⟨g.left, Over.w g⟩
  rw [h1, isIso_closedSubschemeBaseChange_iff]
  change (∃ l : pullback f a ⟶ pullback E.subschemeι U.subschemeι, l ≫ i = pullback.fst f a) ↔ _
  have hpb : IsPullback (Scheme.IdealSheafData.subschemeMap
        (U.comap (projectiveSpaceOverMap n a)) U (projectiveSpaceOverMap n a)
        (U.le_map_comap _))
      ((U.comap (projectiveSpaceOverMap n a)).subschemeι ≫ (projectiveSpaceOver n T ↘ T)) f a :=
    U.isPullback_subschemeMap_comap (projectiveSpaceOver n H ↘ H)
      (isPullback_projectiveSpaceOverMap n a)
  set m := projectiveSpaceOverMap n a with hm
  set g := Scheme.IdealSheafData.subschemeMap (U.comap m) U m (U.le_map_comap _) with hg
  have hgι : g ≫ U.subschemeι = (U.comap m).subschemeι ≫ m :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have h2 : (∃ l : pullback f a ⟶ pullback E.subschemeι U.subschemeι, l ≫ i = pullback.fst f a) ↔
      ∃ k : (U.comap m).subscheme ⟶ E.subscheme, k ≫ E.subschemeι = (U.comap m).subschemeι ≫ m := by
    constructor
    · rintro ⟨l, hl⟩
      refine ⟨hpb.isoPullback.hom ≫ l ≫ pullback.fst _ _, ?_⟩
      rw [Category.assoc, Category.assoc, pullback.condition, ← hi, reassoc_of% hl,
        IsPullback.isoPullback_hom_fst_assoc, hgι]
    · rintro ⟨k, hk⟩
      have hw : (hpb.isoPullback.inv ≫ k) ≫ E.subschemeι = pullback.fst f a ≫ U.subschemeι := by
        rw [Category.assoc, hk, ← hgι, IsPullback.isoPullback_inv_fst_assoc]
      exact ⟨pullback.lift _ _ hw, pullback.lift_snd _ _ _⟩
  have h3 : (∃ k : (U.comap m).subscheme ⟶ E.subscheme,
        k ≫ E.subschemeι = (U.comap m).subschemeι ≫ m) ↔
      E ≤ ((U.comap m).subschemeι ≫ m).ker := by
    constructor
    · rintro ⟨k, hk⟩
      rw [← hk]
      exact E.ker_subschemeι.symm.le.trans (Scheme.Hom.le_ker_comp _ _)
    · intro hE
      exact ⟨IsClosedImmersion.lift E.subschemeι _ (E.ker_subschemeι.le.trans hE),
        IsClosedImmersion.lift_fac _ _ _⟩
  have h4 : ((U.comap m).subschemeι ≫ m).ker = (U.comap m).map m := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]
  rw [h2, h3, h4, Scheme.IdealSheafData.le_map_iff_comap_le]

/-- **The Hilbert scheme of closed subschemes of `ℙⁿ` contained in a fixed closed subscheme.**
Over any base `V`, for a sheaf of ideals `E` on `ℙⁿ_V` and a Hilbert polynomial `Q`, there is a
scheme proper over `V` with a universal flat family of closed subschemes of `ℙⁿ` with polynomial
`Q` lying inside the closed subscheme cut out by `E`. -/
theorem exists_universal_ideal_le (V : Scheme.{u}) (n : ℕ) (Q : Polynomial ℚ)
    (E : (projectiveSpaceOver n V).IdealSheafData) :
    ∃ (H : Scheme.{u}) (h : H ⟶ V) (U : (projectiveSpaceOver n H).IdealSheafData),
      IsProper h ∧ Flat (U.subschemeι ≫ (projectiveSpaceOver n H ↘ H)) ∧
      LocallyOfFinitePresentation (U.subschemeι ≫ (projectiveSpaceOver n H ↘ H)) ∧
      E.comap (projectiveSpaceOverMap n h) ≤ U ∧
      familyOfClosedImmersion U.subschemeι ∈ hilbertFamilies n 1 Q H ∧
      ∀ (T : Scheme.{u}) (t : T ⟶ V) (J : (projectiveSpaceOver n T).IdealSheafData),
        Flat (J.subschemeι ≫ (projectiveSpaceOver n T ↘ T)) →
        LocallyOfFinitePresentation (J.subschemeι ≫ (projectiveSpaceOver n T ↘ T)) →
        E.comap (projectiveSpaceOverMap n t) ≤ J →
        familyOfClosedImmersion J.subschemeι ∈ hilbertFamilies n 1 Q T →
          ∃! a : T ⟶ H, a ≫ h = t ∧ U.comap (projectiveSpaceOverMap n a) = J := by
  obtain ⟨H₀, h₀, K₀, hproper, hK₀, huniv⟩ := exists_hilbertScheme V n Q
  set U₀ := idealSheafDataOfFamily K₀ hK₀.1.1 with hU₀
  have hflat₀ : Flat (U₀.subschemeι ≫ (projectiveSpaceOver n H₀ ↘ H₀)) :=
    flat_subschemeOfFamilyι_comp hK₀.1
  have hlfp₀ : LocallyOfFinitePresentation (U₀.subschemeι ≫ (projectiveSpaceOver n H₀ ↘ H₀)) :=
    (finitePresentation_subschemeOfFamilyι_comp hK₀.1).1
  obtain ⟨H, c, hc, hcont⟩ :=
    exists_containmentLocus U₀ (E.comap (projectiveSpaceOverMap n h₀))
  have hE : ∀ (T : Scheme.{u}) (a : T ⟶ H₀),
      (E.comap (projectiveSpaceOverMap n h₀)).comap (projectiveSpaceOverMap n a) =
        E.comap (projectiveSpaceOverMap n (a ≫ h₀)) := by
    intro T a
    rw [← Scheme.IdealSheafData.comap_comp, projectiveSpaceOverMap_comp]
  have hpull : ∀ (T : Scheme.{u}) (a : T ⟶ H₀),
      ∃ hfp : (quotient (Stacks.AlgebraicGeometry.ProjectiveQuot.baseChange a K₀)).IsFinitePresentation,
        idealSheafDataOfFamily (Stacks.AlgebraicGeometry.ProjectiveQuot.baseChange a K₀) hfp =
          U₀.comap (projectiveSpaceOverMap n a) := by
    intro T a
    have hm := baseChange_mem_hilbertFamilies a hK₀
    exact ⟨hm.1.1, idealSheafDataOfFamily_baseChange a hK₀.1.1 hm.1.1⟩
  set U := U₀.comap (projectiveSpaceOverMap n c) with hU
  have hUsq := U₀.isPullback_subschemeMap_comap (projectiveSpaceOver n H₀ ↘ H₀)
    (isPullback_projectiveSpaceOverMap n c)
  have hfam : familyOfClosedImmersion U.subschemeι =
      Stacks.AlgebraicGeometry.ProjectiveQuot.baseChange c K₀ := by
    obtain ⟨hfp, heq⟩ := hpull H c
    have h1 := familyOfClosedImmersion_subschemeOfFamily _ hfp
    change familyOfClosedImmersion (idealSheafDataOfFamily _ hfp).subschemeι = _ at h1
    rw [heq] at h1
    exact h1
  refine ⟨H, c ≫ h₀, U, inferInstance, MorphismProperty.of_isPullback hUsq hflat₀,
    MorphismProperty.of_isPullback hUsq hlfp₀, ?_, ?_, ?_⟩
  · rw [← hE]
    exact (hcont H c).mp ⟨𝟙 _, Category.id_comp _⟩
  · rw [hfam]
    exact baseChange_mem_hilbertFamilies c hK₀
  · intro T t J hJflat hJlfp hJE hJQ
    obtain ⟨a₀, ⟨ha₀, ha₀K⟩, ha₀uniq⟩ := huniv T t _ hJQ
    have hmem : ∀ (a : T ⟶ H₀), U₀.comap (projectiveSpaceOverMap n a) = J →
        Stacks.AlgebraicGeometry.ProjectiveQuot.baseChange a K₀ =
          familyOfClosedImmersion J.subschemeι := by
      intro a ha
      obtain ⟨hfp, heq⟩ := hpull T a
      have h1 := familyOfClosedImmersion_subschemeOfFamily _ hfp
      change familyOfClosedImmersion (idealSheafDataOfFamily _ hfp).subschemeι = _ at h1
      rw [heq, ha] at h1
      exact h1.symm
    have hUa₀ : U₀.comap (projectiveSpaceOverMap n a₀) = J := by
      obtain ⟨hfp, heq⟩ := hpull T a₀
      rw [← heq]
      have h1 : ∀ (K : Subobject (freeModule n 1 T))
          (_ : K = familyOfClosedImmersion J.subschemeι)
          (hK : (quotient K).IsFinitePresentation), idealSheafDataOfFamily K hK = J := by
        intro K hK hfpK
        subst hK
        rw [idealSheafDataOfFamily_familyOfClosedImmersion]
        exact J.ker_subschemeι
      exact h1 _ ha₀K hfp
    obtain ⟨b, hb⟩ := (hcont T a₀).mpr (by rw [hE, ha₀, hUa₀]; exact hJE)
    have hcomp : ∀ a : T ⟶ H, U.comap (projectiveSpaceOverMap n a) =
        U₀.comap (projectiveSpaceOverMap n (a ≫ c)) := by
      intro a
      rw [hU, ← Scheme.IdealSheafData.comap_comp, projectiveSpaceOverMap_comp]
    refine ⟨b, ⟨by rw [← Category.assoc, hb, ha₀], by rw [hcomp, hb, hUa₀]⟩, ?_⟩
    rintro a ⟨ha, haJ⟩
    rw [hcomp] at haJ
    have h2 : a ≫ c = a₀ :=
      ha₀uniq (a ≫ c) ⟨by rw [Category.assoc, ha], hmem _ haJ⟩
    rw [← cancel_mono c, h2, hb]

end HodgeAtoms.BihomogeneousHilbert
