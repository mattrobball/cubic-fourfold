module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_locally_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.stable_family_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointed_genusZero
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- Two families of genus-zero marked prestable curves glue at one mark of each over all schemes
over the members of an étale cover of the base. -/
theorem exists_locally_glued {T : Scheme.{u}} {n₁ n₂ k : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂)
    (e : OneNodeMarks i₁ i₂ ≃ Fin k) (X₁ : Family n₁ T) (X₂ : Family n₂ T) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T, ∀ {W : Scheme.{u}} (h : W ⟶ T),
      Sieve.ofArrows 𝒰.X 𝒰.f h → ∀ (Y₁ : Family n₁ W) (Y₂ : Family n₂ W)
        (c₁ : (CoGrothendieck.mk W Y₁ : CoGrothendieck (markedCurveStack.{u} n₁)) ⟶
          CoGrothendieck.mk T X₁)
        (c₂ : (CoGrothendieck.mk W Y₂ : CoGrothendieck (markedCurveStack.{u} n₂)) ⟶
          CoGrothendieck.mk T X₂), c₁.base = h → c₂.base = h →
        ∃ Y : Family k W, Nonempty (OneNodeCurveGlued i₁ i₂ e (familyOf Y₁) (familyOf Y₂)
          (familyOf Y)) := by
  obtain ⟨𝒰₁, h𝒰₁⟩ := (familyOf X₁).etaleLocally
  obtain ⟨𝒰₂, h𝒰₂⟩ := (familyOf X₂).etaleLocally
  haveI : Scheme.etalePrecoverage.IsStableUnderBaseChange :=
    @Scheme.instIsStableUnderBaseChangePrecoverageOfIsJointlySurjectivePreservingOfIsStableUnderBaseChange
      @Etale (Scheme.isJointlySurjectivePreserving _) inferInstance
  haveI : Scheme.etalePrecoverage.IsStableUnderComposition :=
    AlgebraicGeometry.Scheme.instIsStableUnderCompositionPrecoverageOfIsStableUnderComposition @Etale
  refine ⟨𝒰₁.bind (fun i => 𝒰₂.pullback₁ (𝒰₁.f i)), ?_⟩
  intro W h hh Y₁ Y₂ c₁ c₂ hc₁ hc₂
  obtain ⟨idx, g, hg⟩ := (Sieve.mem_ofArrows_iff _ _ h).mp hh
  obtain ⟨i, j⟩ := idx
  obtain ⟨P₁, e₁, he₁1, he₁2⟩ := h𝒰₁ i
  obtain ⟨P₂, e₂, he₂1, he₂2⟩ := h𝒰₂ j
  have hg' : g ≫ (pullback.fst (𝒰₁.f i) (𝒰₂.f j) ≫ 𝒰₁.f i) = h := hg.symm
  have e₁eq : (g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j)) ≫ 𝒰₁.f i = h :=
    (Category.assoc _ _ _).trans hg'
  have e₂eq : (g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j)) ≫ 𝒰₂.f j = h :=
    (Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) pullback.condition.symm).trans hg')
  obtain ⟨c₁', hc₁'1, hc₁'2, -⟩ := chart_pullback (familyOf X₁) (𝒰₁.f i) P₁ e₁ he₁1 he₁2
    (g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j))
  obtain ⟨c₂', hc₂'1, hc₂'2, -⟩ := chart_pullback (familyOf X₂) (𝒰₂.f j) P₂ e₂ he₂1 he₂2
    (g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j))
  obtain rfl : h = (g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j)) ≫ 𝒰₁.f i := e₁eq.symm
  -- The pulled-back first chart identifies the pulled-back first family.
  have hb₁ : c₁'.inv ≫ pullback.snd _ _ =
      yoneda.map (P₁.pullback (g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j))).toBase :=
    (Iso.inv_comp_eq c₁').mpr hc₁'1.symm
  have hm₁ : ∀ m, yoneda.map ((P₁.pullback (g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j))).marking m) ≫
        c₁'.inv =
      (((familyOf X₁).pullback ((g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j)) ≫ 𝒰₁.f i)).marking m).hom := by
    intro m
    apply pullback.hom_ext
    · calc (yoneda.map ((P₁.pullback
            (g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j))).marking m) ≫ c₁'.inv) ≫
            pullback.fst _ _
          = yoneda.map ((P₁.pullback
              (g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j))).marking m) ≫ c₁'.inv ≫
              pullback.fst _ _ := Category.assoc _ _ _
        _ = yoneda.map ((g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j)) ≫ 𝒰₁.f i) ≫
              ((familyOf X₁).marking m).hom := hc₁'2 m
        _ = (((familyOf X₁).pullback
              ((g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j)) ≫ 𝒰₁.f i)).marking m).hom ≫
              pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
    · calc (yoneda.map ((P₁.pullback
            (g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j))).marking m) ≫ c₁'.inv) ≫
            pullback.snd _ _
          = yoneda.map ((P₁.pullback
              (g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j))).marking m) ≫
              (c₁'.inv ≫ pullback.snd _ _) := Category.assoc _ _ _
        _ = yoneda.map ((P₁.pullback
              (g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j))).marking m) ≫
              yoneda.map (P₁.pullback (g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j))).toBase :=
            congrArg _ hb₁
        _ = 𝟙 _ := by
            rw [← yoneda.map_comp,
              (P₁.pullback (g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j))).marking_comp_toBase m]
            exact yoneda.map_id _
        _ = (((familyOf X₁).pullback
              ((g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j)) ≫ 𝒰₁.f i)).marking m).hom ≫
              pullback.snd _ _ := (pullback.lift_snd _ _ _).symm
  obtain ⟨μ₁⟩ := MarkedCurveFamily.nonempty_ofPointed_iso
    (P₁.pullback (g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j)))
    (F := (familyOf X₁).pullback ((g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j)) ≫ 𝒰₁.f i))
    c₁'.symm hb₁ hm₁
  -- The pulled-back second chart identifies the pulled-back second family.
  have hb₂ : c₂'.inv ≫ pullback.snd _ _ =
      yoneda.map (P₂.pullback (g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j))).toBase :=
    (Iso.inv_comp_eq c₂').mpr hc₂'1.symm
  have hm₂ : ∀ m, yoneda.map ((P₂.pullback (g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j))).marking m) ≫
        c₂'.inv =
      (((familyOf X₂).pullback ((g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j)) ≫ 𝒰₂.f j)).marking m).hom := by
    intro m
    apply pullback.hom_ext
    · calc (yoneda.map ((P₂.pullback
            (g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j))).marking m) ≫ c₂'.inv) ≫
            pullback.fst _ _
          = yoneda.map ((P₂.pullback
              (g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j))).marking m) ≫ c₂'.inv ≫
              pullback.fst _ _ := Category.assoc _ _ _
        _ = yoneda.map ((g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j)) ≫ 𝒰₂.f j) ≫
              ((familyOf X₂).marking m).hom := hc₂'2 m
        _ = (((familyOf X₂).pullback
              ((g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j)) ≫ 𝒰₂.f j)).marking m).hom ≫
              pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
    · calc (yoneda.map ((P₂.pullback
            (g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j))).marking m) ≫ c₂'.inv) ≫
            pullback.snd _ _
          = yoneda.map ((P₂.pullback
              (g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j))).marking m) ≫
              (c₂'.inv ≫ pullback.snd _ _) := Category.assoc _ _ _
        _ = yoneda.map ((P₂.pullback
              (g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j))).marking m) ≫
              yoneda.map (P₂.pullback (g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j))).toBase :=
            congrArg _ hb₂
        _ = 𝟙 _ := by
            rw [← yoneda.map_comp,
              (P₂.pullback (g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j))).marking_comp_toBase m]
            exact yoneda.map_id _
        _ = (((familyOf X₂).pullback
              ((g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j)) ≫ 𝒰₂.f j)).marking m).hom ≫
              pullback.snd _ _ := (pullback.lift_snd _ _ _).symm
  obtain ⟨μ₂⟩ := MarkedCurveFamily.nonempty_ofPointed_iso
    (P₂.pullback (g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j)))
    (F := (familyOf X₂).pullback ((g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j)) ≫ 𝒰₂.f j))
    c₂'.symm hb₂ hm₂
  -- The given arrows over W identify Y₁ and Y₂ with the pulled-back families.
  haveI : IsGroupoid (Family n₁ W) := by
    let F := markedCurveFamilies.{u} n₁
    let P : ObjectProperty (Core (MarkedCurveFamily W n₁)) := fun X => X.of.GenusZero
    have hP := P.fullyFaithfulι.reflectsIsomorphisms
    let hF : IsGroupoid (F.obj ⟨op W⟩) := isGroupoid_of_reflects_iso P.ι
    let E : Family n₁ W ⥤ F.obj ⟨op W⟩ := ShrinkHoms.inverse (F.obj ⟨op W⟩)
    have hE : E.ReflectsIsomorphisms :=
      (ShrinkHoms.equivalence (F.obj ⟨op W⟩)).fullyFaithfulInverse.reflectsIsomorphisms
    exact isGroupoid_of_reflects_iso E
  haveI := IsGroupoid.all_isIso c₁.fiber
  have μ₁Y : familyOf Y₁ ≅
      (familyOf X₁).pullback ((g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j)) ≫ 𝒰₁.f i) :=
    Eq.mpr (congrArg (fun Z => familyOf Y₁ ≅ Z)
      ((familyOf_pullback c₁.base X₁).trans
        (congrArg (fun t => MarkedCurveFamily.pullback t (familyOf X₁)) hc₁)).symm)
      (((ShrinkHoms.inverse
        ((markedCurveFamilies n₁).obj ⟨op W⟩)).mapIso (asIso c₁.fiber)).hom.hom.iso)
  haveI : IsGroupoid (Family n₂ W) := by
    let F := markedCurveFamilies.{u} n₂
    let P : ObjectProperty (Core (MarkedCurveFamily W n₂)) := fun X => X.of.GenusZero
    have hP := P.fullyFaithfulι.reflectsIsomorphisms
    let hF : IsGroupoid (F.obj ⟨op W⟩) := isGroupoid_of_reflects_iso P.ι
    let E : Family n₂ W ⥤ F.obj ⟨op W⟩ := ShrinkHoms.inverse (F.obj ⟨op W⟩)
    have hE : E.ReflectsIsomorphisms :=
      (ShrinkHoms.equivalence (F.obj ⟨op W⟩)).fullyFaithfulInverse.reflectsIsomorphisms
    exact isGroupoid_of_reflects_iso E
  haveI := IsGroupoid.all_isIso c₂.fiber
  have μ₂Y : familyOf Y₂ ≅
      (familyOf X₂).pullback ((g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j)) ≫ 𝒰₁.f i) :=
    Eq.mpr (congrArg (fun Z => familyOf Y₂ ≅ Z)
      ((familyOf_pullback c₂.base X₂).trans
        (congrArg (fun t => MarkedCurveFamily.pullback t (familyOf X₂)) hc₂)).symm)
      (((ShrinkHoms.inverse
        ((markedCurveFamilies n₂).obj ⟨op W⟩)).mapIso (asIso c₂.fiber)).hom.hom.iso)
  -- Genus zero of the pulled-back scheme families over W.
  have hgen₁ : Stack.GenusZero P₁.toBase :=
    familyOf_genusZero X₁ (𝒰₁.X i) (𝒰₁.f i) (𝒰₁.map_prop i) P₁ e₁ he₁1 he₁2
  have hgen₂ : Stack.GenusZero P₂.toBase :=
    familyOf_genusZero X₂ (𝒰₂.X j) (𝒰₂.f j) (𝒰₂.map_prop j) P₂ e₂ he₂1 he₂2
  have hgen₁' : Stack.GenusZero
      (P₁.pullback (g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j))).toBase :=
    Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback _ _) hgen₁
  have hgen₂' : Stack.GenusZero
      (P₂.pullback (g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j))).toBase :=
    Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback _ _) hgen₂
  -- Glue the scheme families over W, then transport the pieces to Y₁ and Y₂.
  obtain ⟨P, hPgen, ⟨G₀⟩⟩ := oneNodeCurveGlued_ofPointed i₁ i₂ e
    (P₁.pullback (g ≫ pullback.fst (𝒰₁.f i) (𝒰₂.f j)))
    (P₂.pullback (g ≫ pullback.snd (𝒰₁.f i) (𝒰₂.f j))) hgen₁' hgen₂'
  refine ⟨(ShrinkHoms.functor ((markedCurveFamilies k).obj ⟨op W⟩)).obj
    ⟨⟨MarkedCurveFamily.ofPointed P⟩, MarkedCurveFamily.ofPointed_genusZero hPgen⟩, ⟨?_⟩⟩
  exact (G₀.transportFirst i₁ i₂ e (μ₁Y ≪≫ μ₁.symm)).transportSecond i₁ i₂ e
    ((μ₂Y ≪≫ (eqToIso (congrArg
      (fun t => MarkedCurveFamily.pullback t (familyOf X₂)) e₂eq)).symm) ≪≫ μ₂.symm)

end HodgeAtoms
