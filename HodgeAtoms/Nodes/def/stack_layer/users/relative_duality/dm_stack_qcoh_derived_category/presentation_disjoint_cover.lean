module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits
import Oka.Algebra.Category.ModuleCat.Sheaf.LocallySurjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presentation_disjoint_cover.restricted_kernel

import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SliceRestrictionColimits
import StacksFrontier.CategoryTheory.Sites.Modules.SliceRestrictionColimits

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe v w

/-- A section on one member of a disjoint covering family extends to the whole object by zero. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presentation_disjoint_cover.extend_section"]
private theorem exists_section_of_disjointCover {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} (M : SheafOfModules.{v} R)
    {V : C} {K : Type w} [Small.{v} K] {W : K → C} (ι : ∀ k, W k ⟶ V)
    (hcov : Sieve.ofArrows W ι ∈ J V) (hmono : ∀ k, Mono (ι k))
    (hdisj : ∀ (k l : K) {Z : C} (a : Z ⟶ W k) (b : Z ⟶ W l),
      a ≫ ι k = b ≫ ι l → k ≠ l → (⊥ : Sieve Z) ∈ J Z)
    (k : K) (s : (M.val.presheaf ⋙ forget AddCommGrpCat).obj (op (W k))) :
    ∃ t : (M.val.presheaf ⋙ forget AddCommGrpCat).obj (op V),
      (M.val.presheaf ⋙ forget AddCommGrpCat).map (ι k).op t = s ∧
      ∀ j, j ≠ k → (M.val.presheaf ⋙ forget AddCommGrpCat).map (ι j).op t = 0 := by
  classical
  let Mty := M.val.presheaf ⋙ forget AddCommGrpCat
  have hMty : Presheaf.IsSheaf J Mty := by
    exact (Presheaf.isSheaf_iff_isSheaf_forget J M.val.presheaf
      (forget AddCommGrpCat)).mp M.isSheaf
  have hMtyType : Presieve.IsSheaf J Mty :=
    (isSheaf_iff_isSheaf_of_type J Mty).mp hMty
  have hS : Presieve.IsSheafFor Mty (Presieve.ofArrows W ι) := by
    rw [Presieve.isSheafFor_iff_generate]
    exact hMtyType (Sieve.ofArrows W ι) hcov
  let x : ∀ j, Mty.obj (op (W j)) := fun j => if h : j = k then h ▸ s else 0
  have hx : Presieve.Arrows.Compatible Mty ι x := by
    intro i j Z a b hab
    by_cases hij : i = j
    · subst j
      letI := hmono i
      have hab' : a = b := (cancel_mono (ι i)).mp hab
      subst b
      rfl
    · have hempty := hdisj i j a b hab hij
      apply (hMtyType (⊥ : Sieve Z) hempty).isSeparatedFor.ext
      intro Y f hf
      simp at hf
  let hex := (Presieve.isSheafFor_arrows_iff Mty ι).mp hS x hx
  let t := Classical.choose (ExistsUnique.exists hex)
  have ht : ∀ j, Mty.map (ι j).op t = x j :=
    Classical.choose_spec (ExistsUnique.exists hex)
  refine ⟨t, ?_, ?_⟩
  · simpa [Mty, x] using ht k
  · intro j hj
    simpa [Mty, x, hj] using ht j

/-- On the slice over `V`, a morphism of sheaves of modules is an epimorphism as soon as its
restrictions along the members `ι k : W k ⟶ V` of a covering family are epimorphisms. -/
private theorem epi_of_epi_overMap {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}}
    {V : C} {K : Type w} {W : K → C} (ι : ∀ k, W k ⟶ V)
    (hcov : Sieve.ofArrows W ι ∈ J V)
    {A B : SheafOfModules.{v} (R.over V)} (f : A ⟶ B)
    (hf : ∀ k, Epi ((SheafOfModules.overMap R (ι k)).map f)) : Epi f := by
  rw [← SheafOfModules.isLocallySurjective_toSheaf_map_iff_epi]
  refine ⟨fun {U} s => ?_⟩
  rw [GrothendieckTopology.mem_over_iff]
  refine J.transitive (J.pullback_stable U.hom hcov) _ ?_
  intro Z a ha
  obtain ⟨Y, b, g', hg', hfac⟩ := ha
  obtain ⟨k⟩ := hg'
  let X : Over (W k) := Over.mk b
  let h0 : (Over.map (ι k)).obj X ⟶ U := Over.homMk a (by simpa [X] using hfac.symm)
  have := hf k
  obtain ⟨S, hS, hlift⟩ := SheafOfModules.exists_app_eq_of_epi
    ((SheafOfModules.overMap R (ι k)).map f) X (B.val.map h0.op s)
  rw [GrothendieckTopology.mem_over_iff] at hS
  refine J.superset_covering ?_ hS
  intro Z' e he
  rw [Sieve.overEquiv_iff] at he
  obtain ⟨c, hc⟩ := hlift _ he
  refine ⟨_, (Over.map (ι k)).map (Over.homMk e : Over.mk (e ≫ X.hom) ⟶ X) ≫ h0, 𝟙 _, ⟨c, ?_⟩, ?_⟩
  · refine hc.trans ?_
    rw [op_comp, Functor.map_comp]
    rfl
  · simp [h0]

/-- Local generators on a disjoint cover extend by zero to global generators. -/
private theorem exists_generatingSections_over_of_disjointCover {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} (M : SheafOfModules.{v} R)
    {V : C} {K : Type w} [Small.{v} K] {W : K → C} (ι : ∀ k, W k ⟶ V)
    (hcov : Sieve.ofArrows W ι ∈ J V) (hmono : ∀ k, Mono (ι k))
    (hdisj : ∀ (k l : K) {Z : C} (a : Z ⟶ W k) (b : Z ⟶ W l),
      a ≫ ι k = b ≫ ι l → k ≠ l → (⊥ : Sieve Z) ∈ J Z)
    (G : ∀ k, (M.over (W k)).GeneratingSections) :
    ∃ (σ : (M.over V).GeneratingSections) (e : σ.I ≃ Σ k, (G k).I),
      (∀ k i, PresheafOfModules.sections.eval (σ.s (e.symm ⟨k, i⟩)) (op (Over.mk (ι k))) =
        PresheafOfModules.sections.eval ((G k).s i) (op (Over.mk (𝟙 (W k))))) ∧
      (∀ k i l, l ≠ k →
        PresheafOfModules.sections.eval (σ.s (e.symm ⟨k, i⟩)) (op (Over.mk (ι l))) = 0) := by
  classical
  let I : Type v := Σ k' : Shrink.{v} K, (G ((equivShrink K).symm k')).I
  let e : I ≃ Σ k, (G k).I := Equiv.sigmaCongrLeft (β := fun k => (G k).I) (equivShrink K).symm
  have hTV : IsTerminal (Over.mk (𝟙 V)) := Over.mkIdTerminal
  have hext := fun k (i : (G k).I) => exists_section_of_disjointCover M ι hcov hmono hdisj k
    (PresheafOfModules.sections.eval ((G k).s i) (op (Over.mk (𝟙 (W k)))))
  choose t ht ht0 using hext
  let tt : (Σ k, (G k).I) → (M.over V).val.obj (op (Over.mk (𝟙 V))) := fun x => t x.1 x.2
  let s : I → (M.over V).sections := fun j =>
    SheafOfModules.sectionOfTerminal hTV (M.over V) (tt (e j))
  have hfrom : ∀ X : Over V, hTV.from X = Over.homMk X.hom (by simp) :=
    fun X => hTV.hom_ext _ _
  have hepi : Epi ((M.over V).freeHomEquiv.symm s) := by
    refine epi_of_epi_overMap ι hcov _ (fun k => ?_)
    let T : Over (W k) := Over.mk (𝟙 (W k))
    have hT : IsTerminal T := Over.mkIdTerminal
    let ρ := SheafOfModules.overMap R (ι k)
    let eM := (SheafOfModules.overFunctorMap R (ι k)).app M
    let φ : SheafOfModules.free (R := R.over (W k)) (G k).I ⟶ ρ.obj (SheafOfModules.free I) :=
      (ρ.obj (SheafOfModules.free I)).freeHomEquiv.symm (fun i =>
        SheafOfModules.sectionOfTerminal hT _
          (PresheafOfModules.sections.eval (SheafOfModules.freeSection (e.symm ⟨k, i⟩))
            (op ((Over.map (ι k)).obj T))))
    have hfac : φ ≫ ρ.map ((M.over V).freeHomEquiv.symm s) ≫ eM.hom = (G k).π := by
      rw [SheafOfModules.freeHomEquiv_symm_comp]
      show _ = (M.over (W k)).freeHomEquiv.symm (G k).s
      congr 1
      funext i
      refine (SheafOfModules.sectionsMap_sectionOfTerminal hT _ _).trans ?_
      conv_rhs => rw [← SheafOfModules.sectionOfTerminal_eval hT _ ((G k).s i)]
      congr 1
      have h4 : (ρ.map ((M.over V).freeHomEquiv.symm s) ≫ eM.hom).val.app (op T)
          (PresheafOfModules.sections.eval (SheafOfModules.freeSection (e.symm ⟨k, i⟩))
            (op ((Over.map (ι k)).obj T))) =
          PresheafOfModules.sections.eval (SheafOfModules.sectionsMap
            ((M.over V).freeHomEquiv.symm s) (SheafOfModules.freeSection (e.symm ⟨k, i⟩)))
            (op ((Over.map (ι k)).obj T)) := rfl
      rw [h4, SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection]
      have h1 : e (e.symm ⟨k, i⟩) = ⟨k, i⟩ := e.apply_symm_apply _
      have hfrom' : hTV.from ((Over.map (ι k)).obj T) =
          (Over.homMk (ι k) (by simp [T]) : (Over.map (ι k)).obj T ⟶ Over.mk (𝟙 V)) :=
        hTV.hom_ext _ _
      simp only [s, h1]
      rw [SheafOfModules.sectionOfTerminal_val, hfrom']
      exact ht k i
    have h1 : Epi (φ ≫ ρ.map ((M.over V).freeHomEquiv.symm s) ≫ eM.hom) := by
      rw [hfac]; infer_instance
    have h2 : Epi (ρ.map ((M.over V).freeHomEquiv.symm s) ≫ eM.hom) := epi_of_epi φ _
    have h3 : Epi ((ρ.map ((M.over V).freeHomEquiv.symm s) ≫ eM.hom) ≫ eM.inv) :=
      epi_comp _ _
    simpa using h3
  refine ⟨⟨I, s, hepi⟩, e, ?_, ?_⟩
  · intro k i
    have h1 : e (e.symm ⟨k, i⟩) = ⟨k, i⟩ := e.apply_symm_apply _
    simp only [s, h1]
    rw [SheafOfModules.sectionOfTerminal_val, hfrom]
    exact ht k i
  · intro k i l hl
    have h1 : e (e.symm ⟨k, i⟩) = ⟨k, i⟩ := e.apply_symm_apply _
    simp only [s, h1]
    rw [SheafOfModules.sectionOfTerminal_val, hfrom]
    exact ht0 k i l hl

/-- Local generators on a disjoint cover give global generators. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presentation_disjoint_cover.generating_sections"]
private theorem nonempty_generatingSections_over_of_disjointCover {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} (M : SheafOfModules.{v} R)
    {V : C} {K : Type w} [Small.{v} K] {W : K → C} (ι : ∀ k, W k ⟶ V)
    (hcov : Sieve.ofArrows W ι ∈ J V) (hmono : ∀ k, Mono (ι k))
    (hdisj : ∀ (k l : K) {Z : C} (a : Z ⟶ W k) (b : Z ⟶ W l),
      a ≫ ι k = b ≫ ι l → k ≠ l → (⊥ : Sieve Z) ∈ J Z)
    (hgen : ∀ k, Nonempty (M.over (W k)).GeneratingSections) :
    Nonempty (M.over V).GeneratingSections := by
  obtain ⟨σ, -⟩ := exists_generatingSections_over_of_disjointCover M ι hcov hmono hdisj
    (fun k => Classical.choice (hgen k))
  exact ⟨σ⟩

/-- The inclusion of a tautological generator commutes with restriction along `Over.map`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presentation_disjoint_cover.relations.overMap_ιFree"]
private theorem ιFree_overMap_mapFreeIso_hom {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} {X Y : C} (f : X ⟶ Y)
    {I : Type v} [PreservesColimitsOfShape (Discrete I) (SheafOfModules.overMap R f)] (j : I) :
    SheafOfModules.ιFree j ≫
        (SheafOfModules.mapFreeIso (SheafOfModules.overMap R f) I
          (SheafOfModules.overMapUnitIso f).symm).hom =
      (SheafOfModules.overMap R f).map (SheafOfModules.ιFree j) := by
  rw [SheafOfModules.ιFree_mapFreeIso_hom]
  change (𝟙 _) ≫ (SheafOfModules.overMap R f).map (SheafOfModules.ιFree j) =
    (SheafOfModules.overMap R f).map (SheafOfModules.ιFree j)
  rw [Category.id_comp]

/-- Restriction of a tautological section of a free sheaf along `Over.map`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presentation_disjoint_cover.relations.overMap_freeSection_eval"]
private theorem overMap_freeSection_eval {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} {X Y : C} (f : X ⟶ Y)
    {I : Type v} [PreservesColimitsOfShape (Discrete I) (SheafOfModules.overMap R f)] (j : I) :
    (SheafOfModules.mapFreeIso (SheafOfModules.overMap R f) I
        (SheafOfModules.overMapUnitIso f).symm).hom.val.app (op (Over.mk (𝟙 X)))
        (PresheafOfModules.sections.eval (SheafOfModules.freeSection (R := R.over X) j)
          (op (Over.mk (𝟙 X)))) =
      PresheafOfModules.sections.eval (SheafOfModules.freeSection (R := R.over Y) j)
        (op ((Over.map f).obj (Over.mk (𝟙 X)))) := by
  have h := congrArg (fun g : SheafOfModules.unit (R.over X) ⟶
      (SheafOfModules.overMap R f).obj (SheafOfModules.free (R := R.over Y) I) =>
      g.val.app (op (Over.mk (𝟙 X))) (1 : ((R.over X).obj.obj (op (Over.mk (𝟙 X))))))
    (ιFree_overMap_mapFreeIso_hom f j)
  exact h

/-- Evaluation of a section over `V` at an object of the slice site. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presentation_disjoint_cover.relations.eval_over"]
private theorem eval_over_of_section {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} (M : SheafOfModules.{v} R)
    {V : C} (s : (M.over V).sections) (X : Over V) :
    PresheafOfModules.sections.eval s (op X) =
      (M.val.presheaf ⋙ forget AddCommGrpCat).map X.hom.op
        (PresheafOfModules.sections.eval s (op (Over.mk (𝟙 V)))) := by
  have hTV : IsTerminal (Over.mk (𝟙 V)) := Over.mkIdTerminal
  have hfrom : ∀ X : Over V, hTV.from X = Over.homMk X.hom (by simp) :=
    fun X => hTV.hom_ext _ _
  have h := SheafOfModules.sectionOfTerminal_val hTV (M.over V)
    (PresheafOfModules.sections.eval s (op (Over.mk (𝟙 V)))) (op X)
  rw [SheafOfModules.sectionOfTerminal_eval, hfrom] at h
  exact h

/-- A tautological generator maps under `π` to the corresponding generating section. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presentation_disjoint_cover.relations.ιFree_π"]
private theorem ιFree_π_eq_generators_s {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} {V : C}
    {M : SheafOfModules.{v} (R.over V)} (G : M.GeneratingSections) (j : G.I) :
    SheafOfModules.ιFree j ≫ G.π = M.unitHomEquiv.symm (G.s j) := by
  rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
  congr 1
  exact congrFun (Equiv.apply_symm_apply _ _) _

/-- Restriction of `G.π` along a member of the covering family is the local presentation map. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presentation_disjoint_cover.relations.overMap_π"]
private theorem overMap_π_eq_of_support {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} (M : SheafOfModules.{v} R)
    {V : C} {K : Type w} [Small.{v} K] {W : K → C} (ι : ∀ k, W k ⟶ V)
    (P : ∀ k, (M.over (W k)).Presentation) (G : (M.over V).GeneratingSections)
    (e : G.I ≃ Σ k, (P k).generators.I)
    (hG : ∀ k i, PresheafOfModules.sections.eval (G.s (e.symm ⟨k, i⟩)) (op (Over.mk (ι k))) =
      PresheafOfModules.sections.eval ((P k).generators.s i) (op (Over.mk (𝟙 (W k)))))
    (k : K) [PreservesColimitsOfShape (Discrete G.I) (SheafOfModules.overMap R (ι k))] :
    (SheafOfModules.freeMap (fun i => e.symm ⟨k, i⟩) ≫
        (SheafOfModules.mapFreeIso (SheafOfModules.overMap R (ι k)) G.I
          (SheafOfModules.overMapUnitIso (ι k)).symm).hom) ≫
      (SheafOfModules.overMap R (ι k)).map G.π ≫
        ((SheafOfModules.overFunctorMap R (ι k)).app M).hom = (P k).generators.π := by
  apply (M.over (W k)).freeHomEquiv.injective
  funext i
  rw [SheafOfModules.freeHomEquiv_apply, SheafOfModules.freeHomEquiv_apply,
    SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection]
  have hsec : ∀ a b : (M.over (W k)).sections,
      PresheafOfModules.sections.eval a (op (Over.mk (𝟙 (W k)))) =
        PresheafOfModules.sections.eval b (op (Over.mk (𝟙 (W k)))) → a = b := by
    intro a b hab
    rw [← SheafOfModules.sectionOfTerminal_eval Over.mkIdTerminal _ a,
      ← SheafOfModules.sectionOfTerminal_eval Over.mkIdTerminal _ b, hab]
  apply hsec
  simp only [SheafOfModules.sectionsMap_comp,
    SheafOfModules.sectionMap_freeMap_freeSection]
  show ((SheafOfModules.overFunctorMap R (ι k)).app M).hom.val.app (op (Over.mk (𝟙 (W k))))
      (G.π.val.app (op ((Over.map (ι k)).obj (Over.mk (𝟙 (W k)))))
        ((SheafOfModules.mapFreeIso (SheafOfModules.overMap R (ι k)) G.I
            (SheafOfModules.overMapUnitIso (ι k)).symm).hom.val.app (op (Over.mk (𝟙 (W k))))
          (PresheafOfModules.sections.eval (SheafOfModules.freeSection (e.symm ⟨k, i⟩))
            (op (Over.mk (𝟙 (W k))))))) =
    PresheafOfModules.sections.eval ((P k).generators.s i) (op (Over.mk (𝟙 (W k))))
  rw [overMap_freeSection_eval]
  show PresheafOfModules.sections.eval
      (SheafOfModules.sectionsMap G.π (SheafOfModules.freeSection (e.symm ⟨k, i⟩)))
      (op ((Over.map (ι k)).obj (Over.mk (𝟙 (W k))))) =
    PresheafOfModules.sections.eval ((P k).generators.s i) (op (Over.mk (𝟙 (W k))))
  rw [SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection, eval_over_of_section]
  have hx : ((Over.map (ι k)).obj (Over.mk (𝟙 (W k)))).hom = ι k := Category.id_comp _
  rw [hx]
  exact (eval_over_of_section M (G.s _) (Over.mk (ι k))).symm.trans (hG k i)

/-- The free sheaf on the generators, restricted to one member of a covering family, splits as
the biproduct of the local free sheaf and the free sheaf on the other generators, compatibly
with the presentation map. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presentation_disjoint_cover.relations.δ"]
private theorem exists_δ_of_support {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} (M : SheafOfModules.{v} R)
    {V : C} {K : Type w} [Small.{v} K] {W : K → C} (ι : ∀ k, W k ⟶ V)
    (P : ∀ k, (M.over (W k)).Presentation) (G : (M.over V).GeneratingSections)
    (e : G.I ≃ Σ k, (P k).generators.I)
    (hG : ∀ k i, PresheafOfModules.sections.eval (G.s (e.symm ⟨k, i⟩)) (op (Over.mk (ι k))) =
      PresheafOfModules.sections.eval ((P k).generators.s i) (op (Over.mk (𝟙 (W k)))))
    (hG0 : ∀ k i l, l ≠ k →
      PresheafOfModules.sections.eval (G.s (e.symm ⟨k, i⟩)) (op (Over.mk (ι l))) = 0)
    (k : K) [PreservesColimitsOfShape (Discrete G.I) (SheafOfModules.overMap R (ι k))] :
    ∃ δ : (SheafOfModules.overMap R (ι k)).obj (SheafOfModules.free (R := R.over V) G.I) ≅
        SheafOfModules.free (R := R.over (W k)) (P k).generators.I ⊞
          SheafOfModules.free (R := R.over (W k))
            (Σ l' : Shrink.{v} {l // l ≠ k},
              (P ((equivShrink {l // l ≠ k}).symm l').1).generators.I),
      δ.hom ≫ biprod.desc (P k).generators.π 0 =
        (SheafOfModules.overMap R (ι k)).map G.π ≫
          ((SheafOfModules.overFunctorMap R (ι k)).app M).hom ∧
      biprod.inl ≫ δ.inv =
        SheafOfModules.freeMap (fun i => e.symm ⟨k, i⟩) ≫
          (SheafOfModules.mapFreeIso (SheafOfModules.overMap R (ι k)) G.I
            (SheafOfModules.overMapUnitIso (ι k)).symm).hom ∧
      ∀ x : (Σ l' : Shrink.{v} {l // l ≠ k},
          (P ((equivShrink {l // l ≠ k}).symm l').1).generators.I),
        SheafOfModules.sectionsMap (biprod.inr ≫ δ.inv) (SheafOfModules.freeSection x) =
          SheafOfModules.sectionsMap
            (SheafOfModules.mapFreeIso (SheafOfModules.overMap R (ι k)) G.I
              (SheafOfModules.overMapUnitIso (ι k)).symm).hom
            (SheafOfModules.freeSection
              (e.symm ⟨((equivShrink {l // l ≠ k}).symm x.1).1, x.2⟩)) := by
  classical
  let αk : SheafOfModules.free (R := R.over (W k)) G.I ≅
      (SheafOfModules.overMap R (ι k)).obj (SheafOfModules.free (R := R.over V) G.I) :=
    SheafOfModules.mapFreeIso _ _ (SheafOfModules.overMapUnitIso (ι k)).symm
  let τR : (Σ l' : Shrink.{v} {l // l ≠ k},
        (P ((equivShrink {l // l ≠ k}).symm l').1).generators.I) ≃
      Σ l : {l // l ≠ k}, (P l.1).generators.I :=
    Equiv.sigmaCongrLeft (β := fun l : {l // l ≠ k} => (P l.1).generators.I)
      (equivShrink {l // l ≠ k}).symm
  let τ0 : (Σ l, (P l).generators.I) ≃
      (P k).generators.I ⊕ Σ l : {l // l ≠ k}, (P l.1).generators.I :=
    { toFun := fun x => if h : x.1 = k then Sum.inl (h ▸ x.2)
        else Sum.inr ⟨⟨x.1, h⟩, x.2⟩,
      invFun := Sum.elim (fun i => ⟨k, i⟩) (fun x => ⟨x.1.1, x.2⟩),
      left_inv := by
        intro x
        obtain ⟨l, i⟩ := x
        by_cases h : l = k <;> simp [h, Sigma.ext_iff],
      right_inv := by
        intro x
        cases x with
        | inl i => simp
        | inr x =>
          obtain ⟨⟨l, hl⟩, i⟩ := x
          simp [hl] }
  let τ : (Σ l, (P l).generators.I) ≃ (P k).generators.I ⊕
      (Σ l' : Shrink.{v} {l // l ≠ k},
        (P ((equivShrink {l // l ≠ k}).symm l').1).generators.I) :=
    τ0.trans (Equiv.sumCongr (Equiv.refl _) τR.symm)
  let pe : G.I ≃ (P k).generators.I ⊕
      (Σ l' : Shrink.{v} {l // l ≠ k},
        (P ((equivShrink {l // l ≠ k}).symm l').1).generators.I) :=
    e.trans τ
  let σ : SheafOfModules.free (R := R.over (W k))
        ((P k).generators.I ⊕ (Σ l' : Shrink.{v} {l // l ≠ k},
          (P ((equivShrink {l // l ≠ k}).symm l').1).generators.I)) ≅
      SheafOfModules.free (R := R.over (W k)) (P k).generators.I ⊞
        SheafOfModules.free (R := R.over (W k))
          (Σ l' : Shrink.{v} {l // l ≠ k},
            (P ((equivShrink {l // l ≠ k}).symm l').1).generators.I) :=
    (SheafOfModules.freeSumIso _ _).symm ≪≫ (biprod.isoCoprod _ _).symm
  let δ0 : (SheafOfModules.overMap R (ι k)).obj (SheafOfModules.free (R := R.over V) G.I) ≅
      SheafOfModules.free (R := R.over (W k)) (P k).generators.I ⊞
        SheafOfModules.free (R := R.over (W k))
          (Σ l' : Shrink.{v} {l // l ≠ k},
            (P ((equivShrink {l // l ≠ k}).symm l').1).generators.I) :=
    αk.symm ≪≫ (SheafOfModules.freeFunctor (R := R.over (W k))).mapIso pe.toIso ≪≫ σ
  have hσinl_inv : biprod.inl ≫ σ.inv = SheafOfModules.freeMap Sum.inl := by simp [σ]
  have hσinr_inv : biprod.inr ≫ σ.inv = SheafOfModules.freeMap Sum.inr := by simp [σ]
  let inl' : SheafOfModules.free (R := R.over (W k)) (P k).generators.I ⟶
      SheafOfModules.free (R := R.over (W k)) (P k).generators.I ⊞
        SheafOfModules.free (R := R.over (W k))
          (Σ l' : Shrink.{v} {l // l ≠ k},
            (P ((equivShrink {l // l ≠ k}).symm l').1).generators.I) :=
    biprod.inl
  let inr' : SheafOfModules.free (R := R.over (W k))
        (Σ l' : Shrink.{v} {l // l ≠ k},
          (P ((equivShrink {l // l ≠ k}).symm l').1).generators.I) ⟶
      SheafOfModules.free (R := R.over (W k)) (P k).generators.I ⊞
        SheafOfModules.free (R := R.over (W k))
          (Σ l' : Shrink.{v} {l // l ≠ k},
            (P ((equivShrink {l // l ≠ k}).symm l').1).generators.I) :=
    biprod.inr
  have hσsec : ∀ (y : (P k).generators.I ⊕ (Σ l' : Shrink.{v} {l // l ≠ k},
        (P ((equivShrink {l // l ≠ k}).symm l').1).generators.I)),
      SheafOfModules.sectionsMap σ.hom (SheafOfModules.freeSection y) =
        Sum.elim (fun i => SheafOfModules.sectionsMap inl'
          (SheafOfModules.freeSection i))
          (fun x => SheafOfModules.sectionsMap inr'
            (SheafOfModules.freeSection x)) y := by
    intro y
    cases y with
    | inl i =>
      have h1 : SheafOfModules.sectionsMap σ.inv
          (SheafOfModules.sectionsMap inl' (SheafOfModules.freeSection i)) =
          SheafOfModules.freeSection (Sum.inl i) := by
        rw [← SheafOfModules.sectionsMap_comp, hσinl_inv,
          SheafOfModules.sectionMap_freeMap_freeSection]
      calc SheafOfModules.sectionsMap σ.hom (SheafOfModules.freeSection (Sum.inl i))
          = SheafOfModules.sectionsMap σ.hom
              (SheafOfModules.sectionsMap σ.inv
                (SheafOfModules.sectionsMap inl' (SheafOfModules.freeSection i))) := by
            rw [h1]
        _ = SheafOfModules.sectionsMap inl' (SheafOfModules.freeSection i) := by
            rw [← SheafOfModules.sectionsMap_comp, Iso.inv_hom_id,
              SheafOfModules.sectionsMap_id]
    | inr x =>
      have h1 : SheafOfModules.sectionsMap σ.inv
          (SheafOfModules.sectionsMap inr' (SheafOfModules.freeSection x)) =
          SheafOfModules.freeSection (Sum.inr x) := by
        rw [← SheafOfModules.sectionsMap_comp, hσinr_inv,
          SheafOfModules.sectionMap_freeMap_freeSection]
      calc SheafOfModules.sectionsMap σ.hom (SheafOfModules.freeSection (Sum.inr x))
          = SheafOfModules.sectionsMap σ.hom
              (SheafOfModules.sectionsMap σ.inv
                (SheafOfModules.sectionsMap inr' (SheafOfModules.freeSection x))) := by
            rw [h1]
        _ = SheafOfModules.sectionsMap inr' (SheafOfModules.freeSection x) := by
            rw [← SheafOfModules.sectionsMap_comp, Iso.inv_hom_id,
              SheafOfModules.sectionsMap_id]
  have hαsec : ∀ j, SheafOfModules.sectionsMap αk.hom (SheafOfModules.freeSection j) =
      ((SheafOfModules.overMap R (ι k)).obj
        (SheafOfModules.free (R := R.over V) G.I)).unitHomEquiv
        ((SheafOfModules.overMap R (ι k)).map (SheafOfModules.ιFree j)) := by
    intro j
    rw [← SheafOfModules.freeHomEquiv_apply]
    show ((SheafOfModules.overMap R (ι k)).obj _).unitHomEquiv
        (SheafOfModules.ιFree j ≫ αk.hom) = _
    simp only [αk]
    rw [ιFree_overMap_mapFreeIso_hom]
  have hsec : ∀ a b : (M.over (W k)).sections,
      PresheafOfModules.sections.eval a (op (Over.mk (𝟙 (W k)))) =
        PresheafOfModules.sections.eval b (op (Over.mk (𝟙 (W k)))) → a = b := by
    intro a b hab
    rw [← SheafOfModules.sectionOfTerminal_eval Over.mkIdTerminal _ a,
      ← SheafOfModules.sectionOfTerminal_eval Over.mkIdTerminal _ b, hab]
  have hpe : ∀ j, SheafOfModules.sectionsMap
      ((SheafOfModules.freeFunctor (R := R.over (W k))).mapIso pe.toIso).hom
      (SheafOfModules.freeSection j) = SheafOfModules.freeSection (pe j) := by
    intro j
    simp
  have hpe_inv : ∀ x, SheafOfModules.sectionsMap
      ((SheafOfModules.freeFunctor (R := R.over (W k))).mapIso pe.toIso).inv
      (SheafOfModules.freeSection x) = SheafOfModules.freeSection (pe.symm x) := by
    intro x
    simp
  have hδ0inv : δ0.inv = σ.inv ≫
      ((SheafOfModules.freeFunctor (R := R.over (W k))).mapIso pe.toIso).inv ≫ αk.hom := by
    rw [show δ0.inv = (σ.inv ≫
        ((SheafOfModules.freeFunctor (R := R.over (W k))).mapIso pe.toIso).inv) ≫ αk.hom from rfl]
    exact Category.assoc _ _ _
  refine ⟨δ0, ?_, ?_, ?_⟩
  ·
    refine (cancel_epi αk.hom).mp ?_
    have hαδ : αk.hom ≫ δ0.hom =
        ((SheafOfModules.freeFunctor (R := R.over (W k))).mapIso pe.toIso).hom ≫ σ.hom := by
      simp only [δ0, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
      exact Iso.trans_hom _ _
    rw [← Category.assoc, hαδ]
    apply (M.over (W k)).freeHomEquiv.injective
    funext j
    obtain ⟨⟨k', i⟩, rfl⟩ := e.symm.surjective j
    by_cases hk : k' = k
    · cases hk.symm
      have hpe1 : pe (e.symm ⟨k, i⟩) = Sum.inl i := by simp [pe, τ, τ0]
      have hLHS : SheafOfModules.sectionsMap
          ((((SheafOfModules.freeFunctor (R := R.over (W k))).mapIso pe.toIso).hom ≫ σ.hom) ≫
            biprod.desc (P k).generators.π 0)
          (SheafOfModules.freeSection (e.symm ⟨k, i⟩)) = (P k).generators.s i := by
        show SheafOfModules.sectionsMap (biprod.desc (P k).generators.π 0)
          (SheafOfModules.sectionsMap σ.hom
            (SheafOfModules.sectionsMap
              ((SheafOfModules.freeFunctor (R := R.over (W k))).mapIso pe.toIso).hom
              (SheafOfModules.freeSection (e.symm ⟨k, i⟩)))) = (P k).generators.s i
        erw [hpe, hpe1]
        simp only [hσsec, Sum.elim_inl, ← SheafOfModules.sectionsMap_comp, inl',
          biprod.inl_desc, SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection]
      have hRHS : SheafOfModules.sectionsMap
          (αk.hom ≫ (SheafOfModules.overMap R (ι k)).map G.π ≫
            ((SheafOfModules.overFunctorMap R (ι k)).app M).hom)
          (SheafOfModules.freeSection (e.symm ⟨k, i⟩)) = (P k).generators.s i := by
        apply hsec
        show ((SheafOfModules.overFunctorMap R (ι k)).app M).hom.val.app
            (op (Over.mk (𝟙 (W k))))
            (G.π.val.app (op ((Over.map (ι k)).obj (Over.mk (𝟙 (W k)))))
              (αk.hom.val.app (op (Over.mk (𝟙 (W k))))
                (PresheafOfModules.sections.eval
                  (SheafOfModules.freeSection (e.symm ⟨k, i⟩))
                  (op (Over.mk (𝟙 (W k))))))) =
          PresheafOfModules.sections.eval ((P k).generators.s i) (op (Over.mk (𝟙 (W k))))
        have hαapp : αk.hom.val.app (op (Over.mk (𝟙 (W k))))
            (PresheafOfModules.sections.eval
              (SheafOfModules.freeSection (e.symm ⟨k, i⟩)) (op (Over.mk (𝟙 (W k))))) =
            PresheafOfModules.sections.eval (SheafOfModules.freeSection (e.symm ⟨k, i⟩))
              (op ((Over.map (ι k)).obj (Over.mk (𝟙 (W k))))) :=
          overMap_freeSection_eval (ι k) _
        rw [hαapp]
        show PresheafOfModules.sections.eval
            (SheafOfModules.sectionsMap G.π
              (SheafOfModules.freeSection (e.symm ⟨k, i⟩)))
            (op ((Over.map (ι k)).obj (Over.mk (𝟙 (W k))))) =
          PresheafOfModules.sections.eval ((P k).generators.s i) (op (Over.mk (𝟙 (W k))))
        rw [SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection, eval_over_of_section]
        have hx : ((Over.map (ι k)).obj (Over.mk (𝟙 (W k)))).hom = ι k :=
          Category.id_comp _
        rw [hx]
        exact (eval_over_of_section M (G.s _) (Over.mk (ι k))).symm.trans (hG k i)
      show SheafOfModules.sectionsMap
          ((((SheafOfModules.freeFunctor (R := R.over (W k))).mapIso pe.toIso).hom ≫ σ.hom) ≫
            biprod.desc (P k).generators.π 0) (SheafOfModules.freeSection (e.symm ⟨k, i⟩)) =
        SheafOfModules.sectionsMap
          (αk.hom ≫ (SheafOfModules.overMap R (ι k)).map G.π ≫
            ((SheafOfModules.overFunctorMap R (ι k)).app M).hom)
          (SheafOfModules.freeSection (e.symm ⟨k, i⟩))
      rw [hLHS, hRHS]
    · obtain ⟨x, hx⟩ : ∃ x : (Σ l' : Shrink.{v} {l // l ≠ k},
          (P ((equivShrink {l // l ≠ k}).symm l').1).generators.I),
          pe (e.symm ⟨k', i⟩) = Sum.inr x :=
        ⟨τR.symm ⟨⟨k', hk⟩, i⟩, by simp [pe, τ, τ0, hk]⟩
      apply hsec
      have hL : PresheafOfModules.sections.eval
          (SheafOfModules.sectionsMap
            ((((SheafOfModules.freeFunctor (R := R.over (W k))).mapIso pe.toIso).hom ≫ σ.hom) ≫
              biprod.desc (P k).generators.π 0)
            (SheafOfModules.freeSection (e.symm ⟨k', i⟩))) (op (Over.mk (𝟙 (W k)))) = 0 := by
        show PresheafOfModules.sections.eval
          (SheafOfModules.sectionsMap (biprod.desc (P k).generators.π 0)
            (SheafOfModules.sectionsMap σ.hom
              (SheafOfModules.sectionsMap
                ((SheafOfModules.freeFunctor (R := R.over (W k))).mapIso pe.toIso).hom
                (SheafOfModules.freeSection (e.symm ⟨k', i⟩)))))
          (op (Over.mk (𝟙 (W k)))) = 0
        erw [hpe, hx, hσsec, Sum.elim_inr, ← SheafOfModules.sectionsMap_comp]
        simp only [inr', biprod.inr_desc]
        show ((0 : SheafOfModules.free (R := R.over (W k))
            (Σ l' : Shrink.{v} {l // l ≠ k},
              (P ((equivShrink {l // l ≠ k}).symm l').1).generators.I) ⟶
            M.over (W k)).val.app (op (Over.mk (𝟙 (W k)))))
            (PresheafOfModules.sections.eval
              (SheafOfModules.freeSection x) (op (Over.mk (𝟙 (W k))))) = 0
        rw [show (0 : SheafOfModules.free (R := R.over (W k))
            (Σ l' : Shrink.{v} {l // l ≠ k},
              (P ((equivShrink {l // l ≠ k}).symm l').1).generators.I) ⟶
            M.over (W k)).val.app (op (Over.mk (𝟙 (W k)))) = 0 from rfl]
        rfl
      have hR : PresheafOfModules.sections.eval
          (SheafOfModules.sectionsMap
            (αk.hom ≫ (SheafOfModules.overMap R (ι k)).map G.π ≫
              ((SheafOfModules.overFunctorMap R (ι k)).app M).hom)
            (SheafOfModules.freeSection (e.symm ⟨k', i⟩))) (op (Over.mk (𝟙 (W k)))) = 0 := by
        show ((SheafOfModules.overFunctorMap R (ι k)).app M).hom.val.app
            (op (Over.mk (𝟙 (W k))))
            (G.π.val.app (op ((Over.map (ι k)).obj (Over.mk (𝟙 (W k)))))
              (αk.hom.val.app (op (Over.mk (𝟙 (W k))))
                (PresheafOfModules.sections.eval
                  (SheafOfModules.freeSection (e.symm ⟨k', i⟩))
                  (op (Over.mk (𝟙 (W k))))))) = 0
        have hαapp : αk.hom.val.app (op (Over.mk (𝟙 (W k))))
            (PresheafOfModules.sections.eval
              (SheafOfModules.freeSection (e.symm ⟨k', i⟩)) (op (Over.mk (𝟙 (W k))))) =
            PresheafOfModules.sections.eval (SheafOfModules.freeSection (e.symm ⟨k', i⟩))
              (op ((Over.map (ι k)).obj (Over.mk (𝟙 (W k))))) :=
          overMap_freeSection_eval (ι k) _
        rw [hαapp]
        show PresheafOfModules.sections.eval
            (SheafOfModules.sectionsMap G.π
              (SheafOfModules.freeSection (e.symm ⟨k', i⟩)))
            (op ((Over.map (ι k)).obj (Over.mk (𝟙 (W k))))) = 0
        rw [SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection, eval_over_of_section]
        have hx2 : ((Over.map (ι k)).obj (Over.mk (𝟙 (W k)))).hom = ι k :=
          Category.id_comp _
        rw [hx2]
        exact (eval_over_of_section M (G.s _) (Over.mk (ι k))).symm.trans
          (hG0 _ i _ (Ne.symm hk))
      show PresheafOfModules.sections.eval
          (SheafOfModules.sectionsMap
            ((((SheafOfModules.freeFunctor (R := R.over (W k))).mapIso pe.toIso).hom ≫ σ.hom) ≫
              biprod.desc (P k).generators.π 0) (SheafOfModules.freeSection (e.symm ⟨k', i⟩)))
          (op (Over.mk (𝟙 (W k)))) =
        PresheafOfModules.sections.eval
          (SheafOfModules.sectionsMap
            (αk.hom ≫ (SheafOfModules.overMap R (ι k)).map G.π ≫
              ((SheafOfModules.overFunctorMap R (ι k)).app M).hom)
            (SheafOfModules.freeSection (e.symm ⟨k', i⟩))) (op (Over.mk (𝟙 (W k))))
      exact hL.trans hR.symm
  · apply ((SheafOfModules.overMap R (ι k)).obj
      (SheafOfModules.free (R := R.over V) G.I)).freeHomEquiv.injective
    funext i
    have hpe_symm_inl : pe.symm (Sum.inl i) = e.symm ⟨k, i⟩ := by simp [pe, τ, τ0]
    calc SheafOfModules.sectionsMap (biprod.inl ≫ δ0.inv) (SheafOfModules.freeSection i)
        = SheafOfModules.sectionsMap δ0.inv
            (SheafOfModules.sectionsMap biprod.inl (SheafOfModules.freeSection i)) := by
          rw [← SheafOfModules.sectionsMap_comp]
      _ = SheafOfModules.sectionsMap αk.hom
            (SheafOfModules.freeSection (e.symm ⟨k, i⟩)) := by
          rw [hδ0inv]
          simp only [SheafOfModules.sectionsMap_comp]
          rw [show SheafOfModules.sectionsMap σ.inv
              (SheafOfModules.sectionsMap biprod.inl (SheafOfModules.freeSection i)) =
              SheafOfModules.freeSection (Sum.inl i) from by
            rw [← SheafOfModules.sectionsMap_comp, hσinl_inv,
              SheafOfModules.sectionMap_freeMap_freeSection]]
          show SheafOfModules.sectionsMap αk.hom
            (SheafOfModules.sectionsMap
              ((SheafOfModules.freeFunctor (R := R.over (W k))).mapIso pe.toIso).inv
              (SheafOfModules.freeSection (Sum.inl i))) =
            SheafOfModules.sectionsMap αk.hom (SheafOfModules.freeSection (e.symm ⟨k, i⟩))
          erw [hpe_inv, hpe_symm_inl]
      _ = SheafOfModules.sectionsMap
            (SheafOfModules.freeMap (fun i => e.symm ⟨k, i⟩) ≫
              (SheafOfModules.mapFreeIso (SheafOfModules.overMap R (ι k)) G.I
                (SheafOfModules.overMapUnitIso (ι k)).symm).hom)
            (SheafOfModules.freeSection i) := by
          rw [SheafOfModules.sectionsMap_comp,
            SheafOfModules.sectionMap_freeMap_freeSection]
  · intro x
    obtain ⟨l', i⟩ := x
    have hpe_symm_inr : pe.symm (Sum.inr ⟨l', i⟩) =
        e.symm ⟨((equivShrink {l // l ≠ k}).symm l').1, i⟩ := by
      simp [pe, τ, τ0, τR]
    calc SheafOfModules.sectionsMap (biprod.inr ≫ δ0.inv) (SheafOfModules.freeSection ⟨l', i⟩)
        = SheafOfModules.sectionsMap δ0.inv
            (SheafOfModules.sectionsMap biprod.inr
              (SheafOfModules.freeSection ⟨l', i⟩)) := by
          rw [← SheafOfModules.sectionsMap_comp]
      _ = SheafOfModules.sectionsMap αk.hom
            (SheafOfModules.freeSection
              (e.symm ⟨((equivShrink {l // l ≠ k}).symm l').1, i⟩)) := by
          rw [hδ0inv]
          simp only [SheafOfModules.sectionsMap_comp]
          rw [show SheafOfModules.sectionsMap σ.inv
              (SheafOfModules.sectionsMap biprod.inr (SheafOfModules.freeSection ⟨l', i⟩)) =
              SheafOfModules.freeSection (Sum.inr ⟨l', i⟩) from by
            rw [← SheafOfModules.sectionsMap_comp, hσinr_inv,
              SheafOfModules.sectionMap_freeMap_freeSection]]
          show SheafOfModules.sectionsMap αk.hom
            (SheafOfModules.sectionsMap
              ((SheafOfModules.freeFunctor (R := R.over (W k))).mapIso pe.toIso).inv
              (SheafOfModules.freeSection (Sum.inr ⟨l', i⟩))) =
            SheafOfModules.sectionsMap αk.hom
              (SheafOfModules.freeSection
                (e.symm ⟨((equivShrink {l // l ≠ k}).symm l').1, i⟩))
          erw [hpe_inv, hpe_symm_inr]
      _ = SheafOfModules.sectionsMap
            (SheafOfModules.mapFreeIso (SheafOfModules.overMap R (ι k)) G.I
              (SheafOfModules.overMapUnitIso (ι k)).symm).hom
            (SheafOfModules.freeSection
              (e.symm ⟨((equivShrink {l // l ≠ k}).symm l').1, i⟩)) := rfl

/-- Generating sections of a sheaf on the slice extend by zero from a disjoint cover. -/
private theorem nonempty_generatingSections_of_disjointCover {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}}
    {V : C} {K : Type w} [Small.{v} K] {W : K → C} (ι : ∀ k, W k ⟶ V)
    (hcov : Sieve.ofArrows W ι ∈ J V) (hmono : ∀ k, Mono (ι k))
    (hdisj : ∀ (k l : K) {Z : C} (a : Z ⟶ W k) (b : Z ⟶ W l),
      a ≫ ι k = b ≫ ι l → k ≠ l → (⊥ : Sieve Z) ∈ J Z)
    (A : SheafOfModules.{v} (R.over V))
    (G : ∀ k, ((SheafOfModules.overMap R (ι k)).obj A).GeneratingSections) :
    Nonempty A.GeneratingSections := by
  classical
  let T : Over V := Over.mk (𝟙 V)
  let B : K → Over V := fun k => (Over.map (ι k)).obj (Over.mk (𝟙 (W k)))
  let f : ∀ k, B k ⟶ T := fun k => Over.homMk (ι k) (by simp [B, T])
  have hT : IsTerminal T := Over.mkIdTerminal
  have hcov' : Sieve.ofArrows B f ∈ J.over V T := by
    rw [GrothendieckTopology.mem_over_iff]
    refine J.superset_covering ?_ hcov
    intro Z a ha
    obtain ⟨Y, b, g, ⟨k⟩, heq⟩ := ha
    rw [Sieve.overEquiv_iff]
    refine ⟨B k, Over.homMk b ?_, f k, ⟨k⟩, ?_⟩
    · simpa [B, T] using heq
    · apply Over.OverMorphism.ext
      exact heq
  have hmono' (k : K) : Mono (f k) := by
    have := hmono k
    constructor
    intro X a b h
    apply Over.OverMorphism.ext
    exact (cancel_mono (ι k)).mp (congrArg (fun g => g.left) h)
  have hdisj' (k l : K) {Z : Over V} (a : Z ⟶ B k) (b : Z ⟶ B l)
      (h : a ≫ f k = b ≫ f l) (hne : k ≠ l) : (⊥ : Sieve Z) ∈ J.over V Z := by
    have hh := hdisj k l a.left b.left (congrArg (fun g => g.left) h) hne
    rw [GrothendieckTopology.mem_over_iff]
    simpa using hh
  choose t ht _ using fun k (i : (G k).I) => exists_section_of_disjointCover A f hcov'
    hmono' hdisj' k (PresheafOfModules.sections.eval ((G k).s i) (op (Over.mk (𝟙 (W k)))))
  let I : Type v := Σ k : Shrink.{v} K, (G ((equivShrink K).symm k)).I
  let e : I ≃ Σ k, (G k).I := Equiv.sigmaCongrLeft (β := fun k => (G k).I) (equivShrink K).symm
  let s : I → A.sections := fun j => SheafOfModules.sectionOfTerminal hT A (t (e j).1 (e j).2)
  refine ⟨⟨I, s, epi_of_epi_overMap ι hcov _ (fun k => ?_)⟩⟩
  let U : Over (W k) := Over.mk (𝟙 (W k))
  have hU : IsTerminal U := Over.mkIdTerminal
  let ρ := SheafOfModules.overMap R (ι k)
  let φ : SheafOfModules.free (R := R.over (W k)) (G k).I ⟶ ρ.obj (SheafOfModules.free I) :=
    (ρ.obj (SheafOfModules.free I)).freeHomEquiv.symm (fun i =>
      SheafOfModules.sectionOfTerminal hU _
        (PresheafOfModules.sections.eval (SheafOfModules.freeSection (e.symm ⟨k, i⟩))
          (op ((Over.map (ι k)).obj U))))
  have hfac : φ ≫ ρ.map (A.freeHomEquiv.symm s) = (G k).π := by
    rw [SheafOfModules.freeHomEquiv_symm_comp]
    show _ = (ρ.obj A).freeHomEquiv.symm (G k).s
    congr 1
    funext i
    refine (SheafOfModules.sectionsMap_sectionOfTerminal hU _ _).trans ?_
    conv_rhs => rw [← SheafOfModules.sectionOfTerminal_eval hU _ ((G k).s i)]
    congr 1
    change PresheafOfModules.sections.eval (SheafOfModules.sectionsMap
      (A.freeHomEquiv.symm s) (SheafOfModules.freeSection (e.symm ⟨k, i⟩)))
      (op ((Over.map (ι k)).obj U)) = _
    rw [SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection]
    have hi : s (e.symm ⟨k, i⟩) = SheafOfModules.sectionOfTerminal hT A (t k i) :=
      congrArg (fun j : Σ k, (G k).I => SheafOfModules.sectionOfTerminal hT A (t j.1 j.2))
        (e.apply_symm_apply ⟨k, i⟩)
    change (s (e.symm ⟨k, i⟩)).val (op (B k)) = _
    rw [hi]
    have hf : hT.from (B k) = f k := hT.hom_ext _ _
    exact (SheafOfModules.sectionOfTerminal_val hT A (t k i) (op (B k))).trans
      ((congrArg (fun a : B k ⟶ T => A.val.map a.op (t k i)) hf).trans (ht k i))
  have : Epi (φ ≫ ρ.map (A.freeHomEquiv.symm s)) := by rw [hfac]; infer_instance
  exact epi_of_epi φ _

/-- Local presentations control the relations of global generators on a disjoint cover. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presentation_disjoint_cover.relations"]
private theorem nonempty_kernel_generatingSections_over_of_disjointCover {C : Type v}
    [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}}
    (M : SheafOfModules.{v} R) {V : C} {K : Type w} [Small.{v} K] {W : K → C}
    (ι : ∀ k, W k ⟶ V) (hcov : Sieve.ofArrows W ι ∈ J V)
    (hmono : ∀ k, Mono (ι k))
    (hdisj : ∀ (k l : K) {Z : C} (a : Z ⟶ W k) (b : Z ⟶ W l),
      a ≫ ι k = b ≫ ι l → k ≠ l → (⊥ : Sieve Z) ∈ J Z)
    (P : ∀ k, (M.over (W k)).Presentation)
    (G : (M.over V).GeneratingSections) (e : G.I ≃ Σ k, (P k).generators.I)
    (hG : ∀ k i, PresheafOfModules.sections.eval (G.s (e.symm ⟨k, i⟩)) (op (Over.mk (ι k))) =
      PresheafOfModules.sections.eval ((P k).generators.s i) (op (Over.mk (𝟙 (W k)))))
    (hG0 : ∀ k i l, l ≠ k →
      PresheafOfModules.sections.eval (G.s (e.symm ⟨k, i⟩)) (op (Over.mk (ι l))) = 0) :
    Nonempty (kernel G.π).GeneratingSections := by
  have hgen k := nonempty_generatingSections_restricted_kernel M ι P G e k
    (hG k) (fun l i h => hG0 l i k h)
  exact nonempty_generatingSections_of_disjointCover ι hcov hmono hdisj (kernel G.π)
    (fun k => Classical.choice (hgen k))

/-- On a small site, let `ι k : W k ⟶ V` (`k : K`, with `K` small in the universe of the site) be
a covering family of `V` by monomorphisms with pairwise disjoint sources (an object mapping
compatibly to two different `W k` is covered by the empty sieve). If the restriction of a sheaf of
modules `M` to each `W k` has a global presentation, then so has its restriction to `V`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presentation_disjoint_cover"]
theorem nonempty_presentation_over_of_disjointCover {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} (M : SheafOfModules.{v} R)
    {V : C} {K : Type w} [Small.{v} K] {W : K → C} (ι : ∀ k, W k ⟶ V)
    (hcov : Sieve.ofArrows W ι ∈ J V)
    (hmono : ∀ k, Mono (ι k))
    (hdisj : ∀ (k l : K) {Z : C} (a : Z ⟶ W k) (b : Z ⟶ W l), a ≫ ι k = b ≫ ι l → k ≠ l →
      (⊥ : Sieve Z) ∈ J Z)
    (hpres : ∀ k, Nonempty (M.over (W k)).Presentation) :
    Nonempty (M.over V).Presentation := by
  classical
  let P : ∀ k, (M.over (W k)).Presentation := fun k => Classical.choice (hpres k)
  obtain ⟨G, e, hG, hG0⟩ := exists_generatingSections_over_of_disjointCover M ι hcov hmono hdisj
    (fun k => (P k).generators)
  obtain ⟨rel⟩ :=
    nonempty_kernel_generatingSections_over_of_disjointCover M ι hcov hmono hdisj P G e hG hG0
  exact ⟨⟨G, rel⟩⟩

end HodgeAtoms.Stack
