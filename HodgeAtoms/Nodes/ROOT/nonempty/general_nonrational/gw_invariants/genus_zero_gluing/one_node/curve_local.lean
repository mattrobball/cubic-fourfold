module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_family
public import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_pushout
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family.genus_zero
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_base_change
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_markings.api
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_base_change.pushout_of_sections
import HodgeAtoms.Nodes.«def».curve_gluing.closed_immersion_pushout
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.glue_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointed_genusZero
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u v

set_option quotPrecheck false in
/-- The restriction of the total space of a family of curves to a chart of its base. -/
local notation "Chart(" A "," f ")" =>
  pullback (Over.hom (MarkedCurveFamily.space A)).hom (yoneda.map f)

/-- Clutching commutes with base change, with the inclusions of the pieces recorded: the
comparison isomorphism carries each piece inclusion to the base-changed inclusion. -/
theorem sectionGluing_baseChange_inl_inr {S T : Scheme.{u}} {m n : ℕ}
    (P : PointedPrestableFamily S (m + 1)) (Q : PointedPrestableFamily S (n + 1)) (g : T ⟶ S) :
    ∃ (e : (sectionGluingFamily (P.pullback g) (Q.pullback g)).total ≅
        pullback (sectionGluingFamily P Q).toBase g)
      (a' : (P.pullback g).total ⟶ (sectionGluingFamily (P.pullback g) (Q.pullback g)).total)
      (b' : (Q.pullback g).total ⟶ (sectionGluingFamily (P.pullback g) (Q.pullback g)).total)
      (a : P.total ⟶ (sectionGluingFamily P Q).total) (b : Q.total ⟶ (sectionGluingFamily P Q).total),
      IsPushout (P.marking (Fin.last m)) (Q.marking (Fin.last n)) a b ∧
      IsPushout ((P.pullback g).marking (Fin.last m)) ((Q.pullback g).marking (Fin.last n)) a' b' ∧
      e.hom ≫ pullback.snd _ _ = (sectionGluingFamily (P.pullback g) (Q.pullback g)).toBase ∧
      (∀ k, (sectionGluingFamily (P.pullback g) (Q.pullback g)).marking k ≫ e.hom =
        pullback.lift (g ≫ (sectionGluingFamily P Q).marking k) (𝟙 T)
          (by rw [Category.assoc, (sectionGluingFamily P Q).marking_comp_toBase k,
            Category.comp_id, Category.id_comp])) ∧
      a' ≫ e.hom ≫ pullback.fst _ _ = pullback.fst P.toBase g ≫ a ∧
      a' ≫ e.hom ≫ pullback.snd _ _ = pullback.snd P.toBase g ∧
      b' ≫ e.hom ≫ pullback.fst _ _ = pullback.fst Q.toBase g ≫ b ∧
      b' ≫ e.hom ≫ pullback.snd _ _ = pullback.snd Q.toBase g := by
  have := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
  have := hasPushout_of_isClosedImmersion ((P.pullback g).marking (Fin.last m))
    ((Q.pullback g).marking (Fin.last n))
  let a : P.total ⟶ (sectionGluingFamily P Q).total := pushout.inl _ _
  let b : Q.total ⟶ (sectionGluingFamily P Q).total := pushout.inr _ _
  let a' : (P.pullback g).total ⟶ (sectionGluingFamily (P.pullback g) (Q.pullback g)).total :=
    pushout.inl _ _
  let b' : (Q.pullback g).total ⟶ (sectionGluingFamily (P.pullback g) (Q.pullback g)).total :=
    pushout.inr _ _
  let π := (sectionGluingFamily P Q).toBase
  let π' := (sectionGluingFamily (P.pullback g) (Q.pullback g)).toBase
  have h : IsPushout (P.marking (Fin.last m)) (Q.marking (Fin.last n)) a b :=
    IsPushout.of_hasPushout _ _
  have h' : IsPushout ((P.pullback g).marking (Fin.last m)) ((Q.pullback g).marking (Fin.last n))
      a' b' := IsPushout.of_hasPushout _ _
  have ha : a ≫ π = P.toBase := pushout.inl_desc _ _ _
  have hb : b ≫ π = Q.toBase := pushout.inr_desc _ _ _
  have ha' : a' ≫ π' = pullback.snd P.toBase g := pushout.inl_desc _ _ _
  have hb' : b' ≫ π' = pullback.snd Q.toBase g := pushout.inr_desc _ _ _
  let aT : (P.pullback g).total ⟶ pullback π g :=
    pullback.lift (pullback.fst P.toBase g ≫ a) (pullback.snd P.toBase g)
      ((Category.assoc _ _ _).trans ((congrArg (fun q => pullback.fst P.toBase g ≫ q) ha).trans
        pullback.condition))
  let bT : (Q.pullback g).total ⟶ pullback π g :=
    pullback.lift (pullback.fst Q.toBase g ≫ b) (pullback.snd Q.toBase g)
      ((Category.assoc _ _ _).trans ((congrArg (fun q => pullback.fst Q.toBase g ≫ q) hb).trans
        pullback.condition))
  have hT : IsPushout ((P.pullback g).marking (Fin.last m)) ((Q.pullback g).marking (Fin.last n))
      aT bT := by
    refine isPushout_sections_baseChange h π g ?_ (xf := pullback.fst P.toBase g)
      (xs := pullback.snd P.toBase g) ?_ (yf := pullback.fst Q.toBase g)
      (ys := pullback.snd Q.toBase g) ?_ (IsPullback.of_hasPullback π g)
      (P.pullback_marking_fst g _) (P.pullback_marking_snd g _)
      (Q.pullback_marking_fst g _) (Q.pullback_marking_snd g _)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    · rw [ha]; exact P.marking_comp_toBase _
    · rw [ha]; exact IsPullback.of_hasPullback _ _
    · rw [hb]; exact IsPullback.of_hasPullback _ _
  let e := h'.isoIsPushout _ _ hT
  have ea : a' ≫ e.hom = aT := IsPushout.inl_isoIsPushout_hom _ _ h' hT
  have eb : b' ≫ e.hom = bT := IsPushout.inr_isoIsPushout_hom _ _ h' hT
  have hto : e.hom ≫ pullback.snd _ _ = π' := by
    refine h'.hom_ext ?_ ?_
    · rw [← Category.assoc, ea]
      exact (pullback.lift_snd _ _ _).trans ha'.symm
    · rw [← Category.assoc, eb]
      exact (pullback.lift_snd _ _ _).trans hb'.symm
  have hmark : ∀ k, (sectionGluingFamily (P.pullback g) (Q.pullback g)).marking k ≫ e.hom =
      pullback.lift (g ≫ (sectionGluingFamily P Q).marking k) (𝟙 T)
        (by
          show (g ≫ (sectionGluingFamily P Q).marking k) ≫
              (sectionGluingFamily P Q).toBase = 𝟙 T ≫ g
          rw [Category.assoc, (sectionGluingFamily P Q).marking_comp_toBase k, Category.comp_id,
            Category.id_comp]) := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_)
    · have h1 : (sectionGluingFamily (P.pullback g) (Q.pullback g)).marking (Fin.castAdd n k) =
          (P.pullback g).marking k.castSucc ≫ a' := sectionGluingMarkings_castAdd _ _ k
      have h2 : (sectionGluingFamily P Q).marking (Fin.castAdd n k) = P.marking k.castSucc ≫ a :=
        sectionGluingMarkings_castAdd _ _ k
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst, h1, h2, Category.assoc]
        exact section_comp_glue ea (pullback.lift_fst _ _ _) (P.pullback_marking_fst g _)
      · rw [pullback.lift_snd, h1, Category.assoc]
        exact section_comp_glue_base ea (pullback.lift_snd _ _ _) (P.pullback_marking_snd g _)
    · have h1 : (sectionGluingFamily (P.pullback g) (Q.pullback g)).marking (Fin.natAdd m k) =
          (Q.pullback g).marking k.castSucc ≫ b' := sectionGluingMarkings_natAdd _ _ k
      have h2 : (sectionGluingFamily P Q).marking (Fin.natAdd m k) = Q.marking k.castSucc ≫ b :=
        sectionGluingMarkings_natAdd _ _ k
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst, h1, h2, Category.assoc]
        exact section_comp_glue eb (pullback.lift_fst _ _ _) (Q.pullback_marking_fst g _)
      · rw [pullback.lift_snd, h1, Category.assoc]
        exact section_comp_glue_base eb (pullback.lift_snd _ _ _) (Q.pullback_marking_snd g _)
  refine ⟨e, a', b', a, b, h, h', hto, hmark, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ea]; exact pullback.lift_fst _ _ _
  · rw [← Category.assoc, ea]; exact pullback.lift_snd _ _ _
  · rw [← Category.assoc, eb]; exact pullback.lift_fst _ _ _
  · rw [← Category.assoc, eb]; exact pullback.lift_snd _ _ _

/-- The family glued from two genus-zero pointed prestable families along their last markings
has genus zero. -/
theorem genusZero_sectionGluingFamily {S : Scheme.{u}} {m n : ℕ}
    (P : PointedPrestableFamily S (m + 1)) (Q : PointedPrestableFamily S (n + 1))
    (hP : Stack.GenusZero P.toBase) (hQ : Stack.GenusZero Q.toBase) :
    Stack.GenusZero (sectionGluingFamily P Q).toBase := by
  have := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
  obtain ⟨hpo, -, -, -⟩ := sectionGluing_pushout P Q
  let X : Fin 2 → Scheme.{u} :=
    @Fin.cons 1 (fun _ : Fin 2 => Scheme.{u}) P.total (fun _ => Q.total)
  let π : ∀ i, X i ⟶ S :=
    @Fin.cons 1 (fun i => X i ⟶ S) P.toBase (fun _ => Q.toBase)
  haveI : ∀ i, PrestableFamily (π i) := by
    intro i
    fin_cases i
    · show PrestableFamily P.toBase
      infer_instance
    · show PrestableFamily Q.toBase
      infer_instance
  let ι : ∀ i, X i ⟶ (sectionGluingFamily P Q).total :=
    @Fin.cons 1 (fun i => X i ⟶ (sectionGluingFamily P Q).total)
      (pushout.inl _ _) (fun _ => pushout.inr _ _)
  haveI : ∀ _ : PUnit.{u + 1}, IsClosedImmersion (P.marking (Fin.last m)) :=
    fun _ => inferInstance
  haveI : ∀ _ : PUnit.{u + 1}, IsClosedImmersion (Q.marking (Fin.last n)) :=
    fun _ => inferInstance
  refine (Stack.gluePrestableGenusZero (W := PUnit.{u + 1}) X π ?_ ⟨0⟩
    (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
    (fun _ => P.marking (Fin.last m)) (fun _ => Q.marking (Fin.last n))
    (fun _ => P.marking_comp_toBase _) (fun _ => Q.marking_comp_toBase _)
    (fun _ => ⟨P.range_marking_subset_smoothLocus _, Q.range_marking_subset_smoothLocus _⟩)
    ?_ ?_ ?_ (sectionGluingFamily P Q).total (sectionGluingFamily P Q).toBase ι ?_ ?_ ?_ ?_).2.1
  · intro i
    fin_cases i
    · show Stack.GenusZero P.toBase
      exact hP
    · show Stack.GenusZero Q.toBase
      exact hQ
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i w w' _ _ hne
      exact (hne (Subsingleton.elim w w')).elim
    · intro i w w' hw hw'
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      exact (h01 (hw.trans hw'.symm)).elim
    · intro i w w' hw hw'
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      exact (h10 (hw.trans hw'.symm)).elim
    · intro i w w' _ _ hne
      exact (hne (Subsingleton.elim w w')).elim
  · intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨PUnit.unit, Or.inl ⟨by decide, by decide⟩⟩
    · exact Relation.ReflTransGen.single ⟨PUnit.unit, Or.inr ⟨by decide, by decide⟩⟩
    · exact Relation.ReflTransGen.refl
  · intro κ _ b
    refine ⟨Fin.cons (b PUnit.unit) (fun _ => 0), fun w => ?_⟩
    obtain rfl : w = PUnit.unit := Subsingleton.elim w _
    simp
  · intro i
    fin_cases i
    · show pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n)) ≫
        (sectionGluingFamily P Q).toBase = P.toBase
      exact pushout.inl_desc _ _ _
    · show pushout.inr (P.marking (Fin.last m)) (Q.marking (Fin.last n)) ≫
        (sectionGluingFamily P Q).toBase = Q.toBase
      exact pushout.inr_desc _ _ _
  · intro w
    exact pushout.condition
  · intro Z f hf
    refine ⟨hpo.desc (f 0) (f 1) (hf PUnit.unit), fun i => ?_⟩
    fin_cases i
    · show pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n)) ≫
        hpo.desc (f 0) (f 1) (hf PUnit.unit) = f 0
      exact hpo.inl_desc _ _ _
    · show pushout.inr (P.marking (Fin.last m)) (Q.marking (Fin.last n)) ≫
        hpo.desc (f 0) (f 1) (hf PUnit.unit) = f 1
      exact hpo.inr_desc _ _ _
  · intro Z φ ψ h
    exact hpo.hom_ext (h 0) (h 1)

/-- Base change of the algebraic-space family of a pointed prestable family is the family of
the base-changed pointed family. -/
noncomputable def ofPointed_pullbackIso {S T : Scheme.{u}} {n : ℕ} (g : T ⟶ S)
    (P : PointedPrestableFamily S n) :
    (MarkedCurveFamily.ofPointed P).pullback g ≅ MarkedCurveFamily.ofPointed (P.pullback g) := by
  have hpb : IsPullback (yoneda.map (pullback.fst P.toBase g))
      (yoneda.map (pullback.snd P.toBase g)) (yoneda.map P.toBase) (yoneda.map g) :=
    (IsPullback.of_hasPullback P.toBase g).map yoneda
  let e := (IsPullback.of_hasPullback (yoneda.map P.toBase) (yoneda.map g)).isoIsPullback _ _ hpb
  have hfst : ∀ j, (((MarkedCurveFamily.ofPointed P).pullback g).marking j).hom ≫
      pullback.fst (yoneda.map P.toBase) (yoneda.map g) =
      yoneda.map (g ≫ P.marking j) := fun j => pullback.lift_fst _ _ _
  have hsnd : ∀ j, (((MarkedCurveFamily.ofPointed P).pullback g).marking j).hom ≫
      pullback.snd (yoneda.map P.toBase) (yoneda.map g) = 𝟙 _ := by
    intro j
    exact pullback.lift_snd _ _ _
  have key : ∀ {W : Scheme.{u}} {α β : yoneda.obj W ⟶ yoneda.obj (pullback P.toBase g)},
      α ≫ yoneda.map (pullback.fst P.toBase g) = β ≫ yoneda.map (pullback.fst P.toBase g) →
      α ≫ yoneda.map (pullback.snd P.toBase g) = β ≫ yoneda.map (pullback.snd P.toBase g) →
      α = β := by
    intro W α β h1 h2
    apply yonedaEquiv.injective
    have eα : yonedaEquiv α = pullback.lift (yonedaEquiv α ≫ pullback.fst P.toBase g)
        (yonedaEquiv α ≫ pullback.snd P.toBase g)
        (by rw [Category.assoc, Category.assoc, pullback.condition]) := by
      apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd]
    have eβ : yonedaEquiv β = pullback.lift (yonedaEquiv β ≫ pullback.fst P.toBase g)
        (yonedaEquiv β ≫ pullback.snd P.toBase g)
        (by rw [Category.assoc, Category.assoc, pullback.condition]) := by
      apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd]
    have h1' : yonedaEquiv α ≫ pullback.fst P.toBase g =
        yonedaEquiv β ≫ pullback.fst P.toBase g :=
      (yonedaEquiv_comp α (yoneda.map (pullback.fst P.toBase g))).symm.trans
        ((congrArg yonedaEquiv h1).trans
          (yonedaEquiv_comp β (yoneda.map (pullback.fst P.toBase g))))
    have h2' : yonedaEquiv α ≫ pullback.snd P.toBase g =
        yonedaEquiv β ≫ pullback.snd P.toBase g :=
      (yonedaEquiv_comp α (yoneda.map (pullback.snd P.toBase g))).symm.trans
        ((congrArg yonedaEquiv h2).trans
          (yonedaEquiv_comp β (yoneda.map (pullback.snd P.toBase g))))
    rw [eα, eβ]
    congr 1 <;> assumption
  refine ⟨MarkedCurveFamily.homMk e.hom ?_ ?_, MarkedCurveFamily.homMk e.inv ?_ ?_, ?_, ?_⟩
  · change e.hom ≫ yoneda.map (pullback.snd P.toBase g) =
      pullback.snd (yoneda.map P.toBase) (yoneda.map g)
    exact IsPullback.isoIsPullback_hom_snd _ _ _ hpb
  · intro j
    apply key
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst _ _ _ hpb, hfst j]
      change _ = yoneda.map ((P.pullback g).marking j) ≫
        yoneda.map (pullback.fst P.toBase g)
      rw [← CategoryTheory.Functor.map_comp, P.pullback_marking_fst g j]
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_snd _ _ _ hpb, hsnd j]
      change _ = yoneda.map ((P.pullback g).marking j) ≫
        yoneda.map (pullback.snd P.toBase g)
      rw [← CategoryTheory.Functor.map_comp, P.pullback_marking_snd g j,
        CategoryTheory.Functor.map_id]
      rfl
  · change e.inv ≫ pullback.snd (yoneda.map P.toBase) (yoneda.map g) =
      yoneda.map (pullback.snd P.toBase g)
    exact IsPullback.isoIsPullback_inv_snd _ _ _ hpb
  · intro j
    apply pullback.hom_ext
    · change (yoneda.map ((P.pullback g).marking j) ≫ e.inv) ≫
        pullback.fst (yoneda.map P.toBase) (yoneda.map g) =
        (((MarkedCurveFamily.ofPointed P).pullback g).marking j).hom ≫
          pullback.fst (yoneda.map P.toBase) (yoneda.map g)
      rw [Category.assoc, IsPullback.isoIsPullback_inv_fst _ _ _ hpb,
        ← CategoryTheory.Functor.map_comp, P.pullback_marking_fst g j, hfst j]
    · change (yoneda.map ((P.pullback g).marking j) ≫ e.inv) ≫
        pullback.snd (yoneda.map P.toBase) (yoneda.map g) =
        (((MarkedCurveFamily.ofPointed P).pullback g).marking j).hom ≫
          pullback.snd (yoneda.map P.toBase) (yoneda.map g)
      rw [Category.assoc, IsPullback.isoIsPullback_inv_snd _ _ _ hpb,
        ← CategoryTheory.Functor.map_comp, P.pullback_marking_snd g j,
        CategoryTheory.Functor.map_id, hsnd j]
      rfl
  · apply MarkedCurveFamily.hom_ext
    dsimp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom,
      MarkedCurveFamily.homMk, Over.homMk_left]
    exact e.hom_inv_id
  · apply MarkedCurveFamily.hom_ext
    dsimp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom,
      MarkedCurveFamily.homMk, Over.homMk_left]
    exact e.inv_hom_id

/-- A chart of a marked family pulls back to a chart of the pulled-back pointed family, and
the comparison is compatible with the first projection to the total space. -/
theorem chart_pullback {T V W : Scheme.{u}} {n : ℕ} (A : MarkedCurveFamily T n)
    (f : W ⟶ T) (P : PointedPrestableFamily W n)
    (c : Chart(A, f) ≅ yoneda.obj P.total)
    (hc : c.hom ≫ yoneda.map P.toBase = pullback.snd _ _)
    (hm : ∀ j, yoneda.map (P.marking j) ≫ c.inv ≫ pullback.fst _ _ =
      yoneda.map f ≫ (A.marking j).hom) (g : V ⟶ W) :
    ∃ c' : Chart(A, g ≫ f) ≅ yoneda.obj (P.pullback g).total,
      c'.hom ≫ yoneda.map (P.pullback g).toBase = pullback.snd _ _ ∧
      (∀ j, yoneda.map ((P.pullback g).marking j) ≫ c'.inv ≫ pullback.fst _ _ =
        yoneda.map (g ≫ f) ≫ (A.marking j).hom) ∧
      (c'.inv ≫ pullback.fst _ _ =
        yoneda.map (pullback.fst P.toBase g) ≫ c.inv ≫ pullback.fst _ _) := by
  have hcond : yoneda.map (g ≫ f) = yoneda.map g ≫ yoneda.map f := yoneda.map_comp g f
  have S1 : IsPullback (pullback.fst (Over.hom A.space).hom (yoneda.map f))
      (pullback.snd (Over.hom A.space).hom (yoneda.map f)) (Over.hom A.space).hom
      (yoneda.map f) :=
    IsPullback.of_hasPullback _ _
  have S2 : IsPullback
      (pullback.fst (pullback.snd (Over.hom A.space).hom (yoneda.map f)) (yoneda.map g))
      (pullback.snd (pullback.snd (Over.hom A.space).hom (yoneda.map f)) (yoneda.map g))
      (pullback.snd (Over.hom A.space).hom (yoneda.map f)) (yoneda.map g) :=
    IsPullback.of_hasPullback _ _
  have S12 : IsPullback
      (pullback.fst (pullback.snd (Over.hom A.space).hom (yoneda.map f)) (yoneda.map g) ≫
        pullback.fst (Over.hom A.space).hom (yoneda.map f))
      (pullback.snd (pullback.snd (Over.hom A.space).hom (yoneda.map f)) (yoneda.map g))
      (Over.hom A.space).hom (yoneda.map (g ≫ f)) := by
    rw [hcond]
    exact S2.paste_horiz S1
  let epb := (IsPullback.of_hasPullback (Over.hom A.space).hom
    (yoneda.map (g ≫ f))).isoIsPullback _ _ S12
  have hpb : IsPullback (yoneda.map (pullback.fst P.toBase g))
      (yoneda.map (pullback.snd P.toBase g)) (yoneda.map P.toBase) (yoneda.map g) :=
    (IsPullback.of_hasPullback P.toBase g).map yoneda
  let ey := (IsPullback.of_hasPullback (yoneda.map P.toBase) (yoneda.map g)).isoIsPullback _ _ hpb
  let e2 : pullback (pullback.snd (Over.hom A.space).hom (yoneda.map f)) (yoneda.map g) ≅
      pullback (yoneda.map P.toBase) (yoneda.map g) :=
    { hom := pullback.map (pullback.snd (Over.hom A.space).hom (yoneda.map f)) (yoneda.map g)
        (yoneda.map P.toBase) (yoneda.map g) c.hom (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hc.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
      inv := pullback.map (yoneda.map P.toBase) (yoneda.map g)
        (pullback.snd (Over.hom A.space).hom (yoneda.map f)) (yoneda.map g) c.inv (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, ← hc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      hom_inv_id := by apply pullback.hom_ext <;> simp [pullback.map]
      inv_hom_id := by apply pullback.hom_ext <;> simp [pullback.map] }
  have e2snd : e2.hom ≫ pullback.snd (yoneda.map P.toBase) (yoneda.map g) =
      pullback.snd (pullback.snd (Over.hom A.space).hom (yoneda.map f)) (yoneda.map g) := by
    rw [show e2.hom = pullback.map (pullback.snd (Over.hom A.space).hom (yoneda.map f))
        (yoneda.map g) (yoneda.map P.toBase) (yoneda.map g) c.hom (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hc.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) from rfl]
    simp [pullback.map]
  have e2fst : e2.inv ≫ pullback.fst (pullback.snd (Over.hom A.space).hom (yoneda.map f))
      (yoneda.map g) =
      pullback.fst (yoneda.map P.toBase) (yoneda.map g) ≫ c.inv := by
    rw [show e2.inv = pullback.map (yoneda.map P.toBase) (yoneda.map g)
        (pullback.snd (Over.hom A.space).hom (yoneda.map f)) (yoneda.map g) c.inv (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, ← hc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
        ((Category.comp_id _).trans (Category.id_comp _).symm) from rfl]
    simp [pullback.map]
  have hii : (epb ≪≫ e2 ≪≫ ey).inv ≫ pullback.fst (Over.hom A.space).hom (yoneda.map (g ≫ f)) =
      yoneda.map (pullback.fst P.toBase g) ≫ c.inv ≫
        pullback.fst (Over.hom A.space).hom (yoneda.map f) := by
    have epbfst : epb.inv ≫ pullback.fst (Over.hom A.space).hom (yoneda.map (g ≫ f)) =
        pullback.fst (pullback.snd (Over.hom A.space).hom (yoneda.map f)) (yoneda.map g) ≫
          pullback.fst (Over.hom A.space).hom (yoneda.map f) :=
      IsPullback.isoIsPullback_inv_fst _ _ _ S12
    have eyfst : ey.inv ≫ pullback.fst (yoneda.map P.toBase) (yoneda.map g) =
        yoneda.map (pullback.fst P.toBase g) :=
      IsPullback.isoIsPullback_inv_fst _ _ _ hpb
    calc (epb ≪≫ e2 ≪≫ ey).inv ≫ pullback.fst (Over.hom A.space).hom (yoneda.map (g ≫ f))
        = ey.inv ≫ e2.inv ≫ epb.inv ≫
            pullback.fst (Over.hom A.space).hom (yoneda.map (g ≫ f)) := rfl
      _ = ey.inv ≫ (e2.inv ≫ (pullback.fst
            (pullback.snd (Over.hom A.space).hom (yoneda.map f)) (yoneda.map g) ≫
            pullback.fst (Over.hom A.space).hom (yoneda.map f))) := by
          rw [epbfst]
      _ = ey.inv ≫ ((pullback.fst (yoneda.map P.toBase) (yoneda.map g) ≫ c.inv) ≫
            pullback.fst (Over.hom A.space).hom (yoneda.map f)) := by
          rw [← Category.assoc _ (pullback.fst
            (pullback.snd (Over.hom A.space).hom (yoneda.map f)) (yoneda.map g))
            (pullback.fst (Over.hom A.space).hom (yoneda.map f)), e2fst]
      _ = (ey.inv ≫ pullback.fst (yoneda.map P.toBase) (yoneda.map g)) ≫
            (c.inv ≫ pullback.fst (Over.hom A.space).hom (yoneda.map f)) := by
          simp only [Category.assoc]
      _ = yoneda.map (pullback.fst P.toBase g) ≫
            (c.inv ≫ pullback.fst (Over.hom A.space).hom (yoneda.map f)) := by
          rw [eyfst]
  refine ⟨epb ≪≫ e2 ≪≫ ey, ?_, ?_, hii⟩
  · have h2 : epb.hom ≫ pullback.snd (pullback.snd (Over.hom A.space).hom (yoneda.map f))
        (yoneda.map g) =
        pullback.snd (Over.hom A.space).hom (yoneda.map (g ≫ f)) :=
      IsPullback.isoIsPullback_hom_snd _ _ _ S12
    calc (epb ≪≫ e2 ≪≫ ey).hom ≫ yoneda.map (P.pullback g).toBase
        = epb.hom ≫ e2.hom ≫ pullback.snd (yoneda.map P.toBase) (yoneda.map g) := by
          show (epb ≪≫ e2 ≪≫ ey).hom ≫ yoneda.map (pullback.snd P.toBase g) = _
          simp only [Iso.trans_hom, Category.assoc]
          rw [IsPullback.isoIsPullback_hom_snd _ _ _ hpb]
      _ = epb.hom ≫ pullback.snd (pullback.snd (Over.hom A.space).hom (yoneda.map f))
            (yoneda.map g) := by
          rw [e2snd]
      _ = pullback.snd (Over.hom A.space).hom (yoneda.map (g ≫ f)) := h2
  · intro j
    rw [hii, ← Category.assoc, ← CategoryTheory.Functor.map_comp, P.pullback_marking_fst g j,
      CategoryTheory.Functor.map_comp, Category.assoc, hm j, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp]

/-- Transport a completed gluing along an isomorphism of the glued family. -/
noncomputable def OneNodeCurveGlued.transportThird {T : Scheme.{u}} {n₁ n₂ k : ℕ} (i₁ : Fin n₁)
    (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k) {A₁ : MarkedCurveFamily T n₁}
    {A₂ : MarkedCurveFamily T n₂} {A B : MarkedCurveFamily T k}
    (G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A) (μ : A ≅ B) :
    OneNodeCurveGlued i₁ i₂ e A₁ A₂ B := by
  let e1 : A.space.left.obj ≅ B.space.left.obj :=
    { hom := μ.hom.1.left.hom
      inv := μ.inv.1.left.hom
      hom_inv_id := by
        have h := congrArg (fun φ : A ⟶ A => φ.1.left.hom) μ.hom_inv_id
        simpa only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] using h
      inv_hom_id := by
        have h := congrArg (fun φ : B ⟶ B => φ.1.left.hom) μ.inv_hom_id
        simpa only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] using h }
  have hμover : μ.hom.1.left.hom ≫ B.space.hom.hom = A.space.hom.hom :=
    congrArg (·.hom) (Over.w μ.hom.1)
  have hμover' : μ.inv.1.left.hom ≫ A.space.hom.hom = B.space.hom.hom :=
    congrArg (·.hom) (Over.w μ.inv.1)
  have htotal : μ.hom.1.left.hom ≫ μ.inv.1.left.hom = 𝟙 A.space.left.obj := e1.hom_inv_id
  have htotal' : μ.inv.1.left.hom ≫ μ.hom.1.left.hom = 𝟙 B.space.left.obj := e1.inv_hom_id
  have hμ2 : ∀ j, (A.marking j).hom ≫ μ.hom.1.left.hom = (B.marking j).hom :=
    fun j => congrArg InducedCategory.Hom.hom (μ.hom.2 j)
  let eμ : ∀ {W : Scheme.{u}} (f : W ⟶ T), Chart(A, f) ≅ Chart(B, f) := fun {W} f =>
    { hom := pullback.map (Over.hom A.space).hom (yoneda.map f) (Over.hom B.space).hom
        (yoneda.map f) μ.hom.1.left.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]; exact hμover.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      inv := pullback.map (Over.hom B.space).hom (yoneda.map f) (Over.hom A.space).hom
        (yoneda.map f) μ.inv.1.left.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]; exact hμover'.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      hom_inv_id := by apply pullback.hom_ext <;> simp [pullback.map, htotal]
      inv_hom_id := by apply pullback.hom_ext <;> simp [pullback.map, htotal'] }
  refine ⟨G.left ≫ μ.hom.1, G.right ≫ μ.hom.1, ?_, ?_, ?_⟩
  · intro t
    have h' : (A₁.marking t.1).hom ≫ G.left.left.hom = (A.marking (e (.inl t))).hom :=
      congrArg InducedCategory.Hom.hom (G.left_mark t)
    ext1
    change (A₁.marking t.1).hom ≫ G.left.left.hom ≫ μ.hom.1.left.hom =
      (B.marking (e (.inl t))).hom
    rw [← Category.assoc, h', hμ2]
  · intro t
    have h' : (A₂.marking t.1).hom ≫ G.right.left.hom = (A.marking (e (.inr t))).hom :=
      congrArg InducedCategory.Hom.hom (G.right_mark t)
    ext1
    change (A₂.marking t.1).hom ≫ G.right.left.hom ≫ μ.hom.1.left.hom =
      (B.marking (e (.inr t))).hom
    rw [← Category.assoc, h', hμ2]
  · obtain ⟨𝒰, h𝒰⟩ := G.etaleLocally
    refine ⟨𝒰, fun i => ?_⟩
    obtain ⟨P₁, P₂, P, c₁, c₂, c, a, b, hch, hpo, ha, hb, hsnda, hsndb⟩ := h𝒰 i
    have hm1 : (eμ (𝒰.f i)).hom ≫ pullback.fst (Over.hom B.space).hom (yoneda.map (𝒰.f i)) =
        pullback.fst (Over.hom A.space).hom (yoneda.map (𝒰.f i)) ≫ μ.hom.1.left.hom := by
      rw [show (eμ (𝒰.f i)).hom = pullback.map (Over.hom A.space).hom (yoneda.map (𝒰.f i))
          (Over.hom B.space).hom (yoneda.map (𝒰.f i)) μ.hom.1.left.hom (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id]; exact hμover.symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) from rfl]
      simp [pullback.map]
    have hmi : (eμ (𝒰.f i)).inv ≫ pullback.snd (Over.hom A.space).hom (yoneda.map (𝒰.f i)) =
        pullback.snd (Over.hom B.space).hom (yoneda.map (𝒰.f i)) := by
      rw [show (eμ (𝒰.f i)).inv = pullback.map (Over.hom B.space).hom (yoneda.map (𝒰.f i))
          (Over.hom A.space).hom (yoneda.map (𝒰.f i)) μ.inv.1.left.hom (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id]; exact hμover'.symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) from rfl]
      simp [pullback.map]
    have hfstB : ((eμ (𝒰.f i)).symm ≪≫ c).inv ≫
        pullback.fst (Over.hom B.space).hom (yoneda.map (𝒰.f i)) =
        c.inv ≫ pullback.fst (Over.hom A.space).hom (yoneda.map (𝒰.f i)) ≫
          μ.hom.1.left.hom := by
      calc ((eμ (𝒰.f i)).symm ≪≫ c).inv ≫
            pullback.fst (Over.hom B.space).hom (yoneda.map (𝒰.f i))
          = c.inv ≫ (eμ (𝒰.f i)).hom ≫
              pullback.fst (Over.hom B.space).hom (yoneda.map (𝒰.f i)) := rfl
        _ = c.inv ≫ (pullback.fst (Over.hom A.space).hom (yoneda.map (𝒰.f i)) ≫
              μ.hom.1.left.hom) := by
            rw [hm1]
        _ = c.inv ≫ pullback.fst (Over.hom A.space).hom (yoneda.map (𝒰.f i)) ≫
              μ.hom.1.left.hom := rfl
    refine ⟨P₁, P₂, P, c₁, c₂, (eμ (𝒰.f i)).symm ≪≫ c, a, b,
      ⟨hch.1, hch.2.1, ⟨?_, ?_⟩⟩, hpo, ?_, ?_, ?_, ?_⟩
    · calc ((eμ (𝒰.f i)).symm ≪≫ c).hom ≫ yoneda.map P.toBase
          = (eμ (𝒰.f i)).inv ≫ (c.hom ≫ yoneda.map P.toBase) := rfl
        _ = (eμ (𝒰.f i)).inv ≫
              pullback.snd (Over.hom A.space).hom (yoneda.map (𝒰.f i)) := by
            rw [hch.2.2.1]
        _ = pullback.snd (Over.hom B.space).hom (yoneda.map (𝒰.f i)) := hmi
    · intro j
      calc yoneda.map (P.marking j) ≫ ((eμ (𝒰.f i)).symm ≪≫ c).inv ≫
            pullback.fst (Over.hom B.space).hom (yoneda.map (𝒰.f i))
          = yoneda.map (P.marking j) ≫ (c.inv ≫
              pullback.fst (Over.hom A.space).hom (yoneda.map (𝒰.f i)) ≫
                μ.hom.1.left.hom) := congrArg _ hfstB
        _ = (yoneda.map (P.marking j) ≫ c.inv ≫
              pullback.fst (Over.hom A.space).hom (yoneda.map (𝒰.f i))) ≫
              μ.hom.1.left.hom := by
            simp only [Category.assoc]
        _ = (yoneda.map (𝒰.f i) ≫ (A.marking j).hom) ≫ μ.hom.1.left.hom :=
            congrArg (· ≫ μ.hom.1.left.hom) (hch.2.2.2 j)
        _ = yoneda.map (𝒰.f i) ≫ (B.marking j).hom := by
            rw [Category.assoc, hμ2]
    · calc yoneda.map a ≫ ((eμ (𝒰.f i)).symm ≪≫ c).inv ≫
            pullback.fst (Over.hom B.space).hom (yoneda.map (𝒰.f i))
          = yoneda.map a ≫ (c.inv ≫
              pullback.fst (Over.hom A.space).hom (yoneda.map (𝒰.f i)) ≫
                μ.hom.1.left.hom) := congrArg _ hfstB
        _ = (yoneda.map a ≫ c.inv ≫
              pullback.fst (Over.hom A.space).hom (yoneda.map (𝒰.f i))) ≫
              μ.hom.1.left.hom := by
            simp only [Category.assoc]
        _ = (c₁.inv ≫ pullback.fst _ _ ≫ G.left.left.hom) ≫ μ.hom.1.left.hom :=
            congrArg (· ≫ μ.hom.1.left.hom) ha
        _ = c₁.inv ≫ pullback.fst _ _ ≫ (G.left ≫ μ.hom.1).left.hom := by
            change (c₁.inv ≫ pullback.fst _ _ ≫ G.left.left.hom) ≫ μ.hom.1.left.hom =
              c₁.inv ≫ pullback.fst _ _ ≫ (G.left.left.hom ≫ μ.hom.1.left.hom)
            simp only [Category.assoc]
    · calc yoneda.map b ≫ ((eμ (𝒰.f i)).symm ≪≫ c).inv ≫
            pullback.fst (Over.hom B.space).hom (yoneda.map (𝒰.f i))
          = yoneda.map b ≫ (c.inv ≫
              pullback.fst (Over.hom A.space).hom (yoneda.map (𝒰.f i)) ≫
                μ.hom.1.left.hom) := congrArg _ hfstB
        _ = (yoneda.map b ≫ c.inv ≫
              pullback.fst (Over.hom A.space).hom (yoneda.map (𝒰.f i))) ≫
              μ.hom.1.left.hom := by
            simp only [Category.assoc]
        _ = (c₂.inv ≫ pullback.fst _ _ ≫ G.right.left.hom) ≫ μ.hom.1.left.hom :=
            congrArg (· ≫ μ.hom.1.left.hom) hb
        _ = c₂.inv ≫ pullback.fst _ _ ≫ (G.right ≫ μ.hom.1).left.hom := by
            change (c₂.inv ≫ pullback.fst _ _ ≫ G.right.left.hom) ≫ μ.hom.1.left.hom =
              c₂.inv ≫ pullback.fst _ _ ≫ (G.right.left.hom ≫ μ.hom.1.left.hom)
            simp only [Category.assoc]
    · calc yoneda.map a ≫ ((eμ (𝒰.f i)).symm ≪≫ c).inv ≫
            pullback.snd (Over.hom B.space).hom (yoneda.map (𝒰.f i))
          = yoneda.map a ≫ c.inv ≫
              pullback.snd (Over.hom A.space).hom (yoneda.map (𝒰.f i)) := by
            have heq : (eμ (𝒰.f i)).hom ≫
                  pullback.snd (Over.hom B.space).hom (yoneda.map (𝒰.f i)) =
                pullback.snd (Over.hom A.space).hom (yoneda.map (𝒰.f i)) := by
              rw [← hmi, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
            simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, heq]
        _ = c₁.inv ≫ pullback.snd _ _ := hsnda
    · calc yoneda.map b ≫ ((eμ (𝒰.f i)).symm ≪≫ c).inv ≫
            pullback.snd (Over.hom B.space).hom (yoneda.map (𝒰.f i))
          = yoneda.map b ≫ c.inv ≫
              pullback.snd (Over.hom A.space).hom (yoneda.map (𝒰.f i)) := by
            have heq : (eμ (𝒰.f i)).hom ≫
                  pullback.snd (Over.hom B.space).hom (yoneda.map (𝒰.f i)) =
                pullback.snd (Over.hom A.space).hom (yoneda.map (𝒰.f i)) := by
              rw [← hmi, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
            simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, heq]
        _ = c₂.inv ≫ pullback.snd _ _ := hsndb

/-- The left gluing map of a transported gluing is the old left map followed by the isomorphism. -/
theorem OneNodeCurveGlued.transportThird_left_hom {T : Scheme.{u}} {n₁ n₂ k : ℕ} (i₁ : Fin n₁)
    (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k) {A₁ : MarkedCurveFamily T n₁}
    {A₂ : MarkedCurveFamily T n₂} {A B : MarkedCurveFamily T k}
    (G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A) (μ : A ≅ B) :
    (OneNodeCurveGlued.transportThird i₁ i₂ e G μ).left.left.hom =
      G.left.left.hom ≫ μ.hom.1.left.hom := by
  unfold OneNodeCurveGlued.transportThird
  rfl

/-- The right gluing map of a transported gluing is the old right map followed by the isomorphism. -/
theorem OneNodeCurveGlued.transportThird_right_hom {T : Scheme.{u}} {n₁ n₂ k : ℕ} (i₁ : Fin n₁)
    (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k) {A₁ : MarkedCurveFamily T n₁}
    {A₂ : MarkedCurveFamily T n₂} {A B : MarkedCurveFamily T k}
    (G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A) (μ : A ≅ B) :
    (OneNodeCurveGlued.transportThird i₁ i₂ e G μ).right.left.hom =
      G.right.left.hom ≫ μ.hom.1.left.hom := by
  unfold OneNodeCurveGlued.transportThird
  rfl

/-- The map of total spaces of an identity in a fibre of the curve stack is the identity. -/
theorem familyHom_id {n : ℕ} {T : Scheme.{u}} (X : Family n T) :
    familyHom (𝟙 X) = 𝟙 (familyOf X).space := by
  ext1
  unfold familyHom
  erw [CategoryTheory.Functor.map_id]
  rfl

/-- The map of total spaces of a composite in a fibre is the composite of the total maps. -/
theorem familyHom_comp {n : ℕ} {T : Scheme.{u}} {X Y Z : Family n T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    familyHom (f ≫ g) = familyHom f ≫ familyHom g := by
  ext1
  unfold familyHom
  erw [CategoryTheory.Functor.map_comp]
  rfl

/-- Restriction of a fibre map to a smaller base, on total spaces. -/
theorem familyHom_restrict_map {A B : Scheme.{u}} (g : A ⟶ B) {n : ℕ} {X Y : Family n B}
    (f : X ⟶ Y) :
    (familyHom ((((markedCurveStack n).map g.op.toLoc).toFunctor).map f)).left.hom =
      pullback.map (familyOf X).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map g)) (familyOf Y).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map g)) (familyHom f).left.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]; exact (congrArg (·.hom) (Over.w (familyHom f))).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) := by
  let F := markedCurveFamilies.{u} n
  change ((((ShrinkHoms.inverse (F.obj ⟨op A⟩)).map ((ShrinkHoms.functor (F.obj ⟨op A⟩)).map
    ((F.map g.op.toLoc).toFunctor.map ((ShrinkHoms.inverse (F.obj ⟨op B⟩)).map f)))).hom.iso.hom.1).left).hom = _
  rw [shrinkHoms_inverse_map_functor_map]
  rfl

/-- The family of a restricted object of the curve stack is the pulled-back family. -/
theorem familyOf_pullback {A B : Scheme.{u}} (g : A ⟶ B) {n : ℕ} (X : Family n B) :
    familyOf ((((markedCurveStack n).map g.op.toLoc).toFunctor).obj X) =
      (familyOf X).pullback g := by
  rfl

/-- The family of an object of the curve stack has genus zero. -/
theorem familyOf_genusZero {n : ℕ} {T : Scheme.{u}} (X : Family n T) :
    (familyOf X).GenusZero :=
  ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T⟩)).obj X).2

/-- The sieve of an étale cover is an fppf covering sieve. -/
theorem cover_sieve_mem_fppf {T : Scheme.{u}}
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T) :
    Sieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fppfTopology T := by
  have hle : Scheme.etalePrecoverage ≤ Scheme.fppfPrecoverage :=
    Scheme.precoverage_mono fun _ _ _ _ ↦ ⟨inferInstance, inferInstance⟩
  have hmem : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fppfPrecoverage T := hle T 𝒰.mem₀
  show Sieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fppfPrecoverage.toGrothendieck T
  rw [← Precoverage.toGrothendieck_toCoverage]
  exact CategoryTheory.Coverage.mem_toGrothendieck_sieves_of_superset _
    (Sieve.le_generate _) hmem

/-- The total map of a composite arrow in a total category of the curve stack is the composite
of the total maps. -/
theorem markedCurveTotalMap_comp {n : ℕ}
    {a b c : Pseudofunctor.CoGrothendieck (markedCurveStack.{u} n)} (f : a ⟶ b) (g : b ⟶ c) :
    markedCurveTotalMap (f ≫ g) = markedCurveTotalMap f ≫ markedCurveTotalMap g := by
  have hmc0 : (familyHom (((markedCurveStack.{u} n).mapComp g.base.op.toLoc
        f.base.op.toLoc).inv.toNatTrans.app c.fiber)).left.hom =
      ((MarkedCurveFamily.pullbackCompIso g.base f.base n).inv.app
        (familyOf c.fiber)).1.left.hom := by
    unfold familyHom
    rw [show ((markedCurveStack.{u} n).mapComp g.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app
          c.fiber =
        ((ShrinkHoms.functor _).map (((markedCurveFamilies.{u} n).mapComp' g.base.op.toLoc
          f.base.op.toLoc (f.base ≫ g.base).op.toLoc (by rfl)).inv.toNatTrans.app
            ⟨⟨familyOf c.fiber⟩, familyOf_genusZero c.fiber⟩)) from rfl]
    rw [shrinkHoms_inverse_map_functor_map]
    rfl
  have hmc : (familyHom (((markedCurveStack.{u} n).mapComp g.base.op.toLoc
        f.base.op.toLoc).inv.toNatTrans.app c.fiber)).left.hom ≫
      pullback.fst (familyOf c.fiber).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map (f.base ≫ g.base))) =
    pullback.fst ((familyOf c.fiber).pullback g.base).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base)) ≫
      pullback.fst (familyOf c.fiber).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map g.base)) := by
    rw [hmc0]
    change pullback.lift (pullback.fst
        (pullback.snd (familyOf c.fiber).space.hom.hom
          (InducedCategory.Hom.hom (AlgSpace.ofScheme.map g.base)))
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base)) ≫
        pullback.fst (familyOf c.fiber).space.hom.hom
          (InducedCategory.Hom.hom (AlgSpace.ofScheme.map g.base)))
      (pullback.snd (pullback.snd (familyOf c.fiber).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map g.base)))
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base))) _ ≫ _ = _
    rw [pullback.lift_fst]
    rfl
  have hmapfst : pullback.map (familyOf b.fiber).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base))
        ((familyOf c.fiber).pullback g.base).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base))
        (familyHom g.fiber).left.hom (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans
          (congrArg InducedCategory.Hom.hom (Over.w (familyHom g.fiber))).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
      pullback.fst ((familyOf c.fiber).pullback g.base).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base)) =
    pullback.fst (familyOf b.fiber).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base)) ≫
      (familyHom g.fiber).left.hom := by
    simp only [pullback.map, pullback.lift_fst]
  unfold markedCurveTotalMap
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, familyHom_comp, familyHom_comp]
  change (familyHom f.fiber).left.hom ≫
      (familyHom (((markedCurveStack.{u} n).map f.base.op.toLoc).toFunctor.map
        g.fiber)).left.hom ≫
      (familyHom (((markedCurveStack.{u} n).mapComp g.base.op.toLoc
        f.base.op.toLoc).inv.toNatTrans.app c.fiber)).left.hom ≫ _ = _
  rw [familyHom_restrict_map f.base g.fiber]
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, Category.assoc]
  rw [hmc, ← Category.assoc (pullback.map (familyOf b.fiber).space.hom.hom
      (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base))
      ((familyOf c.fiber).pullback g.base).space.hom.hom
      (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base))
      (familyHom g.fiber).left.hom (𝟙 _) (𝟙 _) _ _)
    (pullback.fst ((familyOf c.fiber).pullback g.base).space.hom.hom
      (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base)))
    (pullback.fst (familyOf c.fiber).space.hom.hom
      (InducedCategory.Hom.hom (AlgSpace.ofScheme.map g.base))), hmapfst]
  simp only [Category.assoc]
  rw [Category.comp_id]
  exact (congrArg InducedCategory.Hom.hom (Over.w (familyHom g.fiber))).symm
  rw [Category.comp_id, Category.id_comp]

end HodgeAtoms
