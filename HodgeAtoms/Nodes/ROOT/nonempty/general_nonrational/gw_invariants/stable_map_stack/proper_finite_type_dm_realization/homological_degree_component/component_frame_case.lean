module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent
public import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.quotient_clopen_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.nested_full_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_numerical
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base

/-- The universal framed family pulled back along the classifying map of a quotient-stack
object is isomorphic to the pullback of the underlying marked map along its torsor, given the
pullback square of curves supplied by the frame torsor. -/
private theorem componentFrameCase_keyIso {Y : SmoothProjectiveComplexVariety} {n r : ℕ}
    {hd : 3 ≤ 3 * r + n} {H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.over.left}
    {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
      IsVeryAmple K (pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj H)}
    {pol : StableMapPolarizationData Y.over H hH n r hd}
    (fine : FineModuliSchemeOfFramedStableMapsData Y.over H hH n r hd pol)
    {P : CSch} (e : fine.P ≅ P) {G : CSch} [GrpObj G] [ModObj G P]
    {S : CSch} (q : QuotientStackObj G P S) (v : MarkedMapObject Y.over.hom S.hom n)
    (c : (fine.pullbackObj q.E (q.eps ≫ e.inv)).of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hb : IsPullback c (fine.pullbackObj q.E (q.eps ≫ e.inv)).of.obj.curve.toBase
      v.of.obj.curve.toBase q.π.left)
    (hmk : ∀ i, (fine.pullbackObj q.E (q.eps ≫ e.inv)).of.obj.curve.marking i ≫ c =
      q.π.left ≫ v.of.obj.curve.marking i)
    (hf : c ≫ (v.of.obj.map ≫ pullback.fst Y.over.hom S.hom) =
      (fine.pullbackObj q.E (q.eps ≫ e.inv)).of.obj.map ≫ pullback.fst Y.over.hom q.E.hom) :
    Nonempty (fine.pullbackObj q.E (q.eps ≫ e.inv) ≅
      ((markedMapSlicePseudofunctor Y.over.hom n).map q.π.op.toLoc).toFunctor.obj v) := by
  have hb0 : IsPullback
      (pullback.lift (pullback.fst Y.over.hom q.E.hom)
        (pullback.snd Y.over.hom q.E.hom ≫ q.π.left)
        (by simp [pullback.condition, Over.w q.π]))
      (pullback.snd Y.over.hom q.E.hom) (pullback.snd Y.over.hom S.hom) q.π.left := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by simp [pullback.lift_snd])
      (fun c => pullback.lift (c.fst ≫ pullback.fst Y.over.hom S.hom) c.snd ?_)
      (fun c => ?_) (fun c => ?_) (fun c m h₁ h₂ => ?_))
    · calc (c.fst ≫ pullback.fst Y.over.hom S.hom) ≫ Y.over.hom
          = c.fst ≫ (pullback.fst Y.over.hom S.hom ≫ Y.over.hom) := Category.assoc _ _ _
        _ = c.fst ≫ (pullback.snd Y.over.hom S.hom ≫ S.hom) := by rw [pullback.condition]
        _ = (c.fst ≫ pullback.snd Y.over.hom S.hom) ≫ S.hom := (Category.assoc _ _ _).symm
        _ = (c.snd ≫ q.π.left) ≫ S.hom := by rw [c.condition]
        _ = c.snd ≫ (q.π.left ≫ S.hom) := Category.assoc _ _ _
        _ = c.snd ≫ q.E.hom := by rw [Over.w q.π]
    · apply Limits.pullback.hom_ext
      · calc ((pullback.lift (c.fst ≫ pullback.fst Y.over.hom S.hom) c.snd _) ≫
              pullback.lift (pullback.fst Y.over.hom q.E.hom)
                (pullback.snd Y.over.hom q.E.hom ≫ q.π.left)
                (by simp [pullback.condition, Over.w q.π])) ≫
            pullback.fst Y.over.hom S.hom
          = (pullback.lift (c.fst ≫ pullback.fst Y.over.hom S.hom) c.snd _) ≫
              (pullback.lift (pullback.fst Y.over.hom q.E.hom)
                (pullback.snd Y.over.hom q.E.hom ≫ q.π.left)
                (by simp [pullback.condition, Over.w q.π]) ≫
              pullback.fst Y.over.hom S.hom) := Category.assoc _ _ _
        _ = (pullback.lift (c.fst ≫ pullback.fst Y.over.hom S.hom) c.snd _) ≫
              pullback.fst Y.over.hom q.E.hom := by rw [pullback.lift_fst]
        _ = c.fst ≫ pullback.fst Y.over.hom S.hom := pullback.lift_fst _ _ _
      · calc ((pullback.lift (c.fst ≫ pullback.fst Y.over.hom S.hom) c.snd _) ≫
              pullback.lift (pullback.fst Y.over.hom q.E.hom)
                (pullback.snd Y.over.hom q.E.hom ≫ q.π.left)
                (by simp [pullback.condition, Over.w q.π])) ≫
            pullback.snd Y.over.hom S.hom
          = (pullback.lift (c.fst ≫ pullback.fst Y.over.hom S.hom) c.snd _) ≫
              (pullback.lift (pullback.fst Y.over.hom q.E.hom)
                (pullback.snd Y.over.hom q.E.hom ≫ q.π.left)
                (by simp [pullback.condition, Over.w q.π]) ≫
              pullback.snd Y.over.hom S.hom) := Category.assoc _ _ _
        _ = (pullback.lift (c.fst ≫ pullback.fst Y.over.hom S.hom) c.snd _) ≫
              (pullback.snd Y.over.hom q.E.hom ≫ q.π.left) := by rw [pullback.lift_snd]
        _ = ((pullback.lift (c.fst ≫ pullback.fst Y.over.hom S.hom) c.snd _) ≫
              pullback.snd Y.over.hom q.E.hom) ≫ q.π.left := (Category.assoc _ _ _).symm
        _ = c.snd ≫ q.π.left := by rw [pullback.lift_snd]
        _ = c.fst ≫ pullback.snd Y.over.hom S.hom := c.condition.symm
    · exact pullback.lift_snd _ _ _
    · apply Limits.pullback.hom_ext
      · calc m ≫ pullback.fst Y.over.hom q.E.hom
          = m ≫ (pullback.lift (pullback.fst Y.over.hom q.E.hom)
              (pullback.snd Y.over.hom q.E.hom ≫ q.π.left)
              (by simp [pullback.condition, Over.w q.π]) ≫
            pullback.fst Y.over.hom S.hom) := by rw [pullback.lift_fst]
        _ = (m ≫ pullback.lift (pullback.fst Y.over.hom q.E.hom)
              (pullback.snd Y.over.hom q.E.hom ≫ q.π.left)
              (by simp [pullback.condition, Over.w q.π])) ≫
            pullback.fst Y.over.hom S.hom := (Category.assoc _ _ _).symm
        _ = c.fst ≫ pullback.fst Y.over.hom S.hom :=
          congrArg (· ≫ pullback.fst Y.over.hom S.hom) h₁
        _ = pullback.lift (c.fst ≫ pullback.fst Y.over.hom S.hom) c.snd _ ≫
              pullback.fst Y.over.hom q.E.hom := (pullback.lift_fst _ _ _).symm
      · calc m ≫ pullback.snd Y.over.hom q.E.hom
          = c.snd := h₂
        _ = pullback.lift (c.fst ≫ pullback.fst Y.over.hom S.hom) c.snd _ ≫
              pullback.snd Y.over.hom q.E.hom := (pullback.lift_snd _ _ _).symm
  have hab : (fine.pullbackObj q.E (q.eps ≫ e.inv)).of.obj.map ≫
        pullback.lift (pullback.fst Y.over.hom q.E.hom)
          (pullback.snd Y.over.hom q.E.hom ≫ q.π.left)
          (by simp [pullback.condition, Over.w q.π]) =
      c ≫ v.of.obj.map := by
    apply Limits.pullback.hom_ext
    · calc ((fine.pullbackObj q.E (q.eps ≫ e.inv)).of.obj.map ≫
          pullback.lift (pullback.fst Y.over.hom q.E.hom)
            (pullback.snd Y.over.hom q.E.hom ≫ q.π.left)
            (by simp [pullback.condition, Over.w q.π])) ≫
        pullback.fst Y.over.hom S.hom
      = (fine.pullbackObj q.E (q.eps ≫ e.inv)).of.obj.map ≫
          (pullback.lift (pullback.fst Y.over.hom q.E.hom)
            (pullback.snd Y.over.hom q.E.hom ≫ q.π.left)
            (by simp [pullback.condition, Over.w q.π]) ≫
          pullback.fst Y.over.hom S.hom) := Category.assoc _ _ _
        _ = (fine.pullbackObj q.E (q.eps ≫ e.inv)).of.obj.map ≫
          pullback.fst Y.over.hom q.E.hom := by rw [pullback.lift_fst]
        _ = c ≫ v.of.obj.map ≫ pullback.fst Y.over.hom S.hom := hf.symm
        _ = (c ≫ v.of.obj.map) ≫ pullback.fst Y.over.hom S.hom := (Category.assoc _ _ _).symm
    · calc ((fine.pullbackObj q.E (q.eps ≫ e.inv)).of.obj.map ≫
          pullback.lift (pullback.fst Y.over.hom q.E.hom)
            (pullback.snd Y.over.hom q.E.hom ≫ q.π.left)
            (by simp [pullback.condition, Over.w q.π])) ≫
        pullback.snd Y.over.hom S.hom
      = (fine.pullbackObj q.E (q.eps ≫ e.inv)).of.obj.map ≫
          (pullback.lift (pullback.fst Y.over.hom q.E.hom)
            (pullback.snd Y.over.hom q.E.hom ≫ q.π.left)
            (by simp [pullback.condition, Over.w q.π]) ≫
          pullback.snd Y.over.hom S.hom) := Category.assoc _ _ _
        _ = (fine.pullbackObj q.E (q.eps ≫ e.inv)).of.obj.map ≫
          (pullback.snd Y.over.hom q.E.hom ≫ q.π.left) := by rw [pullback.lift_snd]
        _ = ((fine.pullbackObj q.E (q.eps ≫ e.inv)).of.obj.map ≫
          pullback.snd Y.over.hom q.E.hom) ≫ q.π.left := (Category.assoc _ _ _).symm
        _ = (fine.pullbackObj q.E (q.eps ≫ e.inv)).of.obj.curve.toBase ≫ q.π.left :=
          by rw [(fine.pullbackObj q.E (q.eps ≫ e.inv)).of.obj.w]
        _ = c ≫ v.of.obj.curve.toBase := hb.w.symm
        _ = c ≫ (v.of.obj.map ≫ pullback.snd Y.over.hom S.hom) := by rw [v.of.obj.w]
        _ = (c ≫ v.of.obj.map) ≫ pullback.snd Y.over.hom S.hom := (Category.assoc _ _ _).symm
  have hisoP := PrestableMap.isoPullback v.of.obj q.π.left _ hb0 _ c hb hmk hab
  have hident : (v.of.obj.pullback q.π.left).postcomp hb0.isoPullback.inv
        hb0.isoPullback_inv_snd =
      (((markedMapSlicePseudofunctor Y.over.hom n).map q.π.op.toLoc).toFunctor.obj v).of.obj := by
    have h1 : hb0.isoPullback.inv =
        pullback.map (pullback.snd Y.over.hom S.hom) q.π.left Y.over.hom q.E.hom
          (pullback.fst Y.over.hom S.hom) (𝟙 _) S.hom (by simp [pullback.condition])
          (by simp) := by
      apply Limits.pullback.hom_ext
      · calc hb0.isoPullback.inv ≫ pullback.fst Y.over.hom q.E.hom
          = hb0.isoPullback.inv ≫
              (pullback.lift (pullback.fst Y.over.hom q.E.hom)
                (pullback.snd Y.over.hom q.E.hom ≫ q.π.left)
                (by simp [pullback.condition, Over.w q.π]) ≫
              pullback.fst Y.over.hom S.hom) := by rw [pullback.lift_fst]
        _ = (hb0.isoPullback.inv ≫
              pullback.lift (pullback.fst Y.over.hom q.E.hom)
                (pullback.snd Y.over.hom q.E.hom ≫ q.π.left)
                (by simp [pullback.condition, Over.w q.π])) ≫
            pullback.fst Y.over.hom S.hom := (Category.assoc _ _ _).symm
        _ = pullback.fst (pullback.snd Y.over.hom S.hom) q.π.left ≫
              pullback.fst Y.over.hom S.hom := by rw [IsPullback.isoPullback_inv_fst]
        _ = pullback.map (pullback.snd Y.over.hom S.hom) q.π.left Y.over.hom q.E.hom
              (pullback.fst Y.over.hom S.hom) (𝟙 _) S.hom (by simp [pullback.condition])
              (by simp) ≫ pullback.fst Y.over.hom q.E.hom := by
            simp only [pullback.map, pullback.lift_fst]
      · calc hb0.isoPullback.inv ≫ pullback.snd Y.over.hom q.E.hom
          = pullback.snd (pullback.snd Y.over.hom S.hom) q.π.left :=
            IsPullback.isoPullback_inv_snd _
        _ = pullback.map (pullback.snd Y.over.hom S.hom) q.π.left Y.over.hom q.E.hom
              (pullback.fst Y.over.hom S.hom) (𝟙 _) S.hom (by simp [pullback.condition])
              (by simp) ≫ pullback.snd Y.over.hom q.E.hom := by
            simp only [pullback.map, pullback.lift_snd, Category.comp_id]
    show (v.of.obj.pullback q.π.left).postcomp hb0.isoPullback.inv hb0.isoPullback_inv_snd =
      (v.of.obj.pullback q.π.left).postcomp
        (pullback.map (pullback.snd Y.over.hom S.hom) q.π.left Y.over.hom q.E.hom
          (pullback.fst Y.over.hom S.hom) (𝟙 _) S.hom (by simp [pullback.condition])
          (by simp))
        (by simp [pullback.map, pullback.lift_snd])
    congr 1
  have hisoP' : (fine.pullbackObj q.E (q.eps ≫ e.inv)).of.obj ≅
      (((markedMapSlicePseudofunctor Y.over.hom n).map q.π.op.toLoc).toFunctor.obj v).of.obj :=
    hident ▸ hisoP
  exact ⟨Core.isoMk (ObjectProperty.isoMk _ hisoP')⟩

/-- In the nonempty range the class-`β` locus of the frame scheme is an invariant open and closed subscheme presenting the stack as a quotient. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_frame_case"]
theorem homologicalDegreeComponent_frameCase (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n β
    let stable := stableMapObjectProperty Y.structureMap n
    let both : F.ObjectProperty := markedStableMapDegreeObjectProperty Y.structureMap n β
    letI : both.IsClosedUnderMapObj :=
      ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange Y n).1 β).choose_spec.2.2
    let K := both.fullsubcategory
      ∀ (N : ℕ) (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left],
        let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
        letI := ComplexPoint.secondCountableTopology Y.over
        let Ttop := TopCat.of (ComplexPoint Y.over)
        let d := ((Ttop.singularKronecker ℤ 2
          ((cochainModelComparison ℤ Ttop 2).hom
            (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) H))).hom
          (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β))
        let numerical := stableMapPolarizationDegreeProperty Y.over H n d
        letI := (stableMapEffectiveDescent Y N j n d).2.1.choose
        let Num := numerical.fullsubcategory
        letI := stableMapObjectProperty_isClosed Y.structureMap n
        ∀ (r : ℕ) (_ : (r : ℤ) = d) (hd : 3 ≤ 3 * r + n),
          let P := hilbertGraphFrameScheme Y N j n r hd
          let G := (TauCeti.GeneralLinear.groupScheme ℂ (3 * r + n - 1)).X
          (∃ (hH : ∀ (L : Type) [Field L] [IsAlgClosed L] (s : Spec (.of L) ⟶ Base),
              letI : (pullback Y.over.hom s).Over (Spec (.of L)) := ⟨pullback.snd Y.over.hom s⟩
              IsVeryAmple L (pullback Y.over.hom s)
                ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj H))
            (pol : StableMapPolarizationData Y.over H hH n r hd)
            (fine : FineModuliSchemeOfFramedStableMapsData Y.over H hH n r hd pol)
            (e : fine.P ≅ P) (act : ModObj G P),
            letI := act
            let FC := (frameAction_exists.1 Y.over H hH n r hd pol fine).choose
            (∀ (S : CSch) (v : MarkedMapObject Y.over.hom S.hom n), pol.sheaf S v =
              stableMapPolarization v.of.obj.curve (v.of.obj.map ≫ pullback.fst _ _) H) ∧
            (∀ (S : CSch) (g : S ⟶ G) (p : S ⟶ P), g • p = FC.act S g (p ≫ e.inv) ≫ e.hom) ∧
            let U := markedMapDescendedDegreeOpen Y.structureMap n P (fine.pullbackObj P e.inv) β
            let PB := Over.mk (U.ι ≫ P.hom)
            let m : PB ⟶ P := Over.homMk U.ι
            IsClosedImmersion m.left ∧ IsOpenImmersion m.left ∧
            LocallyOfFiniteType PB.hom ∧ QuasiCompact PB.hom ∧
            (∀ (T : CSch) (p : T ⟶ P), degree.prop ⟨op T⟩ (fine.pullbackObj T (p ≫ e.inv)) ↔
              ∃! l : T ⟶ PB, l ≫ m = p) ∧
            ∃ a : ModObj G PB, letI := a
              IsModHom G m ∧ ∃ Θ : K.StrongTrans (quotientSlice G PB),
                (∀ S : CSch, (Θ.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
                ∀ (S : CSch) (x : K.obj ⟨op S⟩),
                  let q := (Θ.app ⟨op S⟩).toFunctor.obj x
                  Nonempty (fine.pullbackObj q.E (q.eps ≫ m ≫ e.inv) ≅
                    (F.map q.π.op.toLoc).toFunctor.obj x.obj)) := by
  intro F degree stable both K N j _ H Ttop d numerical Num
  intro r hr hd
  letI : (degree).IsClosedUnderMapObj :=
    ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{u_1} Y n).1 β).choose
  have hdegIso : (degree).IsClosedUnderIsomorphisms :=
    ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{u_1} Y n).1 β).choose_spec.1
  have hofiso : ∀ {T : CSch} {A B : F.obj ⟨op T⟩} (i : A ≅ B),
      degree.prop ⟨op T⟩ A → degree.prop ⟨op T⟩ B := by
    intro T A B i h
    haveI : (degree.prop ⟨op T⟩).IsClosedUnderIsomorphisms := hdegIso.isClosedUnderIsomorphisms _
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso i h
  have hFQ := frameQuotientEquivalence Y N j n r hd
  obtain ⟨hH, pol, hpol, fine, e, act, hact, Θ, hΘeq, hτ, -⟩ := hFQ
  letI := act
  haveI : stable.IsClosedUnderMapObj := stableMapObjectProperty_isClosed Y.structureMap n
  haveI : Pseudofunctor.ObjectProperty.IsClosedUnderMapObj (F := stable.fullsubcategory)
      (stableMapPolarizationDegreeProperty Y.over H n (r : ℤ)) :=
    (stableMapEffectiveDescent Y N j n (r : ℤ)).2.1.choose
  haveI : both.IsClosedUnderMapObj :=
    ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{u_1} Y n).1 β).choose_spec.2.2
  have hnum : ∀ (S : CSch) (x : K.obj ⟨op S⟩),
      (stableMapPolarizationDegreeProperty Y.over H n (r : ℤ)).prop ⟨op S⟩
        ⟨x.obj, (markedStableMapDegreeObjectProperty_prop_iff.mp x.property).2⟩ := by
    rw [hr]
    exact homologicalDegreeComponent_numerical.{u_1} Y n β N j
  have hQ : ∀ (T : LocallyDiscrete CSchᵒᵖ) (x : both.fullsubcategory.obj T),
      stable.prop T x.obj :=
    fun _ x => (markedStableMapDegreeObjectProperty_prop_iff.mp x.property).2
  have hR : ∀ (T : LocallyDiscrete CSchᵒᵖ) (x : both.fullsubcategory.obj T),
      (stableMapPolarizationDegreeProperty Y.over H n (r : ℤ)).prop T ⟨x.obj, hQ T x⟩ :=
    fun T x => hnum T.as.unop x
  obtain ⟨inc, hincIso, hincFF⟩ :=
    exists_nestedFullInclusion both stable (stableMapPolarizationDegreeProperty Y.over H n (r : ℤ)) hQ hR
  refine ⟨hH, pol, fine, e, act, hpol, hact, ?_⟩
  intro U PB m
  obtain ⟨hres, -, -, -, hbc, -⟩ :=
    (arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{u_1} Y n).2.2 _
      (fine.pullbackObj _ e.inv)
  haveI hopen : IsOpenImmersion U.ι := (hres β).1
  haveI hclosed : IsClosedImmersion U.ι := (hres β).2.1
  haveI : IsOpenImmersion m.left := hopen
  haveI : IsClosedImmersion m.left := hclosed
  have hfactor : ∀ (T : CSch) (p : T ⟶ _), degree.prop ⟨op T⟩ (fine.pullbackObj T (p ≫ e.inv)) ↔
      ∃! l : T ⟶ PB, l ≫ m = p := by
    intro T p
    have hiso : fine.pullbackObj T (p ≫ e.inv) ≅
        ((markedMapSlicePseudofunctor Y.structureMap n).map p.op.toLoc).toFunctor.obj
          (fine.pullbackObj _ e.inv) := by
      rw [fine.pullbackObj_eq T (p ≫ e.inv), fine.pullbackObj_eq _ e.inv,
        markedMapSlicePseudofunctor_map_obj _ _ (p ≫ e.inv) fine.u_univ,
        markedMapSlicePseudofunctor_map_obj _ _ e.inv fine.u_univ]
      show (markedMapPull Y.structureMap n (p ≫ e.inv)).obj fine.u_univ ≅
        (markedMapPull Y.structureMap n p).obj
          ((markedMapPull Y.structureMap n e.inv).obj fine.u_univ)
      exact (markedMapPullComp _ _ _ _).app _
    have hdegiff : degree.prop ⟨op T⟩ (fine.pullbackObj T (p ≫ e.inv)) ↔
        degree.prop ⟨op T⟩ ((F.map p.op.toLoc).toFunctor.obj (fine.pullbackObj _ e.inv)) :=
      ⟨fun h => hofiso hiso h, fun h => hofiso hiso.symm h⟩
    exact hdegiff.trans ((hbc T p).2 β)
  have hm : ∀ (T : CSch)
      (g : T ⟶ (TauCeti.GeneralLinear.groupScheme ℂ (3 * r + n - 1)).X) (l : T ⟶ PB),
      ∃ l' : T ⟶ PB, l' ≫ m = g • (l ≫ m) := by
    intro T g l
    haveI : Mono m := Over.mono_of_mono_left m
    have hdeg_a : degree.prop ⟨op T⟩ (fine.pullbackObj T ((l ≫ m) ≫ e.inv)) :=
      (hfactor T (l ≫ m)).mpr ⟨l, rfl, fun l' hl' => (cancel_mono m).mp hl'⟩
    obtain ⟨φ, -⟩ := (frameAction_exists.1 Y.over H hH n r hd pol fine).choose.act_eq T g
      ((l ≫ m) ≫ e.inv)
    have hactT : (g • (l ≫ m)) ≫ e.inv =
        (frameAction_exists.1 Y.over H hH n r hd pol fine).choose.act T g ((l ≫ m) ≫ e.inv) := by
      rw [hact T g (l ≫ m)]
      simp
    have φ' : fine.pullbackObj T
          ((frameAction_exists.1 Y.over H hH n r hd pol fine).choose.act T g ((l ≫ m) ≫ e.inv)) ≅
        fine.pullbackObj T ((l ≫ m) ≫ e.inv) := by
      rw [(frameAction_exists.1 Y.over H hH n r hd pol fine).choose_spec.1]
      exact φ
    have hdeg_ga : degree.prop ⟨op T⟩ (fine.pullbackObj T ((g • (l ≫ m)) ≫ e.inv)) := by
      rw [hactT]
      exact hofiso φ'.symm hdeg_a
    obtain ⟨l', hl', -⟩ := (hfactor T (g • (l ≫ m))).mp hdeg_ga
    exact ⟨l', hl'⟩
  haveI hPLFT : LocallyOfFiniteType (hilbertGraphFrameScheme Y N j n r hd).hom := by
    haveI := fine.finiteType
    have hw : e.inv.left ≫ fine.P.hom = (hilbertGraphFrameScheme Y N j n r hd).hom :=
      Over.w e.inv
    rw [← hw]
    infer_instance
  haveI hPQC : QuasiCompact (hilbertGraphFrameScheme Y N j n r hd).hom := by
    haveI := fine.quasiCompact
    have hw : e.inv.left ≫ fine.P.hom = (hilbertGraphFrameScheme Y N j n r hd).hom :=
      Over.w e.inv
    rw [← hw]
    infer_instance
  haveI : (stableMapPolarizationDegreeProperty Y.over H n (r : ℤ)).IsClosedUnderMapObj :=
    (stableMapEffectiveDescent Y N j n (r : ℤ)).2.1.choose
  have hiso_inc : ∀ (T : CSch) (y : K.obj ⟨op T⟩),
      ((inc.app ⟨op T⟩).toFunctor.obj y).obj.obj ≅ y.obj := fun T y =>
    { hom := (hincIso.some.hom.as.app ⟨op T⟩).toNatTrans.app y
      inv := (hincIso.some.inv.as.app ⟨op T⟩).toNatTrans.app y
      hom_inv_id := congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app y)
        hincIso.some.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app y)
        hincIso.some.inv_hom_id }
  have keyIso : ∀ (S : CSch)
      (ξ : (stableMapPolarizationDegreeProperty Y.over H n (r : ℤ)).fullsubcategory.obj ⟨op S⟩),
      Nonempty (fine.pullbackObj ((Θ.app ⟨op S⟩).toFunctor.obj ξ).E
        (((Θ.app ⟨op S⟩).toFunctor.obj ξ).eps ≫ e.inv) ≅
        (F.map (((Θ.app ⟨op S⟩).toFunctor.obj ξ).π.op.toLoc)).toFunctor.obj ξ.obj.obj) := by
    intro S ξ
    obtain ⟨τS, hτall, -⟩ := hτ S
    have hτξ := (hτall ξ).2.2
    exact componentFrameCase_keyIso fine e ((Θ.app ⟨op S⟩).toFunctor.obj ξ) ξ.obj.obj
      hτξ.choose hτξ.choose_spec.choose hτξ.choose_spec.choose_spec.choose
      hτξ.choose_spec.choose_spec.choose_spec.choose
  have hess : ∀ (T : CSch)
      (x : (stableMapPolarizationDegreeProperty Y.over H n (r : ℤ)).fullsubcategory.obj ⟨op T⟩),
      (∃ y : K.obj ⟨op T⟩, Nonempty ((inc.app ⟨op T⟩).toFunctor.obj y ≅ x)) ↔
        ∃ l : ((Θ.app ⟨op T⟩).toFunctor.obj x).E ⟶ PB,
          l ≫ m = ((Θ.app ⟨op T⟩).toFunctor.obj x).eps := by
    intro T x
    obtain ⟨-, -, -, -, -, hdesc⟩ :=
      (arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{u_1} Y n).2.2 T x.obj.obj
    constructor
    · rintro ⟨y, ⟨iy⟩⟩
      have hdeg_y : degree.prop ⟨op T⟩ y.obj :=
        (markedStableMapDegreeObjectProperty_prop_iff.mp y.property).1
      have hisoF : ((inc.app ⟨op T⟩).toFunctor.obj y).obj.obj ≅ x.obj.obj := by
        have h1 : (((inc.app ⟨op T⟩).toFunctor.obj y).obj) ≅ x.obj :=
          (ObjectProperty.ι _).mapIso iy
        exact (ObjectProperty.ι _).mapIso h1
      have hdeg_x : degree.prop ⟨op T⟩ x.obj.obj :=
        hofiso ((hiso_inc T y).symm.trans hisoF) hdeg_y
      have hdeg_pb : degree.prop ⟨op (((Θ.app ⟨op T⟩).toFunctor.obj x).E)⟩
          ((F.map (((Θ.app ⟨op T⟩).toFunctor.obj x).π.op.toLoc)).toFunctor.obj x.obj.obj) :=
        degree.map_obj hdeg_x _
      have hdeg_w : degree.prop ⟨op (((Θ.app ⟨op T⟩).toFunctor.obj x).E)⟩
          (fine.pullbackObj _ (((Θ.app ⟨op T⟩).toFunctor.obj x).eps ≫ e.inv)) :=
        hofiso (keyIso T x).some.symm hdeg_pb
      obtain ⟨l, hl, -⟩ := (hfactor _ (((Θ.app ⟨op T⟩).toFunctor.obj x).eps)).mp hdeg_w
      exact ⟨l, hl⟩
    · rintro ⟨l, hl⟩
      haveI : Mono m := Over.mono_of_mono_left m
      have hdeg_w : degree.prop ⟨op (((Θ.app ⟨op T⟩).toFunctor.obj x).E)⟩
          (fine.pullbackObj _ (((Θ.app ⟨op T⟩).toFunctor.obj x).eps ≫ e.inv)) :=
        (hfactor _ (((Θ.app ⟨op T⟩).toFunctor.obj x).eps)).mpr
          ⟨l, hl, fun l' hl' => (cancel_mono m).mp (hl'.trans hl.symm)⟩
      have hdeg_pb : degree.prop ⟨op (((Θ.app ⟨op T⟩).toFunctor.obj x).E)⟩
          ((F.map (((Θ.app ⟨op T⟩).toFunctor.obj x).π.op.toLoc)).toFunctor.obj x.obj.obj) :=
        hofiso (keyIso T x).some hdeg_w
      have hsurj : ∀ s : T.left, ∃ (_ : PUnit) (t : ((Θ.app ⟨op T⟩).toFunctor.obj x).E.left),
          (((Θ.app ⟨op T⟩).toFunctor.obj x).π.left) t = s := by
        intro s
        have hsurj' : Surjective (((Θ.app ⟨op T⟩).toFunctor.obj x).π.left) :=
          ((Θ.app ⟨op T⟩).toFunctor.obj x).isTorsor.isSurjective
        obtain ⟨t, ht⟩ := hsurj'.surj s
        exact ⟨PUnit.unit, t, ht⟩
      have hdeg_x : degree.prop ⟨op T⟩ x.obj.obj :=
        ((hdesc β PUnit (fun _ => ((Θ.app ⟨op T⟩).toFunctor.obj x).E)
          (fun _ => ((Θ.app ⟨op T⟩).toFunctor.obj x).π) hsurj)).mpr (fun _ => hdeg_pb)
      refine ⟨⟨x.obj.obj, markedStableMapDegreeObjectProperty_prop_iff.mpr
        ⟨hdeg_x, x.obj.property⟩⟩, ⟨?_⟩⟩
      exact ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (hiso_inc T _))
  obtain ⟨aPB, haPB, Θ', hΘ'eq, hu⟩ := quotientSlice_clopenRestriction _ _ _ m hm inc
    (fun T => hincFF ⟨op T⟩) Θ hΘeq hess
  refine ⟨(hres β).2.1, (hres β).1, ?_, ?_, hfactor, aPB, haPB, Θ', hΘ'eq, ?_⟩
  · show LocallyOfFiniteType (U.ι ≫ (hilbertGraphFrameScheme Y N j n r hd).hom)
    infer_instance
  · show QuasiCompact (U.ι ≫ (hilbertGraphFrameScheme Y N j n r hd).hom)
    infer_instance
  · intro S y
    obtain ⟨u, huπ, huε, -⟩ := hu S y
    have h1 : fine.pullbackObj ((Θ'.app ⟨op S⟩).toFunctor.obj y).E
          (((Θ'.app ⟨op S⟩).toFunctor.obj y).eps ≫ m ≫ e.inv) ≅
        ((markedMapSlicePseudofunctor Y.structureMap n).map u.hom.op.toLoc).toFunctor.obj
          (fine.pullbackObj (((Θ.app ⟨op S⟩).toFunctor.obj
            ((inc.app ⟨op S⟩).toFunctor.obj y)).E)
            (((Θ.app ⟨op S⟩).toFunctor.obj ((inc.app ⟨op S⟩).toFunctor.obj y)).eps ≫ e.inv)) := by
      rw [← Category.assoc, huε, Category.assoc]
      simp only [fine.pullbackObj_eq]
      show (markedMapPull Y.structureMap n
          (u.hom ≫ (((Θ.app ⟨op S⟩).toFunctor.obj
            ((inc.app ⟨op S⟩).toFunctor.obj y)).eps ≫ e.inv))).obj fine.u_univ ≅
        (markedMapPull Y.structureMap n u.hom).obj
          ((markedMapPull Y.structureMap n
            (((Θ.app ⟨op S⟩).toFunctor.obj
              ((inc.app ⟨op S⟩).toFunctor.obj y)).eps ≫ e.inv)).obj fine.u_univ)
      exact (markedMapPullComp _ _ _ _).app _
    have h2 := (F.map u.hom.op.toLoc).toFunctor.mapIso (keyIso S
      ((inc.app ⟨op S⟩).toFunctor.obj y)).some
    have h3 : ((markedMapSlicePseudofunctor Y.structureMap n).map u.hom.op.toLoc).toFunctor.obj
          (((markedMapSlicePseudofunctor Y.structureMap n).map
            (((Θ.app ⟨op S⟩).toFunctor.obj
              ((inc.app ⟨op S⟩).toFunctor.obj y)).π.op.toLoc)).toFunctor.obj
            ((inc.app ⟨op S⟩).toFunctor.obj y).obj.obj) ≅
        ((markedMapSlicePseudofunctor Y.structureMap n).map
          ((Θ'.app ⟨op S⟩).toFunctor.obj y).π.op.toLoc).toFunctor.obj y.obj := by
      rw [← huπ]
      show (markedMapPull Y.structureMap n u.hom).obj
          ((markedMapPull Y.structureMap n
            ((Θ.app ⟨op S⟩).toFunctor.obj
              ((inc.app ⟨op S⟩).toFunctor.obj y)).π).obj
            ((inc.app ⟨op S⟩).toFunctor.obj y).obj.obj) ≅
        (markedMapPull Y.structureMap n
          (u.hom ≫ ((Θ.app ⟨op S⟩).toFunctor.obj
            ((inc.app ⟨op S⟩).toFunctor.obj y)).π)).obj y.obj
      exact ((markedMapPullComp _ _ _ _).app _).symm.trans
        ((markedMapPull Y.structureMap n
          (u.hom ≫ ((Θ.app ⟨op S⟩).toFunctor.obj
            ((inc.app ⟨op S⟩).toFunctor.obj y)).π)).mapIso (hiso_inc S y))
    exact ⟨h1.trans (h2.trans h3)⟩

end HodgeAtoms.HilbertGraph
