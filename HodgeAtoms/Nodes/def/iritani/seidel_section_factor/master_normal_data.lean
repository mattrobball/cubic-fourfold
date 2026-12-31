module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.master_center
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.scheme_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import Hironaka.Scheme.BlowUp.Glue.BlowUp
import Hironaka.Scheme.BlowUpSequence.RestrictDivisors
import Hironaka.Scheme.Snc.RelativeDimensionConstant
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.GenericQuotientFlat
import TauCeti.AlgebraicGeometry.IdealSheaf.Regular
import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.NormalCone.Regular.Basic
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineInvolutionNotSeparated
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.FiniteType
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFormula

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- The actual three fixed immersions have finite locally free conormal sheaves and are
equivariant for the trivial action on their sources. -/
@[blueprint "seidel_master_fixed_normal_data"]
theorem seidelMasterFixedNormalData
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
        projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj T (masterBlowup X I) := g.action
    (letI : ModObj T X := ModObj.trivialAction T X
     ∃ hcl : IsClosedImmersion g.infinityComponent.left,
       IsModHom T g.infinityComponent ∧
         (letI := hcl
          Scheme.Modules.isFiniteLocallyFree X.left
            (Scheme.Hom.conormal g.infinityComponent.left).obj)) ∧
    (letI : ModObj T Z[X,I] := ModObj.trivialAction T Z[X,I]
     ∃ hcl : IsClosedImmersion g.centerComponent.left,
       IsModHom T g.centerComponent ∧
         (letI := hcl
          Scheme.Modules.isFiniteLocallyFree I.subscheme
            (Scheme.Hom.conormal g.centerComponent.left).obj)) ∧
    (letI : ModObj T Bl[X,I] := ModObj.trivialAction T Bl[X,I]
     ∃ hcl : IsClosedImmersion g.special.left,
       IsModHom T g.special ∧
         (letI := hcl
          Scheme.Modules.isFiniteLocallyFree I.blowUp
            (Scheme.Hom.conormal g.special.left).obj)) := by
  let hXvar : «def.projective_variety» X.left X.hom :=
    ⟨inferInstance, inferInstance⟩
  obtain ⟨n, hDdim, hWdim, hDproj, hWproj⟩ :=
    HodgeAtoms.degenerationExceptionalAndBlowupProjectiveSmooth X hXvar I r hr hcodim
  let W : Over S := masterBlowup X I
  let Z : Over S := Z[X,I]
  let Bl : Over S := Bl[X,I]
  letI : ModObj T W := g.action
  letI : SmoothOfRelativeDimension (n + 1) W.hom := hWdim
  letI : IsProjective W.hom := hWproj
  have hP1Int : AlgebraicGeometry.IsIntegral (ProjectiveSpace (Fin 2) S) :=
    HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  let Xline : Over S := X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  have hXlineLeft : Xline.left = pullback X.hom (ProjectiveSpace.toBase (Fin 2) S) := by
    simp [Xline, Over.mk_hom, Over.tensorObj_left]
  have hXlineInt : AlgebraicGeometry.IsIntegral Xline.left := by
    rw [hXlineLeft]
    letI : AlgebraicGeometry.IsIntegral (ProjectiveSpace (Fin 2) S) := hP1Int
    exact Stacks.AlgebraicGeometry.GenericQuotientFlat.isIntegral_pullback_of_isAlgClosed
      X.hom (ProjectiveSpace.toBase (Fin 2) S)
  letI : AlgebraicGeometry.IsIntegral Xline.left := hXlineInt
  have hWemptyOr : IsEmpty W.left ∨ IrreducibleSpace W.left := by
    rw [show W.left = (masterBlowupCentre X I).blowUp by
      exact HodgeAtoms.masterBlowup_left X I]
    exact HodgeAtoms.hironakaIntegralSchemeBlowUpEmptyOrIrreducible Xline.left
      (masterBlowupCentre X I)
  have hWne : Nonempty W.left := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
    exact ⟨g.infinityComponent.left x⟩
  have hWirr : IrreducibleSpace W.left := by
    rcases hWemptyOr with hEmpty | hIrr
    · rcases hWne with ⟨w⟩
      exact False.elim (hEmpty.false w)
    · exact hIrr
  letI : IrreducibleSpace W.left := hWirr
  have hBlEmptyOr : IsEmpty I.blowUp ∨ IrreducibleSpace I.blowUp :=
    HodgeAtoms.hironakaIntegralSchemeBlowUpEmptyOrIrreducible X.left I
  have hBlSmooth : Smooth (I.blowUpπ ≫ X.hom) :=
    AlgebraicGeometry.smooth_blowUpπ_comp_of_smooth' X.hom I
  letI : Smooth W.hom := SmoothOfRelativeDimension.smooth (n + 1) W.hom
  letI : Smooth Z.hom := by
    change Smooth (I.subschemeι ≫ X.hom)
    infer_instance
  letI : Smooth Bl.hom := hBlSmooth
  letI : IsProper X.hom := inferInstance
  letI : QuasiCompact X.hom := inferInstance
  letI : IsProper W.hom := inferInstance
  letI : QuasiCompact W.hom := inferInstance
  letI : IsProper (I.subschemeι ≫ X.hom) := inferInstance
  letI : QuasiCompact (I.subschemeι ≫ X.hom) := inferInstance
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hBlProper : IsProper (I.blowUpπ ≫ X.hom) := by
    letI : IsProper I.blowUpπ :=
      AlgebraicGeometry.Scheme.IdealSheafData.blowUp.isProper_π I
    infer_instance
  letI : IsProper (I.blowUpπ ≫ X.hom) := hBlProper
  letI : QuasiCompact (I.blowUpπ ≫ X.hom) := inferInstance
  letI : IrreducibleSpace Z.left := by
    change IrreducibleSpace I.subscheme
    infer_instance
  letI : QuasiCompact Z.hom := by
    change QuasiCompact (I.subschemeι ≫ X.hom)
    infer_instance
  letI : QuasiCompact Bl.hom := by
    change QuasiCompact (I.blowUpπ ≫ X.hom)
    infer_instance
  have pairConormal
      (Y W : Over S)
      [Smooth Y.hom] [QuasiCompact Y.hom]
      [Smooth W.hom] [QuasiCompact W.hom]
      [IrreducibleSpace W.left]
      (i : Y ⟶ W) [IsClosedImmersion i.left]
      (hY : IsEmpty Y.left ∨ IrreducibleSpace Y.left)
      (dW : ℕ) [SmoothOfRelativeDimension dW W.hom] :
      Scheme.Modules.isFiniteLocallyFree Y.left
        (Scheme.Hom.conormal i.left).obj := by
    letI : SmoothOfRelativeDimension dW (W.hom ≫ 𝟙 S) := by
      simpa using (inferInstance : SmoothOfRelativeDimension dW W.hom)
    letI : LocallyOfFiniteType W.hom :=
      _root_.Stacks.Discriminant.locallyOfFiniteType_of_smoothOfRelativeDimension
        (𝟙 S) W.hom dW
    letI : LocallyOfFiniteType (W.left ↘ S) := by
      change LocallyOfFiniteType W.hom
      infer_instance
    letI : LocallyOfFiniteType i.left := inferInstance
    letI : LocallyOfFiniteType Y.hom := by
      rw [← Over.w i]
      infer_instance
    letI : LocallyOfFiniteType (Y.left ↘ S) := by
      change LocallyOfFiniteType Y.hom
      infer_instance
    rcases hY with hEmpty | hIrr
    · have hreg : i.left.IsRegularImmersion 0 := by
        rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion,
          Scheme.IdealSheafData.isLocallyRegular_iff]
        intro x hx
        have hxrange : x ∈ Set.range i.left := by
          rw [← SetLike.mem_coe, Scheme.Hom.support_ker,
            i.left.isClosedEmbedding.isClosed_range.closure_eq] at hx
          exact hx
        obtain ⟨y, rfl⟩ := hxrange
        exact False.elim (hEmpty.false y)
      exact hreg.isFiniteLocallyFree_conormal
    · letI : IrreducibleSpace Y.left := hIrr
      obtain ⟨dY, hYrel⟩ :=
        AlgebraicGeometry.exists_smoothOfRelativeDimension_of_preconnectedSpace Y.hom
      letI : SmoothOfRelativeDimension dY Y.hom := hYrel
      have hdimY : topologicalKrullDim Y.left = dY :=
        TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension Y.hom
      have hdimW : topologicalKrullDim W.left = dW :=
        TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension W.hom
      have hdimNat : dY ≤ dW := by
        have hdimLE := i.left.isClosedEmbedding.isInducing.topologicalKrullDim_le
        rw [hdimY, hdimW] at hdimLE
        norm_cast at hdimLE
      let c := dW - dY
      have hdimShift : dY + c = dW := by
        dsimp [c]
        omega
      have finiteCoheight (A : Scheme) (d : ℕ)
          (hdim : topologicalKrullDim A = d) (x : A) :
          ∃ m : ℕ, (m : ℕ∞) = Order.coheight x := by
        have hbound : (Order.coheight x : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
          calc
            (Order.coheight x : WithBot ℕ∞) ≤ topologicalKrullDim A :=
              TauCeti.coheight_le_topologicalKrullDim x
            _ = d := hdim
        have hne : Order.coheight x ≠ ⊤ := by
          intro hx
          rw [hx] at hbound
          have hEq : (d : WithBot ℕ∞) = ⊤ :=
            le_antisymm le_top (by simpa using hbound)
          have hdne : (d : ℕ∞) ≠ ⊤ := by simp
          exact hdne (WithBot.coe_eq_top.mp hEq)
        exact WithTop.ne_top_iff_exists.mp hne
      have hheight (z : Y.left) : Order.height (i.left z) = Order.height z :=
        TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero ℂ
          i.left (by
            rw [AlgebraicGeometry.Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks]
            exact one_ne_zero)
      have hcodimPair : ∀ z : Y.left, ∃ m : ℕ,
          (m : ℕ∞) = Order.coheight z ∧
          ((m + c : ℕ) : ℕ∞) = Order.coheight (i.left z) := by
        intro z
        obtain ⟨m, hm⟩ := finiteCoheight Y.left dY hdimY z
        obtain ⟨mW, hmW⟩ := finiteCoheight W.left dW hdimW (i.left z)
        have hsumY :
            (Order.coheight z : WithBot ℕ∞) + (Order.height z : WithBot ℕ∞) =
              (dY : WithBot ℕ∞) := by
          rw [← hdimY]
          exact TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ z
        have hsumW :
            (Order.coheight (i.left z) : WithBot ℕ∞) +
              (Order.height (i.left z) : WithBot ℕ∞) = (dW : WithBot ℕ∞) := by
          rw [← hdimW]
          exact TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ
            (i.left z)
        have hheightNe : Order.height z ≠ ⊤ := by
          intro hz
          rw [hz] at hsumY
          have hEq : (dY : WithBot ℕ∞) = ⊤ := by simpa using hsumY.symm
          have hdne : (dY : ℕ∞) ≠ ⊤ := by simp
          exact hdne (WithBot.coe_eq_top.mp hEq)
        obtain ⟨l, hl⟩ := WithTop.ne_top_iff_exists.mp hheightNe
        have hsumYNat : m + l = dY := by
          have hsumInner : Order.coheight z + Order.height z = dY := by
            apply WithBot.coe_injective
            simpa only [WithBot.coe_add, ENat.WithBot.coe_eq_natCast] using hsumY
          rw [← hm, ← hl] at hsumInner
          have hsumCast : ((m + l : ℕ) : ℕ∞) = (dY : ℕ∞) := by
            calc
              ((m + l : ℕ) : ℕ∞) = (m : ℕ∞) + (l : ℕ∞) := ENat.natCast_add m l
              _ = (dY : ℕ∞) := hsumInner
          exact ENat.natCast_inj.mp hsumCast
        have hsumWNat : mW + l = dW := by
          have hsumInner : Order.coheight (i.left z) + Order.height (i.left z) = dW := by
            apply WithBot.coe_injective
            simpa only [WithBot.coe_add, ENat.WithBot.coe_eq_natCast] using hsumW
          rw [hheight z, ← hmW, ← hl] at hsumInner
          have hsumCast : ((mW + l : ℕ) : ℕ∞) = (dW : ℕ∞) := by
            calc
              ((mW + l : ℕ) : ℕ∞) = (mW : ℕ∞) + (l : ℕ∞) := ENat.natCast_add mW l
              _ = (dW : ℕ∞) := hsumInner
          exact ENat.natCast_inj.mp hsumCast
        have hmShift : m + c = mW := by omega
        refine ⟨m, hm, ?_⟩
        calc
          ((m + c : ℕ) : ℕ∞) = (mW : ℕ∞) := by exact_mod_cast hmShift
          _ = Order.coheight (i.left z) := hmW
      have hreg : i.left.IsRegularImmersion c := by
        rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion,
          Scheme.IdealSheafData.isLocallyRegular_iff]
        intro x hx
        have hxrange : x ∈ Set.range i.left := by
          rw [← SetLike.mem_coe, Scheme.Hom.support_ker,
            i.left.isClosedEmbedding.isClosed_range.closure_eq] at hx
          exact hx
        obtain ⟨z, rfl⟩ := hxrange
        obtain ⟨U, hU, hz, s, hrs, hspan⟩ :=
          smooth_closed_pair_regular_immersion W.left Y.left i.left c
            W.hom Y.hom (Over.w i) hcodimPair z
        refine ⟨⟨U, hU⟩, hz, List.ofFn s, List.length_ofFn, hrs, ?_⟩
        refine hspan.symm.trans ?_
        dsimp [Ideal.ofList]
        congr 1
        ext a
        simp [List.mem_ofFn]
      exact hreg.isFiniteLocallyFree_conormal
  let components : (X ⨿ Bl) ⨿ Z ⟶ W :=
    coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
  have hComponentsClosed : IsClosedImmersion components.left := g.fixed_closed
  letI : Mono components := Over.mono_of_mono_left components
  have over_inr {P Q : Over S} : IsClosedImmersion (coprod.inr : Q ⟶ P ⨿ Q).left :=
    Stacks.AlgebraicGeometry.left_coprod_inr P Q _ inferInstance
      (Stacks.AlgebraicGeometry.isClosedImmersion_coprod_inr _ _)
  have over_inl {P Q : Over S} : IsClosedImmersion (coprod.inl : P ⟶ P ⨿ Q).left := by
    letI : IsClosedImmersion (coprod.inr : Q ⟶ P ⨿ Q).left := over_inr
    have heq : (coprod.inl : P ⟶ P ⨿ Q) =
        (coprod.inr : P ⟶ Q ⨿ P) ≫ (coprod.braiding Q P).hom := by
      rw [coprod.braiding_hom, coprod.inr_desc]
    rw [heq, Over.comp_left]
    exact inferInstance
  have hinf :
      (coprod.inl : X ⟶ X ⨿ Bl) ≫ (coprod.inl : X ⨿ Bl ⟶ (X ⨿ Bl) ⨿ Z) ≫
        components = g.infinityComponent := by
    simp [components]
  have hspecial :
      (coprod.inr : Bl ⟶ X ⨿ Bl) ≫ (coprod.inl : X ⨿ Bl ⟶ (X ⨿ Bl) ⨿ Z) ≫
        components = g.special := by
    simp [components]
  have hcenter :
      (coprod.inr : Z ⟶ (X ⨿ Bl) ⨿ Z) ≫ components = g.centerComponent := by
    simp [components]
  letI : IsClosedImmersion components.left := hComponentsClosed
  letI : IsClosedImmersion (coprod.inl : X ⟶ X ⨿ Bl).left := over_inl
  letI : IsClosedImmersion (coprod.inr : Bl ⟶ X ⨿ Bl).left := over_inr
  letI : IsClosedImmersion (coprod.inl : X ⨿ Bl ⟶ (X ⨿ Bl) ⨿ Z).left := over_inl
  letI : IsClosedImmersion (coprod.inr : Z ⟶ (X ⨿ Bl) ⨿ Z).left := over_inr
  have hinfClosed : IsClosedImmersion g.infinityComponent.left := by
    rw [← hinf]
    simp only [Over.comp_left]
    infer_instance
  have hspecialClosed : IsClosedImmersion g.special.left := by
    rw [← hspecial]
    simp only [Over.comp_left]
    infer_instance
  have hcenterClosed : IsClosedImmersion g.centerComponent.left := by
    rw [← hcenter, Over.comp_left]
    infer_instance
  have hinfFixed : g.infinityComponent ∈
      (fixedPointFunctor T W).obj (Opposite.op X) := by
    exact (g.fixed_universal X g.infinityComponent).mpr
      ⟨(coprod.inl : X ⟶ X ⨿ Bl) ≫ (coprod.inl : X ⨿ Bl ⟶ (X ⨿ Bl) ⨿ Z), hinf,
        fun f hf => (cancel_mono components).mp (hf.trans hinf.symm)⟩
  have hspecialFixed : g.special ∈
      (fixedPointFunctor T W).obj (Opposite.op Bl) := by
    exact (g.fixed_universal Bl g.special).mpr
      ⟨(coprod.inr : Bl ⟶ X ⨿ Bl) ≫ (coprod.inl : X ⨿ Bl ⟶ (X ⨿ Bl) ⨿ Z),
        hspecial, fun f hf => (cancel_mono components).mp (hf.trans hspecial.symm)⟩
  have hcenterFixed : g.centerComponent ∈
      (fixedPointFunctor T W).obj (Opposite.op Z) := by
    exact (g.fixed_universal Z g.centerComponent).mpr
      ⟨(coprod.inr : Z ⟶ (X ⨿ Bl) ⨿ Z), hcenter,
        fun f hf => (cancel_mono components).mp (hf.trans hcenter.symm)⟩
  refine ⟨?_, ?_, ?_⟩
  · letI : ModObj T X := ModObj.trivialAction T X
    refine ⟨hinfClosed, ⟨hinfFixed.symm⟩, ?_⟩
    letI : IsClosedImmersion g.infinityComponent.left := hinfClosed
    exact pairConormal X W g.infinityComponent (Or.inr inferInstance) (n + 1)
  · letI : ModObj T Z := ModObj.trivialAction T Z
    refine ⟨hcenterClosed, ⟨hcenterFixed.symm⟩, ?_⟩
    letI : IsClosedImmersion g.centerComponent.left := hcenterClosed
    exact pairConormal Z W g.centerComponent (Or.inr inferInstance) (n + 1)
  · letI : ModObj T Bl := ModObj.trivialAction T Bl
    refine ⟨hspecialClosed, ⟨hspecialFixed.symm⟩, ?_⟩
    letI : IsClosedImmersion g.special.left := hspecialClosed
    exact pairConormal Bl W g.special hBlEmptyOr (n + 1)

end HodgeAtoms
