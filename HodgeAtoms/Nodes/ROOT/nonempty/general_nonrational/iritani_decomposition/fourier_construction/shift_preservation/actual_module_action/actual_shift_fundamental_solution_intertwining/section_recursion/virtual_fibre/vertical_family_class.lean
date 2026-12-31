module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.etale_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical_ordinary
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.exists
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_family_obstruction
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_product_charts
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_ranked_data
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.base_change
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.separated_finite_type_over_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_base_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_square.of_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.trace_charts

public section

open Opposite CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
  smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- A class which becomes a member of a family of classes after a change of the index is already the member
of the family with the old index. -/
theorem eq_of_rationalChowReindex_eq {X : StackInGroupoids.{0}} (f : ∀ j : ℤ, rationalChowGroup X j)
    {m n : ℤ} (h : m = n) (x : rationalChowGroup X m) (hx : rationalChowReindex h x = f n) :
    x = f m := by
  subst h
  exact (rationalChowReindex_rfl x).symm.trans hx

/-- For a family which is a product étale locally on the smooth base `B`, the stable maps contracted in `B`
have an obstruction theory relative to the curves over `B`, with resolution of constant ranks; its
virtual class is the ordinary virtual class, in the virtual dimension. -/
theorem verticalFamilyClass
    {B : Scheme.{0}} (b₀ : B ⟶ SC) [Smooth b₀] [IsProjective b₀] (s d : ℕ)
    [SmoothOfRelativeDimension s b₀]
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack B, schemeStackMap b₀⟩ (s : ℤ))
    (Yb : Over B) [IsIntegral Yb.left] [Smooth Yb.hom] [IsProjective (Yb.hom ≫ b₀)]
    [SmoothOfRelativeDimension d (Yb.hom ≫ b₀)] (hloc : IsEtaleLocallyProduct Yb.hom b₀) :
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Yb.left
        structureMap := Yb.hom ≫ b₀
        smooth := SmoothOfRelativeDimension.smooth d _ }
    letI hs : Smooth V.structureMap := V.smooth
    ∀ (n : ℕ) (m : Fin n) (β : IntegralSingularHomology 2 (ComplexPoint V.over)),
      let M := stableMapDMRealization V n β
      let D := degreeStableMapProperty V n β
      letI hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n β
      let Q := stableMapObjectProperty V.structureMap n
      ∀ (hM : IsSeparatedDMFiniteType M) (bm : StackInGroupoids.Hom M.X (schemeStack B))
        (_ : bm.vcomp (schemeStackMap b₀) = M.toBase)
        (Φ : M.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Yb.hom n))
        (_ : Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Yb.hom n)) ≅ bm))
        (_ : Nonempty ((show M.X.toSchPseudofunctor ⟶ _ from sliceExtensionMap D.ι) ≅
          (Φ ≫ (verticalStableMapComparison Yb.hom b₀ n m).choose) ≫ sliceExtensionMap Q.ι))
        (_ : ∀ T : Scheme.{0}, ((Φ.app ⟨op T⟩).toFunctor).Faithful)
        (pcur : stableMapSlicePseudofunctor Yb.hom n ⟶ prestableCurveStack n B)
        (mp : liftStrongTrans.{1} pcur ≫ markedCurveStackLiftToFamilies n B ≅
          forgetfulMorphism Yb.hom n)
        (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
        (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
        (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
        (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B)),
      let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
      let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
      let pp : St[M.X] ⟶ St[BB.X] := Φ ≫ sliceExtensionMap pcur
      let qq : St[CC.X] ⟶ St[BB.X] :=
        sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
      let C := StackOver.mk BB.X (BB.toBase.vcomp (schemeStackMap b₀))
      ∃ (D : StableMapRelativePOTData (U := twoFibreProductStack pp qq) Yb.hom ((n : ℤ) - 3 + s)
            (⟨M.X, bm⟩ : StackOver B) pp qq (TauCeti.Stack.twoFiberProduct.fst pp qq)
            (TauCeti.Stack.twoFiberProduct.snd pp qq) (twoFibreProductComm pp qq)
            (fun _ F => IsMixedStableMapTargetMap Yb n Φ pcur mp F))
        (hC : SmoothAlgebraicStackOfDimension C ((n : ℤ) - 3 + s))
        (hG : pp.vcomp C.toBase = M.toBase) (r₁ r₀ : ℕ)
        (J : BehrendFantechiConeWitness (B := C) (E := D.pot) hM hC (Over.homMk pp hG) r₁ r₀),
        D.b = BB.toBase ∧ bm = pp.vcomp BB.toBase ∧ D.pot.HasRanks r₁ r₀ ∧
        let v := (n : ℤ) - 3 + s + r₀ - r₁
        v = gwVirtualDimension V n β ∧
        behrendFantechiVirtualClass (B := C) hM hC (Over.homMk pp hG) D.pot J =
          virtualFundamentalClass V n β v := by
  intro V n m β M D Q hM bm wb Φ hb hv hfa pc mp bg bs cg cs BB CC pp qq C
  have hs : Smooth V.structureMap := V.smooth
  let r : St[twoFibreProductStack pp qq] ⟶ St[M.X] := TauCeti.Stack.twoFiberProduct.fst pp qq
  let ρ₂ : St[twoFibreProductStack pp qq] ⟶ St[CC.X] := TauCeti.Stack.twoFiberProduct.snd pp qq
  let ec₂ := twoFibreProductComm pp qq
  have geo := stableMapFamily_square_geometry Yb n hM.1 Φ hfa pc mp bg bs cg cs
  have hU := geo.1
  have hBa := geo.2.1
  have hCa := geo.2.2.1
  have hρ := geo.2.2.2.1
  have hc := geo.2.2.2.2.1
  refine (exists_isMixedStableMapTargetMap Yb n Φ pc mp).elim fun F hF => ?_
  have o := verticalOrdinaryFamily b₀ d Yb n m β hM bm wb Φ hb hv pc mp bg bs cg cs hU hc F hF
  refine o.elim fun D' h => h.elim fun hD h => h.elim fun q h => h.elim fun π h =>
    h.elim fun hπ h => h.elim fun hcart h => h.elim fun e h => h.elim fun C₁ h =>
    h.elim fun q₁ h => h.elim fun ρ₁ h => h.elim fun ec₁ h => h.elim fun is₁ h =>
    h.elim fun D₁ h => h.elim fun hF₁ h => h.elim fun j h => h.elim fun dc h =>
    h.elim fun βc h => h.elim fun δ h => h.elim fun coh h => h.elim fun t₁ h =>
    h.elim fun t₀ h => h.elim fun J h => ?_
  have hdim := h.1
  have hcl := h.2
  subst F
  have hqq : qq ≫ BB.toBase = CC.toBase := sliceExtensionMap_comp_sliceToBase _
  have hbm : bm = pp.vcomp BB.toBase := (vcomp_sliceExtensionMap_vcomp_sliceToBase Φ pc bm hb).symm
  refine (geo.2.2.2.2.2 D₁.F hF).elim fun eF₂ => ?_
  let ev : D₁.F ≫ schemeStackMap Yb.hom ≅ r ≫ bm :=
    eF₂ ≪≫ Bicategory.whiskerLeftIso ρ₂ (eqToIso hqq.symm) ≪≫
      (Bicategory.associator ρ₂ qq BB.toBase).symm ≪≫
      Bicategory.whiskerRightIso ec₂.symm BB.toBase ≪≫
      Bicategory.associator r pp BB.toBase ≪≫ Bicategory.whiskerLeftIso r (eqToIso hbm.symm)
  have nod := twoFibreProductFst_nodal_inputs_of_slice Yb n hM Φ pc mp bg bs cg cs
  have ht := verticalMixedTrace_of_charts Yb n hM Φ pc mp bg bs cg cs hU hc
  have htr := ht.2 D₁.tr D₁.valid.2.2.2.1 D₁.system
  obtain ⟨X, L, g, l, hl, hls, z, hz⟩ := hloc.exists_product
  obtain ⟨I, T₀, t, htC, hcov, ct, dt, chart⟩ := verticalProductCharts b₀ Yb.hom g l z hz hM.1 bm
  have fam := verticalFamilyObstruction V.structureMap Yb.hom b₀ rfl M.toBase bm r ec₁ ec₂ D₁
    hBa hCa hρ CC.toBase eF₂ ev π.left j e dc βc δ coh nod.1 (isSeparatedDMFiniteType_compactSpace hM)
    nod.2.1 (isSeparatedDMFiniteType_hasQcqsDiagonal hM) nod.2.2.1 ht.1 htr T₀ t htC hcov ct dt g
    chart hπ BB.toBase D'.toBase hcart ⟨eqToIso hbm⟩
    (universalCurveSlice_isRepresentableWith_flat B n)
    (twoFibreProduct_squareComparison_isEquivalence pp qq) M.toBase
  have hm : SmoothAlgebraicStackOfDimension BB ((n : ℤ) - 3 + (s : ℤ)) :=
    prestableCurveStack_smoothAlgebraicStackOfDimension n b₀ bg bs
  have hC : SmoothAlgebraicStackOfDimension C ((n : ℤ) - 3 + s) :=
    verticalMixedGeometry b₀ BB.X BB.toBase _ hm
  have hMb : IsSeparatedDMFiniteType (⟨M.X, bm⟩ : StackOver B) :=
    isSeparatedDMFiniteType_of_comp bm b₀ M.toBase wb.symm hM
  refine fam.1.elim fun R₀ h => h.elim fun g₀ h => h.elim fun l₀ h => h.elim fun f₀ eR => ?_
  have dat := exists_stableMapRelativePOTData_of_family Yb n b₀ ((n : ℤ) - 3 + (s : ℤ))
    ⟨M.X, bm⟩ hMb Φ hb pc mp bg bs hm cg cs D₁.valid.2.2.2.1 D₁.system D₁.F hF hU hBa hCa hρ eF₂ hc
    fam.2 R₀ g₀ l₀ f₀ eR hBa.nonempty_smoothAtlas.some hCa.nonempty_smoothAtlas.some
    (schemeStackSmoothAtlas B) (fun _ _ _ => True)
    (fun _ _ _ eE _ => ⟨R₀, g₀, l₀, f₀, eR.some ≪≫ eE.some.symm, trivial⟩)
  refine dat.elim fun D₂ h => ?_
  have hb₂ := h.1
  have hF₂ := h.2.1
  let δ₂ : D₂.h ≫ schemeStackMap b₀ ≅ j ≫ D₁.h :=
    Bicategory.whiskerRightIso ((Classical.choice D₂.valid.2.1).symm ≪≫
      eqToIso (congrArg (fun a => qq ≫ a) hb₂) ≪≫ eqToIso hqq) (schemeStackMap b₀) ≪≫ δ
  have tri := verticalPOTDataTriangle V.structureMap Yb.hom b₀ rfl M.toBase bm r ec₁ ec₂ D₁ D₂ hF₂ ev
    π.left j e dc βc δ₂ coh M.toBase nod.1 (isSeparatedDMFiniteType_compactSpace hM) nod.2.1
    (isSeparatedDMFiniteType_hasQcqsDiagonal hM) nod.2.2.1 nod.2.2.2 ht.1 htr T₀ t htC hcov ct dt g
    chart
  refine tri.elim fun W h => h.elim fun hW h => h.elim fun iK h => h.elim fun k h =>
    h.elim fun u h => h.elim fun w h => iK.elim fun iK => ?_
  have hG : pp.vcomp C.toBase = M.toBase := by
    change pp.vcomp (BB.toBase.vcomp (schemeStackMap b₀)) = M.toBase
    rw [← strongTrans_vcomp_assoc, ← hbm, wb]
  have rd := verticalRankedData b₀ hM hB hC hD rfl bm (Over.homMk pp hG) q π hπ e Yb.hom D₁.pot J D₂
    W hW iK k u w h.1 h.2.1 h.2.2
  refine rd.elim fun D₃ h => h.elim fun s₁ h => h.elim fun s₀ h => h.elim fun J₃ h =>
    h.elim fun hd h => ?_
  exact ⟨D₃, hC, hG, s₁, s₀, J₃, h.1.trans hb₂, hbm, h.2.2.1, hd.trans hdim,
    eq_of_rationalChowReindex_eq (fun j => virtualFundamentalClass V n β j) hd _
      (h.2.2.2.trans hcl)⟩

end HodgeAtoms
