module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_dimensions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.triple_match
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_match
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
/-! # Stable maps to a projective space with two nodes -/

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
/-- The value at the mark `i` of the stable map `f` at the object `q` over `T`. -/
local notation "val(" f "," Y "," n "," β "," i "," T "," q ")" =>
  pt (yoneda.obj (schemePower (SmoothProjectiveComplexVariety.over Y) n).left)
    (((evaluationProductMorphism Y n β).left.app ⟨op T⟩).toFunctor.obj
      (((Over.Hom.left f).app ⟨op T⟩).toFunctor.obj q)) ≫
    WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i
set_option quotPrecheck false in
/-- The value at the mark `i` of the stable map object `w` over `T`. -/
local notation "evat(" Y "," n "," β "," i "," T "," w ")" =>
  pt (yoneda.obj (schemePower (SmoothProjectiveComplexVariety.over Y) n).left)
    (((evaluationProductMorphism Y n β).left.app ⟨op T⟩).toFunctor.obj w) ≫
    WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i

theorem trrCutDimension (A : SmoothProjectiveComplexVariety)
    {n₁ n₂ k : ℕ} {i : Fin n₁} {j : Fin n₂} (e : OneNodeMarks i j ≃ Fin k)
    {a b d : H₂(A)} (h : a + b = d) :
    gwVirtualDimension A n₁ a + gwVirtualDimension A n₂ b - TopologicalSpace.dim A.over.left =
      gwVirtualDimension A k d - 1 := by
  subst d
  have card {n : ℕ} (p : Fin n) : Fintype.card {t // t ≠ p} = n - 1 := by
    simp
  have hc := Fintype.card_congr e
  change Fintype.card ({t // t ≠ i} ⊕ {t // t ≠ j}) = Fintype.card (Fin k) at hc
  rw [Fintype.card_sum, card, card, Fintype.card_fin] at hc
  let r := TopologicalSpace.dim A.over.left
  rw [gwVirtualDimension_eq A r, gwVirtualDimension_eq A r, gwVirtualDimension_eq A r, map_add]
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- **A triple cut stack.** Pairs of three stable maps matched at two nodes, with the proper gluing
map to the stable maps of the total class, smooth of dimension the virtual dimension minus two. -/
theorem tripleCut_exists (A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hP : Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m + 1)) S₀)))
    {δa δm δo δ2 d : H₂(A)} (hδa : δa + δ2 = d) (hδm : δm + δo = δ2)
    {na nm no N n2 : ℕ} (pa : Fin na) (pm : Fin nm) (qm : Fin nm) (qo : Fin no) (hpm : pm ≠ qm)
    (e2 : OneNodeMarks qm qo ≃ Fin n2) (p2mark : Fin n2) (hp2 : e2 (Sum.inl ⟨pm, hpm⟩) = p2mark)
    (ef : OneNodeMarks pa p2mark ≃ Fin N) :
    ∃ (Q : StackOver S₀) (hQ : IsSeparatedDMFiniteType Q) (p : StackOver.Hom Q M(A,N,d))
      (hp : IsProperMorphismDMStacks hQ (stableMapDMRealization_dm A N d) p)
      (am : StackOver.Hom Q M(A,na,δa)) (mm : StackOver.Hom Q M(A,nm,δm)) (mo : StackOver.Hom Q M(A,no,δo))
      (g2 : StackOver.Hom Q M(A,n2,δ2))
      (hg2 : IsProperMorphismDMStacks hQ (stableMapDMRealization_dm A n2 δ2) g2)
      (G2 : OneNodeCutGluing A qm qo e2 mm mo g2)
      (Gf : OneNodeCutGluing A pa p2mark ef am g2 p),
      SmoothAlgebraicStackOfDimension Q (gwVirtualDimension A N d - 2) ∧
      (∀ (T : Scheme.{0}) (za : M(A,na,δa).X.toSchPseudofunctor.obj ⟨op T⟩)
        (zm : M(A,nm,δm).X.toSchPseudofunctor.obj ⟨op T⟩) (zo : M(A,no,δo).X.toSchPseudofunctor.obj ⟨op T⟩),
        evat(A,na,δa,pa,T,za) = evat(A,nm,δm,pm,T,zm) →
        evat(A,nm,δm,qm,T,zm) = evat(A,no,δo,qo,T,zo) →
        ∃ z : Q.X.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty (((am.left.app ⟨op T⟩).toFunctor.obj z) ≅ za) ∧
          Nonempty (((mm.left.app ⟨op T⟩).toFunctor.obj z) ≅ zm) ∧
          Nonempty (((mo.left.app ⟨op T⟩).toFunctor.obj z) ≅ zo)) ∧
      (∀ (K : Type) [Field K] [IsAlgClosed K] (r : Spec (.of K) ⟶ S₀)
        (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
        (hx1 : StackOver.Hom (schemeOverStack (Over.mk r)) M(A,na,δa))
        (hx2 : StackOver.Hom (schemeOverStack (Over.mk r)) M(A,nm,δm))
        (hy2 : StackOver.Hom (schemeOverStack (Over.mk r)) M(A,no,δo))
        (hy : StackOver.Hom (schemeOverStack (Over.mk r)) M(A,n2,δ2))
        (hx : StackOver.Hom (schemeOverStack (Over.mk r)) M(A,N,d))
        (G2' : OneNodeCutGluing A qm qo e2 hx2 hy2 hy)
        (G1' : OneNodeCutGluing A pa p2mark ef hx1 hy hx)
        (ea : Nonempty (((am.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj z) ≅
          ((hx1.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨𝟙 (Spec (.of K))⟩⟩)))
        (em : Nonempty (((mm.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj z) ≅
          ((hx2.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨𝟙 (Spec (.of K))⟩⟩)))
        (eo : Nonempty (((mo.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj z) ≅
          ((hy2.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨𝟙 (Spec (.of K))⟩⟩))),
        Nonempty (((p.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj z) ≅
          ((hx.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨𝟙 (Spec (.of K))⟩⟩))) := by
  have hM := stableMapDMRealization_dm A nm δm
  have sm : SmoothAlgebraicStackOfDimension M(A,nm,δm) (gwVirtualDimension A nm δm) := by
    have h := qrrFlowGRRProjectiveAmbient_smooth A m hP nm δm
    exact ⟨hM.1.isAlgebraicStack, h, qrrExpectedDimension A m hP nm δm h⟩
  obtain ⟨x, hx⟩ := trrEvaluationHom A nm qm δm
  obtain ⟨y, hy⟩ := trrEvaluationHom A nm pm δm
  obtain ⟨P,hPd,u,v,hPp,hPs,cP,hPe⟩ := trrProjectiveMatch A m hP hM
    (stableMapDMRealization_properties.{0} A nm δm).2.2.2.2.2 sm x qo δo
  let w : StackOver.Hom P (schemeOverStack A.over) :=
    show P.toOver ⟶ (schemeOverStack A.over).toOver from u ≫ y
  obtain ⟨Q,hQ,t,am,hQp,hQs,cQ,hQe⟩ := trrProjectiveMatch A m hP hPd hPp hPs w pa δa
  let mm : StackOver.Hom Q M(A,nm,δm) := show Q.toOver ⟶ M(A,nm,δm).toOver from t ≫ u
  let mo : StackOver.Hom Q M(A,no,δo) := show Q.toOver ⟶ M(A,no,δo).toOver from t ≫ v
  obtain ⟨g2,hg2,⟨G2⟩⟩ := oneNode_cutMap A δm δo δ2 hδm qm qo e2 hQ hQp
    (stableMapDMRealization_dm A n2 δ2) mm mo (fun T z => by
      have he := hPe T ((t.left.app ⟨op T⟩).toFunctor.obj z)
      rw [hx] at he
      exact he)
  obtain ⟨p,hp,⟨Gf⟩⟩ := oneNode_cutMap A δa δ2 d hδa pa p2mark ef hQ hQp
    (stableMapDMRealization_dm A N d) am g2 (fun T z => by
      have he := hQe T z
      have hl := G2.eval_left ⟨pm,hpm⟩ T z
      rw [hp2] at hl
      dsimp only [w, Over.comp_left] at he
      rw [hy] at he
      exact he.symm.trans hl.symm)
  refine ⟨Q,hQ,p,hp,am,mm,mo,g2,hg2,G2,Gf,?_,?_,?_⟩
  · have hd := trrCutDimension A e2 hδm
    have hf := trrCutDimension A ef hδa
    convert hQs using 1
    omega
  · intro T za zm zo ha hm
    rw [hx] at cP
    obtain ⟨b,⟨jm⟩,⟨jo⟩⟩ := cP.exists_obj_of_iso zm zo
      (eqToIso (congrArg (fun a => (⟨⟨a⟩⟩ : (schemeStack A.over.left).toSchPseudofunctor.obj ⟨op T⟩)) hm))
    have hv := eq_of_hom_schemeFibre (T := A.over.left)
      ((y.left.app ⟨op T⟩).toFunctor.map jm.hom)
    have hw : (w.left.app ⟨op T⟩).toFunctor.obj b =
        (⟨⟨evat(A,na,δa,pa,T,za)⟩⟩ : (schemeStack A.over.left).toSchPseudofunctor.obj ⟨op T⟩) := by
      refine hv.trans ?_
      rw [hy, ha]
      rfl
    obtain ⟨z,⟨j⟩,ja⟩ := cQ.exists_obj_of_iso b za (eqToIso hw)
    exact ⟨z,ja,⟨((u.left.app ⟨op T⟩).toFunctor.mapIso j) ≪≫ jm⟩,
      ⟨((v.left.app ⟨op T⟩).toFunctor.mapIso j) ≪≫ jo⟩⟩
  · intro K _ _ r z hx1 hx2 hy2 hy' hx' G2' G1' ea em eo
    obtain ⟨j₂,-⟩ := G2.exists_hom_of_pieces G2' (Spec (.of K)) z ⟨⟨𝟙 _⟩⟩ em.some.hom eo.some.hom
    obtain ⟨j,-⟩ := Gf.exists_hom_of_pieces G1' (Spec (.of K)) z ⟨⟨𝟙 _⟩⟩ ea.some.hom j₂
    have := M(A,N,d).X.isGroupoid (Spec (.of K))
    exact ⟨asIso j⟩

end HodgeAtoms
