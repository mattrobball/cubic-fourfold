module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fppf_cover_of_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
public import Mathlib.Basic.Complex.Basic

import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.frame_extension
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.integral_frame_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces

local notation "mapT" => Pseudofunctor.CoGrothendieck.map

set_option backward.isDefEq.respectTransparency false in
/-- Spread the chosen generic vector to one integral étale chart. -/
theorem spread_chart_frame
    (Y Q : StackOver (Spec (CommRingCat.of ℂ))) (k : StackInGroupoids.Hom Y.X Q.X)
    (V : IntegralClosedSubstack Y)
    (B : Set (dmFiniteTypeProperStacks.points V.W.toStack))
    (hB : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) B)
    (hd : @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) B)
    (T_B : ClosedSubstack V.W.toStack)
    (hTB : ∀ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
      T_B.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∉ B)
    (M : ℤ → StackFiniteLocallyFreeModule Q.X)
    (hM : ∀ a (x : Q.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((M a).pullback x).rank t = 1)
    (hv :
    let U := T_B.openComplement (V.W.toStackOver Y)
    let j := (U.2.left.vcomp (V.W.inclusionOver Y).left).vcomp k
    ∀ (K : Type) [Field K] (x : U.1.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      let y := (Pseudofunctor.CoGrothendieck.map j).obj ⟨Spec (CommRingCat.of K), x⟩
      ∃ (a : ℤ) (s : (M a).carrier.val.obj (op y)), s ≠ 0 ∧
        ∀ (F : Type) [Field F] (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
          let w : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
          ∀ f g : w ⟶ y, (M a).carrier.val.map f.op s = (M a).carrier.val.map g.op s) :
    ∃ (a : ℤ) (U : Scheme.{0}) (_ : IsIntegral U)
      (u : StackInGroupoids.Hom (schemeStack U) V.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) u ∧
      let L := M a
    let j := (u.vcomp (V.W.inclusionOver Y).left).vcomp k
    let y := (Pseudofunctor.CoGrothendieck.map j).obj ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩
    ∃ s : L.carrier.val.obj (op y),
    (    ∀ (F : Type) [Field F] (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
      let w : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
      ∀ f : w ⟶ y, L.carrier.val.map f.op s ≠ 0) ∧
    (    ∀ (F : Type) [Field F] (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
      let w : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
      ∀ f g : w ⟶ y, IsDominant f.base → IsDominant g.base →
        L.carrier.val.map f.op s = L.carrier.val.map g.op s) := by
  obtain ⟨X,hX,u,hu⟩ := exists_integral_frame_chart Y V
  let K := X.functionField
  let γ : Spec K ⟶ X := X.fromSpecStalk (genericPoint X)
  let i := (V.W.inclusionOver Y).left
  let j := (u.vcomp i).vcomp k
  let x := (u.app ⟨op X⟩).toFunctor.obj ⟨⟨𝟙 X⟩⟩
  let x' := (V.W.toStack.toSchPseudofunctor.map γ.op.toLoc).toFunctor.obj x
  have hx := generic_frame_mem B hB hd T_B hTB u hu (K := K) γ
    (show IsDominant (X.fromSpecStalk (genericPoint X)) by infer_instance)
  let y := (mapT j).obj ⟨X,⟨⟨𝟙 X⟩⟩⟩
  let y' := (mapT (i.vcomp k)).obj ⟨Spec K,x'⟩
  let g : y' ⟶ y := (mapT (i.vcomp k)).map
    (show (⟨Spec K,x'⟩ : V.W.toStack.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨X,x⟩ from ⟨γ,𝟙 _⟩)
  obtain ⟨a,s,hs,he⟩ := hv K ⟨x',hx⟩
  obtain ⟨W,hw,h⟩ := stackLine_extend_generic_frame (M a) (X := X) y.fiber (hM a)
    y'.fiber g rfl s hs
  let w := ofPresheafHom (yoneda.map W.ι)
  have hw' : IsRepresentableWith (HoldsViaSome @Etale) w :=
    (isEtaleSpaceHom_iff (AlgSpace.ofScheme.map W.ι)).1
      ((schemeYoneda_morphism_isEtale_iff X W.toScheme W.ι).1 inferInstance)
  have : Nonempty W.toScheme := ⟨⟨_,hw⟩⟩
  refine ⟨a,W.toScheme,inferInstance,w.vcomp u,compositionRepresentableEtale w u hw' hu,?_⟩
  intro L j' z
  obtain ⟨p,hp⟩ := exists_schemeStack_arrow (𝟙 _ ≫ W.ι) (𝟙 X) W.ι (by simp)
  let q : z ⟶ y := (mapT j).map p
  obtain ⟨b,δ,hδ,hb,hn⟩ := h z.fiber q hp
  refine ⟨b,hn,?_⟩
  intro F _ v Z f f' hf hf'
  have fac (r : Z ⟶ z) (hr : IsDominant r.base) :
      ∃ l : Z ⟶ y', L.carrier.val.map r.op b = L.carrier.val.map l.op s := by
    obtain ⟨m,hm⟩ := generic_frame_dominant_factor W hw (K := F) r.base hr
    obtain ⟨l,_,el⟩ := StackBigFlatSite.factor_over _ Q.X.isGroupoid r δ m (by rw [hδ,hm])
    refine ⟨l,?_⟩
    have H := specSectionScalar_map_comp L l δ b
    rw [el] at H
    exact H.symm.trans (congrArg (fun t => L.carrier.val.map l.op t) hb)
  obtain ⟨l,hl⟩ := fac f hf
  obtain ⟨r,hr⟩ := fac f' hf'
  exact (hl.trans (he F v l r)).trans hr.symm

end HodgeAtoms.Stack
