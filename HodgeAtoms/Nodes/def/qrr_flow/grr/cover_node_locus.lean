module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.relativeSingularIdeal_eq_singularLocus
public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalRelativeDimensionOne
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import Mathlib.AlgebraicGeometry.Limits
import StacksFrontier.AlgebraicGeometry.OpensCoverHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_projective_factorization.polarization_power_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api

import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_node_points
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_node_range
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_node_ambient
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_node_sing
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_node_open
import HodgeAtoms.Nodes.«def».qrr_flow.grr.ambient_node_open
import HodgeAtoms.Nodes.«def».qrr_flow.grr.actual_chart.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_prestable
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.quasi_compact_of_stack_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.separated_of_stack_separated

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.Chow Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β
set_option quotPrecheck false in
local notation "h(" U ")" =>
  (StackOver.mk (schemeStack (Comma.left U)) (schemeStackMap (Comma.hom U)) : StackOver B₀)

local notation "Sing(" f ")" => Stacks.AlgebraicGeometry.relativeSingularIdeal f
local notation "Ω(" f ")" => Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f

/-- Pulling a closed immersion of stacks back to a scheme gives a closed subscheme, with a
Cartesian square over the closed immersion. -/
theorem qrrCoverNodePullbackScheme {Z C : StackInGroupoids.{0}} (i : StackInGroupoids.Hom Z C)
    (hi : Stack.IsClosedImmersion i) {T : Scheme.{0}}
    (t : StackInGroupoids.Hom (schemeStack T) C) :
    ∃ (U_Z : Scheme.{0}) (j : U_Z ⟶ T) (_ : AlgebraicGeometry.IsClosedImmersion j)
      (toZ : StackInGroupoids.Hom (schemeStack U_Z) Z),
      IsTwoCartesian toZ (schemeStackMap j) i t := by
  obtain ⟨R, hR⟩ := hi.2.2 T t
  let U_Z : Scheme.{0} := hR.1.pullback (𝟙 (yoneda.obj T))
  let j : U_Z ⟶ T := hR.1.snd (𝟙 (yoneda.obj T))
  let ePb : IsPullback (hR.1.fst (𝟙 (yoneda.obj T))) (yoneda.map j)
      R.toBase (𝟙 (yoneda.obj T)) := hR.1.isPullback (𝟙 (yoneda.obj T))
  have hj_ci : AlgebraicGeometry.IsClosedImmersion j := hR.2 _ _ _ ePb
  let eInv : R.space ⟶ yoneda.obj U_Z := ePb.lift (𝟙 R.space) R.toBase (by simp)
  let eIso : yoneda.obj U_Z ≅ R.space :=
    { hom := hR.1.fst (𝟙 (yoneda.obj T))
      inv := eInv
      hom_inv_id := ePb.hom_ext
        (by rw [Category.assoc, ePb.lift_fst, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, ePb.lift_snd, ePb.w, Category.comp_id, Category.id_comp])
      inv_hom_id := ePb.lift_fst _ _ _ }
  have hj_eq : yoneda.preimage (eIso.hom ≫ R.toBase) = j := by
    have hw : eIso.hom ≫ R.toBase = yoneda.map j := by
      have h := ePb.w
      rw [Category.comp_id] at h
      exact h
    rw [hw, Functor.preimage_map]
  have hcart := spaceRep_isTwoCartesian i t R eIso
  dsimp only at hcart
  rw [hj_eq] at hcart
  exact ⟨U_Z, j, hj_ci, _, hcart⟩

/-- A scheme covered by pairwise disjoint open subschemes is the coproduct of those subschemes:
the cofan of inclusions is a colimit. -/
theorem qrrCoverNodeCofanIsColimit {ι : Type} {W : Scheme.{0}} {Z : ι → Scheme.{0}}
    (f : ∀ i, Z i ⟶ W) [∀ i, AlgebraicGeometry.IsOpenImmersion (f i)]
    (hcover : ∀ w : W, ∃ i, ∃ z : Z i, f i z = w)
    (hdisj : ∀ i j, i ≠ j → ∀ a : Z i, ∀ b : Z j, f i a ≠ f j b) :
    Nonempty (IsColimit (Cofan.mk W f)) := by
  classical
  have hU : ∀ w : W, ∃ i, w ∈ (f i).opensRange := by
    rintro w
    obtain ⟨i, z, hz⟩ := hcover w
    exact ⟨i, z, hz⟩
  have hex : ∀ s : Cofan Z, ∃! m : W ⟶ s.pt,
      ∀ i, (f i).opensRange.ι ≫ m = (f i).isoOpensRange.inv ≫ (s.inj i : Z i ⟶ s.pt) := by
    intro s
    refine Stacks.AlgebraicGeometry.Scheme.existsUnique_hom_of_opens_cover
      (fun i => (f i).opensRange) hU _ ?_
    intro i j
    by_cases hij : i = j
    · subst hij
      rfl
    · have : IsEmpty (((f i).opensRange ⊓ (f j).opensRange).toScheme) :=
        ⟨fun x => by
          obtain ⟨a, ha⟩ := x.2.1
          obtain ⟨b, hb⟩ := x.2.2
          exact hdisj i j hij a b (ha.trans hb.symm)⟩
      exact (AlgebraicGeometry.isInitialOfIsEmpty).hom_ext _ _
  choose m hm using hex
  refine ⟨Cofan.IsColimit.mk (Cofan.mk W f) m (fun s i => ?_) (fun s m' hm' => ?_)⟩
  · calc (Cofan.mk W f).inj i ≫ m s = f i ≫ m s := rfl
      _ = (f i).isoOpensRange.hom ≫ (f i).opensRange.ι ≫ m s := by
          simp only [← Category.assoc,
            AlgebraicGeometry.Scheme.Hom.isoOpensRange_hom_ι]
      _ = (f i).isoOpensRange.hom ≫ ((f i).isoOpensRange.inv ≫ s.inj i) := by
          rw [hm s |>.1 i]
      _ = s.inj i := by
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  · apply (hm s).2
    intro i
    have h2 : f i ≫ m' = s.inj i := hm' i
    calc (f i).opensRange.ι ≫ m' = (f i).isoOpensRange.inv ≫ (f i ≫ m') := by
          simp only [← Category.assoc,
            AlgebraicGeometry.Scheme.Hom.isoOpensRange_inv_comp]
      _ = (f i).isoOpensRange.inv ≫ s.inj i := by rw [h2]

/-- The scheme of nodes of the ambient curve of a cover is the disjoint union of the pullbacks of
the nodes of the splitting types. -/
theorem qrrFlowGRRCover_nodes {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
    {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)}
    (c : QrrFlowGRRCover F A j n β stable δ) (S : Finset (H₂(A) × H₂(A)))
    (hS : ∀ x, x ∈ S ↔ x.1 + x.2 = δ ∧
      (∃ c, x.1 ∈ representedStableMapHomologyClasses A.over c) ∧
      (∃ c, x.2 ∈ representedStableMapHomologyClasses A.over c))
    (D : ∀ (I : Finset (Fin n)) (x : H₂(A) × H₂(A)), x.1 + x.2 = δ →
      (x.1 ≠ 0 ∨ 3 ≤ I.card + 1) → (x.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2) →
        QrrFlowGRRNodeDatum F A j n β stable I x.1 x.2) :
    ∃ (Z : {x : Finset (Fin n) × (H₂(A) × H₂(A)) // x.2 ∈ S ∧ x.2.1 + x.2.2 = δ ∧
          (x.2.1 ≠ 0 ∨ 3 ≤ x.1.card + 1) ∧ (x.2.2 ≠ 0 ∨ 3 ≤ x.1ᶜ.card + 2)} → Scheme.{0})
      (ι : ∀ x, Z x ⟶ Sing(c.ambientProj.left).subscheme),
      Nonempty (IsColimit (Cofan.mk Sing(c.ambientProj.left).subscheme ι)) ∧
      ∀ x, ∃ u : (schemeStack (Z x)).toSchPseudofunctor ⟶
          (D x.1.1 x.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).U.X.toSchPseudofunctor,
        IsTwoCartesian u (schemeStackMap (ι x ≫ Sing(c.ambientProj.left).subschemeι))
          (D x.1.1 x.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).node.left
          (cast (by rw [x.2.2.1]) c.ambientMap :
            StackOver.Hom h(c.ambientCurve) M(A,n+2,x.1.2.1+x.1.2.2)).left := by
  classical
  by_cases hs : δ ≠ 0 ∨ 3 ≤ n + 1
  · let T := {x : Finset (Fin n) × (H₂(A) × H₂(A)) // x.2 ∈ S ∧ x.2.1 + x.2.2 = δ ∧
          (x.2.1 ≠ 0 ∨ 3 ≤ x.1.card + 1) ∧ (x.2.2 ≠ 0 ∨ 3 ≤ x.1ᶜ.card + 2)}
    let J := Sing(c.ambientProj.left)
    have : QuasiCompact c.ambientBase.hom :=
      schemeStack_quasiCompact_of_isFiniteTypeStack _ c.hambientBase.2.2
    have : AlgebraicGeometry.IsSeparated c.ambientBase.hom :=
      schemeStack_isSeparated_of_isSeparatedStack _ c.hambientBase.2.1
    let π := (actualStabilizationStableRange A (n+1) δ hs).2.val.2.1
    let a : NodalSchemeChart π.left :=
      ⟨c.ambientBase.left, QuasiCompact.compactSpace_of_compactSpace c.ambientBase.hom,
        quasiSeparatedSpace_of_quasiSeparated c.ambientBase.hom, c.ambientCurve.left,
        c.ambientChart.left, c.ambientMap.left, c.ambientProj.left,
        qrrFlowGRRCover_ambientPrestable c hs,
        TwoCartesianSquareAt.mk (c.ambientSquare hs).choose (c.ambientSquare hs).choose_spec.1
          (c.ambientSquare hs).choose_spec.2.1 (c.ambientSquare hs).choose_spec.2.2⟩
    obtain ⟨B⟩ := qrrCoverNodeAmbient A n δ hs
    let i := (StackOver.twoFibreProductFst B.toTotal B.inc).left
    have hi := isClosedImmersion_twoFibreProductFst B.inc B.toTotal
      (((isStackRegularClosedImmersionOfCodimension_iff 2 _).1 B.regular).1)
    obtain ⟨V, f, hf, q, sq⟩ := qrrClosedSchemeChart i hi c.ambientMap.left
    have hJ : f.ker = J := qrrCoverNodeSing B a f q sq
    have piece : ∀ (I : Finset (Fin n)) (d₁ d₂ : H₂(A)) (e : d₁+d₂ = δ)
        (L : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂),
        ∃ (W : Scheme.{0}) (k : W ⟶ J.subscheme) (_ : AlgebraicGeometry.IsOpenImmersion k)
          (r : StackInGroupoids.Hom (schemeStack W) L.U.X),
          IsTwoCartesian r (schemeStackMap (k ≫ J.subschemeι)) L.node.left
            (cast (by rw [e]) c.ambientMap :
              StackOver.Hom h(c.ambientCurve) M(A,n+2,d₁+d₂)).left := by
      intro I d₁ d₂ e L
      subst δ
      obtain ⟨flat, pure, -⟩ := qrrActualChart A (n+1) (d₁+d₂) hs
      obtain ⟨σ, ⟨hσ⟩, ho⟩ := qrrAmbientNodeOpen L hs flat pure B
      exact qrrCoverNodeOpen i c.ambientMap.left f q sq J hJ σ.left ho L.node.left hσ
    choose Z k hk u hu using fun x : T => piece x.1.1 x.1.2.1 x.1.2.2 x.2.2.1
      (D x.1.1 x.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    let pt := fun w : J.subscheme => StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack c.ambientCurve.left).toSchPseudofunctor)
      (J.subschemeι w)
    let R : J.subscheme → StackPoints M(A,n+2,δ).X := fun w => stackPointsMap c.ambientMap.left (pt w)
    have align : ∀ (d : H₂(A)) (e : d = δ) (w : J.subscheme),
        (cast (by rw [e]) (R w) : StackPoints M(A,n+2,d).X) =
          stackPointsMap (cast (by rw [e]) c.ambientMap :
            StackOver.Hom h(c.ambientCurve) M(A,n+2,d)).left (pt w) := by
      intro d e w
      subst d
      rfl
    have test : ∀ (x : T) (w : J.subscheme),
        (cast (by rw [x.2.2.1]) (R w) : StackPoints M(A,n+2,x.1.2.1+x.1.2.2).X) ∈
          Set.range (stackPointsMap (D x.1.1 x.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).node.left) ↔
        w ∈ Set.range (k x) := by
      intro x w
      rw [align _ x.2.2.1 w]
      refine (qrrCoverNodeRange (hu x) (J.subschemeι w)).trans ?_
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨z, J.subschemeι.isClosedEmbedding.injective hz⟩
      · rintro ⟨z, rfl⟩
        exact ⟨z, rfl⟩
    refine ⟨Z, k, qrrCoverNodeCofanIsColimit k ?_ ?_, fun x => ⟨u x, hu x⟩⟩
    · intro w
      have hr : R w ∈ Set.range (stackPointsMap i) := by
        apply (qrrCoverNodeRange sq (J.subschemeι w)).mpr
        have hl : f.ker ≤ J.subschemeι.ker := by rw [hJ, J.ker_subschemeι]
        exact ⟨AlgebraicGeometry.IsClosedImmersion.lift f J.subschemeι hl w,
          congrArg (fun g : J.subscheme ⟶ c.ambientCurve.left => g w)
            (AlgebraicGeometry.IsClosedImmersion.lift_fac f J.subschemeι hl)⟩
      obtain ⟨x, hx⟩ := qrrCoverNodeExists c S hS D hs (R w) B hr
      exact ⟨x, (test x w).mp hx⟩
    · intro x y hxy b d he
      exact hxy (qrrCoverNodeUnique c S hS D hs (R (k x b)) x y
        ((test x _).mpr ⟨b, rfl⟩) ((test y _).mpr ⟨d, he.symm⟩))
  have key : ∀ x : {x : Finset (Fin n) × (H₂(A) × H₂(A)) // x.2 ∈ S ∧ x.2.1 + x.2.2 = δ ∧
          (x.2.1 ≠ 0 ∨ 3 ≤ x.1.card + 1) ∧ (x.2.2 ≠ 0 ∨ 3 ≤ x.1ᶜ.card + 2)},
      ∃ (Zx : Scheme.{0}) (jx : Zx ⟶ c.ambientCurve.left)
      (_ : AlgebraicGeometry.IsClosedImmersion jx)
      (ux : StackInGroupoids.Hom (schemeStack Zx)
        (D x.1.1 x.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).U.X),
      IsTwoCartesian ux (schemeStackMap jx)
        (D x.1.1 x.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).node.left
        (cast (by rw [x.2.2.1]) c.ambientMap :
          StackOver.Hom h(c.ambientCurve) M(A,n+2,x.1.2.1+x.1.2.2)).left := by
    intro x
    exact qrrCoverNodePullbackScheme (T := c.ambientCurve.left)
      (D x.1.1 x.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).node.left
      (((isStackRegularClosedImmersionOfCodimension_iff 2 _).1
        (D x.1.1 x.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).regular).1)
      (t := (cast (by rw [x.2.2.1]) c.ambientMap :
        StackOver.Hom h(c.ambientCurve) M(A,n+2,x.1.2.1+x.1.2.2)).left)
  choose Z j hj u hsq using key
  have hempty : ¬(δ ≠ 0 ∨ 3 ≤ n + 1) → IsEmpty ↥c.ambientCurve.left := by
    intro hs
    push Not at hs
    obtain ⟨hδ, hn⟩ := hs
    subst hδ
    by_cases hne : Nonempty ↥c.ambientBase.left
    · exfalso
      obtain ⟨H, hH⟩ := HodgeAtoms.exists_isVeryAmple_smoothProjectiveComplexVariety A
      obtain ⟨N, j, hj, -⟩ :=
        HodgeAtoms.isVeryAmple_exists_closedImmersion_standardProjectiveO1 A H hH
      have : AlgebraicGeometry.IsClosedImmersion j.left := hj
      have hempty := (HilbertGraph.homologicalDegreeComponent_emptyCase.{0} A (n + 1) 0
        (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} A (n + 1) 0)
        (HilbertGraph.homologicalDegreeComponent_isStack.{0} A (n + 1) 0) N j
        (by dsimp only; simp; omega)).1
      have hobj := (c.ambientChart.left.app ⟨op c.ambientBase.left⟩).toFunctor.obj
        ⟨⟨𝟙 c.ambientBase.left⟩⟩
      obtain ⟨⟨U, x⟩, hx⟩ := hobj
      have hx' : U.left = c.ambientBase.left := hx
      exact (hempty U (by rw [hx']; exact hne)).false x
    · have : IsEmpty ↥c.ambientBase.left := ⟨fun x => hne ⟨x⟩⟩
      exact ⟨fun x => IsEmpty.false (c.ambientProj.left x)⟩
  have hfact : ∀ x, ∃ ix : Z x ⟶ Sing(c.ambientProj.left).subscheme,
      ix ≫ Sing(c.ambientProj.left).subschemeι = j x := by
    intro x
    have := hempty hs
    have : IsEmpty ↥(Z x) := ⟨fun z => IsEmpty.false (j x z)⟩
    exact ⟨AlgebraicGeometry.isInitialOfIsEmpty.to _,
      (AlgebraicGeometry.isInitialOfIsEmpty).hom_ext _ _⟩
  choose ι hι using hfact
  have hcol : Nonempty (IsColimit (Cofan.mk Sing(c.ambientProj.left).subscheme ι)) := by
    have := hempty hs
    have hZEmpty : ∀ x, IsEmpty ↥(Z x) := fun x => ⟨fun z => IsEmpty.false (j x z)⟩
    have : ∀ x, IsEmpty ↥(Z x) := hZEmpty
    have : IsEmpty ↥Sing(c.ambientProj.left).subscheme :=
      ⟨fun w => IsEmpty.false (Sing(c.ambientProj.left).subschemeι w)⟩
    have : ∀ x, AlgebraicGeometry.IsOpenImmersion (ι x) := by
      intro x
      have := hZEmpty x
      infer_instance
    refine qrrCoverNodeCofanIsColimit ι (fun w => (IsEmpty.false w).elim) ?_
    intro i j _ a b _
    exact IsEmpty.false (ι i a)
  exact ⟨Z, ι, hcol, fun x => ⟨u x, by rw [hι x]; exact hsq x⟩⟩

end HodgeAtoms
