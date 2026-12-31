module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_data
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Topology.KrullDimension.Local
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_simultaneous_subproduct_refinement.etale_fibre_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.of_moduli_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.yoneda_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.etale_map_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.space_rep_iso_dimension
import StacksFrontier.AlgebraicGeometry.Crystalline.FrobeniusAlphaPCoverSmooth
import StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsBigFppfRepresentable
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A smooth scheme `X` over a field `k` has a natural local dimension `b` at any field-valued
point `v : Spec K ⟶ X`, and the base change `X ×_{Spec k} Spec K` has the same local dimension `b`
at the lifted `K`-point `(v, id)`. -/
theorem scheme_dim_baseChange_field_of_smooth
    {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of k)) [Smooth s]
    (v : Spec (CommRingCat.of K) ⟶ X) :
    ∃ b : ℕ,
      TauCeti.topologicalKrullDimAt X (v (IsLocalRing.closedPoint K)) = ((b : ℕ∞) : WithBot ℕ∞) ∧
      TauCeti.topologicalKrullDimAt ↥(pullback s (v ≫ s))
        ((pullback.lift v (𝟙 (Spec (CommRingCat.of K))) rfl :
          Spec (CommRingCat.of K) ⟶ pullback s (v ≫ s)) (IsLocalRing.closedPoint K)) =
        ((b : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨O, hvO, b, hb⟩ :=
    Stacks.AlgebraicGeometry.Smooth.exists_smoothOfRelativeDimension_nbhd s
      (v (IsLocalRing.closedPoint K))
  refine ⟨b, ?_, ?_⟩
  · have hO : TauCeti.topologicalKrullDimAt O ⟨v (IsLocalRing.closedPoint K), hvO⟩ =
        ((b : ℕ∞) : WithBot ℕ∞) :=
      topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_specField (O.ι ≫ s) hb _
    have hopen := Topology.IsOpenEmbedding.topologicalKrullDimAt_eq
      (Scheme.Hom.isOpenEmbedding O.ι) ⟨v (IsLocalRing.closedPoint K), hvO⟩
    exact hopen.symm.trans hO
  · let xS : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) := v ≫ s
    let OK := pullback (O.ι ≫ s) xS
    let VK := pullback s xS
    let j : OK ⟶ VK :=
      pullback.map (O.ι ≫ s) xS s xS O.ι (𝟙 _) (𝟙 _) (by simp) (by simp)
    have htop : IsPullback (pullback.fst (O.ι ≫ s) xS) j O.ι (pullback.fst s xS) := by
      refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback s xS)
      · have hj_snd : j ≫ pullback.snd s xS = pullback.snd (O.ι ≫ s) xS := by
          simp [j]
        rw [hj_snd]
        exact IsPullback.of_hasPullback (O.ι ≫ s) xS
      · simp [j]
    have : IsOpenImmersion j :=
      MorphismProperty.of_isPullback htop (inferInstance : IsOpenImmersion O.ι)
    have : SmoothOfRelativeDimension b (pullback.snd (O.ι ≫ s) xS) :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension b)
        (IsPullback.of_hasPullback (O.ι ≫ s) xS) hb
    have : Subsingleton (Spec (CommRingCat.of K)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    have hvr : Set.range v ⊆ Set.range O.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
      exact hvO
    let vO : Spec (CommRingCat.of K) ⟶ O := IsOpenImmersion.lift O.ι v hvr
    have hvO_fac : vO ≫ O.ι = v := IsOpenImmersion.lift_fac _ _ _
    let ptO : Spec (CommRingCat.of K) ⟶ OK :=
      pullback.lift vO (𝟙 _) (by rw [← Category.assoc, hvO_fac, Category.id_comp])
    have hpt_j : ptO ≫ j = pullback.lift v (𝟙 _) (Category.id_comp xS).symm := by
      have hj_fst : j ≫ pullback.fst s xS = pullback.fst (O.ι ≫ s) xS ≫ O.ι := by simp [j]
      have hj_snd : j ≫ pullback.snd s xS = pullback.snd (O.ι ≫ s) xS := by simp [j]
      apply pullback.hom_ext
      · rw [Category.assoc, hj_fst, ← Category.assoc, pullback.lift_fst, hvO_fac, pullback.lift_fst]
      · rw [Category.assoc, hj_snd, pullback.lift_snd, pullback.lift_snd]
    have hdimO : TauCeti.topologicalKrullDimAt OK (ptO (IsLocalRing.closedPoint K)) =
        ((b : ℕ∞) : WithBot ℕ∞) :=
      topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_specField
        (pullback.snd (O.ι ≫ s) xS) inferInstance _
    have hopen := Topology.IsOpenEmbedding.topologicalKrullDimAt_eq
      (Scheme.Hom.isOpenEmbedding j) (ptO (IsLocalRing.closedPoint K))
    have hpt_eq : j (ptO (IsLocalRing.closedPoint K)) =
        (pullback.lift v (𝟙 (Spec (CommRingCat.of K))) rfl :
          Spec (CommRingCat.of K) ⟶ VK) (IsLocalRing.closedPoint K) := by
      change (ptO ≫ j) (IsLocalRing.closedPoint K) = _
      rw [hpt_j]
    rw [← hpt_eq]
    exact hopen.symm.trans hdimO

set_option backward.isDefEq.respectTransparency false in
/-- If `p : W ⟶ Y` is a map of algebraic spaces with a section `d : Y ⟶ W` and an étale smooth
chart `c` of relative dimension `r` at `ξ ≫ d`, then the fibre of `p` over `ξ` has space
dimension `r` at the point coming from `ξ ≫ d`. -/
theorem hasSpaceDimensionAt_fibre_of_spaceHomDimensionChart
    {W Y : AlgSpace.{u}} (p : W ⟶ Y) (d : Y ⟶ W) (hdp : d ≫ p = 𝟙 Y)
    {K : Type u} [Field K] [IsAlgClosed K]
    (ξ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶ Y)
    {r : ℕ} (c : SpaceHomDimensionChart p (ξ ≫ d) r)
    (R : SpaceRep (HodgeAtoms.Stack.ofPresheafHom p.hom)
      (HodgeAtoms.Stack.ofPresheafHom ξ.hom))
    (pt : CategoricalPullback
      ((HodgeAtoms.Stack.ofPresheafHom p.hom).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor
      ((HodgeAtoms.Stack.ofPresheafHom ξ.hom).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor)
    (hpt_fst : pt.fst = ⟨⟨(ξ ≫ d).hom.app (op (Spec (CommRingCat.of K))) (𝟙 _)⟩⟩)
    (hpt_snd : pt.snd = ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩) :
    HasSpaceDimensionAt R.space
      (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), R.pointOf pt⟩) r := by
  classical
  -- Step 1: Identify `R.space` with the presheaf pullback `pullback p.hom ξ.hom`.
  let P := pullback p.hom ξ.hom
  have hR_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : R.space.obj b),
      Nonempty (R.objOf (R.space.map v x) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          (HodgeAtoms.Stack.ofPresheafHom p.hom)
          (HodgeAtoms.Stack.ofPresheafHom ξ.hom) v).obj (R.objOf x)) := by
    intro b b' v x
    apply (R.pointOf_eq_iff).1
    erw [R.pointOf_restrict, R.pointOf_objOf, R.pointOf_objOf]
  let π₁ : R.space ⟶ W.obj :=
    { app := fun b => TypeCat.ofHom fun x => (R.objOf x).fst.down.as
      naturality := fun b b' v => by
        apply ConcreteCategory.hom_ext
        intro x
        obtain ⟨e⟩ := hR_nat v x
        exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.fst }
  have hπ_comm : π₁ ≫ p.hom = R.toBase ≫ ξ.hom := by
    ext b x
    exact Pseudofunctor.ofPresheaf.eq_of_hom (R.objOf x).iso.hom
  let homR : R.space ⟶ P := pullback.lift π₁ R.toBase hπ_comm
  have hP_eq : ∀ (b : Scheme.{u}ᵒᵖ) (z : P.obj b),
      p.hom.app b ((pullback.fst p.hom ξ.hom).app b z) =
        ξ.hom.app b ((pullback.snd p.hom ξ.hom).app b z) := fun b z =>
    ConcreteCategory.congr_hom
      (congrArg (fun α : P ⟶ Y.obj => α.app b) (pullback.condition (f := p.hom) (g := ξ.hom))) z
  let objP (b : Scheme.{u}ᵒᵖ) (z : P.obj b) :
      CategoricalPullback
        ((HodgeAtoms.Stack.ofPresheafHom p.hom).app ⟨b⟩).toFunctor
        ((HodgeAtoms.Stack.ofPresheafHom ξ.hom).app ⟨b⟩).toFunctor :=
    ⟨⟨⟨(pullback.fst p.hom ξ.hom).app b z⟩⟩,
      ⟨⟨(pullback.snd p.hom ξ.hom).app b z⟩⟩,
      asIso (HodgeAtoms.Stack.homOfEq Y.obj (hP_eq b z))⟩
  let invR : P ⟶ R.space :=
    { app := fun b => TypeCat.ofHom fun z => R.pointOf (objP b z)
      naturality := fun b b' v => by
        apply ConcreteCategory.hom_ext
        intro z
        change R.pointOf (objP b' (P.map v z)) = R.space.map v (R.pointOf (objP b z))
        rw [← R.pointOf_restrict v (objP b z)]
        apply (R.pointOf_eq_iff).2
        have hf : (pullback.fst p.hom ξ.hom).app b' (P.map v z) =
            W.obj.map v ((pullback.fst p.hom ξ.hom).app b z) :=
          ConcreteCategory.congr_hom ((pullback.fst p.hom ξ.hom).naturality v) z
        have hs : (pullback.snd p.hom ξ.hom).app b' (P.map v z) =
            (yoneda.obj (Spec (CommRingCat.of K))).map v
              ((pullback.snd p.hom ξ.hom).app b z) :=
          ConcreteCategory.congr_hom ((pullback.snd p.hom ξ.hom).naturality v) z
        exact ⟨CategoricalPullback.mkIso
          ⟨HodgeAtoms.Stack.homOfEq W.obj hf, HodgeAtoms.Stack.homOfEq W.obj hf.symm,
            Subsingleton.elim _ _, Subsingleton.elim _ _⟩
          ⟨HodgeAtoms.Stack.homOfEq (yoneda.obj (Spec (CommRingCat.of K))) hs,
            HodgeAtoms.Stack.homOfEq (yoneda.obj (Spec (CommRingCat.of K))) hs.symm,
            Subsingleton.elim _ _, Subsingleton.elim _ _⟩
          (Subsingleton.elim _ _)⟩ }
  have hhi : homR ≫ invR = 𝟙 R.space := by
    ext b x
    change R.pointOf (objP b (homR.app b x)) = x
    nth_rw 2 [← R.pointOf_objOf x]
    apply (R.pointOf_eq_iff).2
    have hf : (pullback.fst p.hom ξ.hom).app b (homR.app b x) = (R.objOf x).fst.down.as :=
      ConcreteCategory.congr_hom
        (congrArg (fun α : R.space ⟶ W.obj => α.app b) (pullback.lift_fst π₁ R.toBase hπ_comm)) x
    have hs : (pullback.snd p.hom ξ.hom).app b (homR.app b x) = (R.objOf x).snd.down.as := by
      have h1 : (pullback.snd p.hom ξ.hom).app b (homR.app b x) = R.toBase.app b x :=
        ConcreteCategory.congr_hom
          (congrArg (fun α : R.space ⟶ yoneda.obj (Spec (CommRingCat.of K)) => α.app b)
            (pullback.lift_snd π₁ R.toBase hπ_comm)) x
      exact h1.trans (R.toBase_app b x)
    exact ⟨CategoricalPullback.mkIso
      ⟨HodgeAtoms.Stack.homOfEq W.obj hf, HodgeAtoms.Stack.homOfEq W.obj hf.symm,
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      ⟨HodgeAtoms.Stack.homOfEq (yoneda.obj (Spec (CommRingCat.of K))) hs,
        HodgeAtoms.Stack.homOfEq (yoneda.obj (Spec (CommRingCat.of K))) hs.symm,
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      (Subsingleton.elim _ _)⟩
  have hih : invR ≫ homR = 𝟙 P := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      ext b z
      change (R.objOf (R.pointOf (objP b z))).fst.down.as = (pullback.fst p.hom ξ.hom).app b z
      obtain ⟨e⟩ := R.objOf_pointOf_iso (objP b z)
      exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.fst
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      ext b z
      change R.toBase.app b (R.pointOf (objP b z)) = (pullback.snd p.hom ξ.hom).app b z
      rw [R.toBase_app]
      obtain ⟨e⟩ := R.objOf_pointOf_iso (objP b z)
      exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd
  let eR : R.space ≅ P := ⟨homR, invR, hhi, hih⟩
  have hP_space : IsAlgebraicSpace P := R.isAlgebraicSpace.of_iso eR
  -- Step 2: Build the scheme fibre `C₂ = c.source ×_{c.target} Spec K` and its map `θ : C₂ ⟶ P`.
  let y₂ : Spec (CommRingCat.of K) ⟶ c.target := c.lift ≫ c.chart
  have hy₂ : AlgSpace.ofScheme.map y₂ ≫ c.targetMap = ξ := by
    calc AlgSpace.ofScheme.map y₂ ≫ c.targetMap
        = AlgSpace.ofScheme.map c.lift ≫ (AlgSpace.ofScheme.map c.chart ≫ c.targetMap) := by
          rw [AlgSpace.ofScheme.map_comp, Category.assoc]
      _ = AlgSpace.ofScheme.map c.lift ≫ (c.sourceMap ≫ p) := by rw [c.comm]
      _ = (AlgSpace.ofScheme.map c.lift ≫ c.sourceMap) ≫ p := by rw [Category.assoc]
      _ = (ξ ≫ d) ≫ p := by rw [c.lift_comp]
      _ = ξ ≫ (d ≫ p) := by rw [Category.assoc]
      _ = ξ := by rw [hdp, Category.comp_id]
  let C₂ : Scheme.{u} := pullback c.chart y₂
  let pt₂ : Spec (CommRingCat.of K) ⟶ C₂ := pullback.lift c.lift (𝟙 _) rfl
  have : SmoothOfRelativeDimension r (pullback.snd c.chart y₂) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension r)
      (IsPullback.of_hasPullback c.chart y₂) c.smooth
  have hdimC₂ : HasSpaceDimensionAt (yoneda.obj C₂)
      (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), pt₂⟩) r :=
    hasSpaceDimensionAt_yoneda pt₂
      (topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_specField
        (pullback.snd c.chart y₂) inferInstance _)
  have hθ_comm : (yoneda.map (pullback.fst c.chart y₂) ≫ c.sourceMap.hom) ≫ p.hom =
      yoneda.map (pullback.snd c.chart y₂) ≫ ξ.hom := by
    have hc : c.sourceMap.hom ≫ p.hom = yoneda.map c.chart ≫ c.targetMap.hom :=
      congrArg (·.hom) c.comm
    have hy : yoneda.map y₂ ≫ c.targetMap.hom = ξ.hom := congrArg (·.hom) hy₂
    rw [Category.assoc, hc, ← Category.assoc, ← yoneda.map_comp, pullback.condition,
      yoneda.map_comp, Category.assoc, hy]
  let θ : yoneda.obj C₂ ⟶ P :=
    pullback.lift (yoneda.map (pullback.fst c.chart y₂) ≫ c.sourceMap.hom)
      (yoneda.map (pullback.snd c.chart y₂)) hθ_comm
  -- Step 3: Show `θ : yoneda.obj C₂ ⟶ P` is `MorphismProperty.presheaf @Etale`.
  have hsrc : MorphismProperty.presheaf @Etale c.sourceMap.hom :=
    presheafEtale_of_isEtaleSpaceHom_ofScheme c.sourceMap c.source_etale
  have htgt : MorphismProperty.presheaf @Etale c.targetMap.hom :=
    presheafEtale_of_isEtaleSpaceHom_ofScheme c.targetMap c.target_etale
  have hθ_etale : MorphismProperty.presheaf @Etale θ := by
    -- Build the diagonal `diagT : c.target ⟶ c.target ×_Y c.target` and show it is étale.
    let PT : Scheme.{u} := htgt.rep.pullback c.targetMap.hom
    let πT₁ : PT ⟶ c.target := htgt.rep.fst' c.targetMap.hom
    let πT₂ : PT ⟶ c.target := htgt.rep.snd c.targetMap.hom
    have hpbT : IsPullback (yoneda.map πT₁) (yoneda.map πT₂) c.targetMap.hom c.targetMap.hom :=
      htgt.rep.isPullback' c.targetMap.hom
    have : Etale πT₂ := htgt.property c.targetMap.hom _ _ (htgt.rep.isPullback c.targetMap.hom)
    let diagT_yon : yoneda.obj c.target ⟶ yoneda.obj PT :=
      hpbT.lift (𝟙 _) (𝟙 _) (by simp)
    let diagT : c.target ⟶ PT := yoneda.preimage diagT_yon
    have hdiagT_yon : yoneda.map diagT = diagT_yon := yoneda.map_preimage _
    have hdiagT_π₁ : diagT ≫ πT₁ = 𝟙 c.target := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, hdiagT_yon, hpbT.lift_fst, yoneda.map_id]
    have hdiagT_π₂ : diagT ≫ πT₂ = 𝟙 c.target := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, hdiagT_yon, hpbT.lift_snd, yoneda.map_id]
    have : Etale (diagT ≫ πT₂) := by rw [hdiagT_π₂]; infer_instance
    have : Etale diagT := AlgebraicGeometry.Etale.of_comp diagT πT₂
    have hpb_exists : ∀ {Z : Scheme.{u}} (z : yoneda.obj Z ⟶ P),
        ∃ (Q : Scheme.{u}) (fQ : Q ⟶ C₂) (gQ : Q ⟶ Z),
          IsPullback (yoneda.map fQ) (yoneda.map gQ) θ z ∧ Etale gQ := by
      intro Z z
      let zW : yoneda.obj Z ⟶ W.obj := z ≫ pullback.fst p.hom ξ.hom
      let zK : Z ⟶ Spec (CommRingCat.of K) := yoneda.preimage (z ≫ pullback.snd p.hom ξ.hom)
      have hzK : yoneda.map zK = z ≫ pullback.snd p.hom ξ.hom := yoneda.map_preimage _
      let Z' : Scheme.{u} := hsrc.rep.pullback zW
      let a₁ : Z' ⟶ c.source := hsrc.rep.fst' zW
      let g₁ : Z' ⟶ Z := hsrc.rep.snd zW
      have hpb1 : IsPullback (yoneda.map a₁) (yoneda.map g₁) c.sourceMap.hom zW :=
        hsrc.rep.isPullback' zW
      have : Etale g₁ := hsrc.property zW _ _ (hsrc.rep.isPullback zW)
      have hm_comm : yoneda.map (a₁ ≫ c.chart) ≫ c.targetMap.hom =
          yoneda.map (g₁ ≫ zK ≫ y₂) ≫ c.targetMap.hom := by
        have hc : c.sourceMap.hom ≫ p.hom = yoneda.map c.chart ≫ c.targetMap.hom :=
          congrArg (·.hom) c.comm
        have hy : yoneda.map y₂ ≫ c.targetMap.hom = ξ.hom := congrArg (·.hom) hy₂
        calc yoneda.map (a₁ ≫ c.chart) ≫ c.targetMap.hom
            = yoneda.map a₁ ≫ (yoneda.map c.chart ≫ c.targetMap.hom) := by
              rw [yoneda.map_comp, Category.assoc]
          _ = (yoneda.map a₁ ≫ c.sourceMap.hom) ≫ p.hom := by rw [← hc, Category.assoc]
          _ = (yoneda.map g₁ ≫ zW) ≫ p.hom := by rw [hpb1.w]
          _ = yoneda.map g₁ ≫ z ≫ (pullback.fst p.hom ξ.hom ≫ p.hom) := by
              simp only [zW, Category.assoc]
          _ = yoneda.map g₁ ≫ z ≫ (pullback.snd p.hom ξ.hom ≫ ξ.hom) := by
              rw [pullback.condition]
          _ = yoneda.map g₁ ≫ (yoneda.map zK ≫ (yoneda.map y₂ ≫ c.targetMap.hom)) := by
              rw [← Category.assoc z, ← hzK, hy]
          _ = yoneda.map (g₁ ≫ zK ≫ y₂) ≫ c.targetMap.hom := by
              simp only [yoneda.map_comp, Category.assoc]
      let m : Z' ⟶ PT := yoneda.preimage (hpbT.lift (yoneda.map (a₁ ≫ c.chart))
        (yoneda.map (g₁ ≫ zK ≫ y₂)) hm_comm)
      have hm_π₁ : m ≫ πT₁ = a₁ ≫ c.chart := by
        apply yoneda.map_injective
        rw [yoneda.map_comp, yoneda.map_preimage, hpbT.lift_fst]
      have hm_π₂ : m ≫ πT₂ = g₁ ≫ zK ≫ y₂ := by
        apply yoneda.map_injective
        rw [yoneda.map_comp, yoneda.map_preimage, hpbT.lift_snd]
      let Q' : Scheme.{u} := pullback diagT m
      let q₂ : Q' ⟶ Z' := pullback.snd diagT m
      let gQ' : Q' ⟶ Z := q₂ ≫ g₁
      have : Etale q₂ :=
        MorphismProperty.of_isPullback (P := @Etale) (IsPullback.of_hasPullback diagT m)
          inferInstance
      have : Etale gQ' := inferInstance
      have hfQ'_cond : (q₂ ≫ a₁) ≫ c.chart = (gQ' ≫ zK) ≫ y₂ := by
        calc (q₂ ≫ a₁) ≫ c.chart
            = q₂ ≫ (m ≫ πT₁) := by rw [Category.assoc, hm_π₁]
          _ = (pullback.fst diagT m ≫ diagT) ≫ πT₁ := by rw [← Category.assoc, ← pullback.condition]
          _ = pullback.fst diagT m := by rw [Category.assoc, hdiagT_π₁, Category.comp_id]
          _ = (pullback.fst diagT m ≫ diagT) ≫ πT₂ := by rw [Category.assoc, hdiagT_π₂, Category.comp_id]
          _ = q₂ ≫ (m ≫ πT₂) := by rw [pullback.condition, Category.assoc]
          _ = (gQ' ≫ zK) ≫ y₂ := by rw [hm_π₂]; simp only [gQ', Category.assoc]
      let fQ' : Q' ⟶ C₂ := pullback.lift (q₂ ≫ a₁) (gQ' ≫ zK) hfQ'_cond
      have hsq : yoneda.map fQ' ≫ θ = yoneda.map gQ' ≫ z := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ← yoneda.map_comp,
            pullback.lift_fst, yoneda.map_comp, Category.assoc, hpb1.w, ← Category.assoc,
            ← yoneda.map_comp]
          simp only [zW, gQ', Category.assoc]
        · rw [Category.assoc, pullback.lift_snd, ← yoneda.map_comp, pullback.lift_snd,
            yoneda.map_comp, Category.assoc, hzK]
      refine ⟨Q', fQ', gQ', ?_, inferInstance⟩
      refine Stacks.CategoryTheory.Presheaf.isPullback_of_forall_app hsq (fun T => ?_)
      rw [Types.isPullback_iff]
      refine ⟨congrArg (fun α => α.app T) hsq, ?_, ?_⟩
      · intro x₁ x₂ ⟨hx_f, hx_g⟩
        have hx1 : x₁ ≫ q₂ ≫ a₁ = x₂ ≫ q₂ ≫ a₁ := by
          have := congrArg (· ≫ pullback.fst c.chart y₂) hx_f
          simpa [fQ'] using this
        have hx_g' : x₁ ≫ q₂ ≫ g₁ = x₂ ≫ q₂ ≫ g₁ := hx_g
        have hxq₂ : x₁ ≫ q₂ = x₂ ≫ q₂ := by
          apply yoneda.map_injective
          refine hpb1.hom_ext ?_ ?_
          · simpa only [yoneda.map_comp, Category.assoc] using congrArg yoneda.map hx1
          · simpa only [yoneda.map_comp, Category.assoc] using congrArg yoneda.map hx_g'
        have hxfst : x₁ ≫ pullback.fst diagT m = x₂ ≫ pullback.fst diagT m := by
          have h1 : x₁ ≫ pullback.fst diagT m = (x₁ ≫ q₂) ≫ m ≫ πT₁ := by
            rw [Category.assoc, ← pullback.condition_assoc, hdiagT_π₁, Category.comp_id]
          have h2 : x₂ ≫ pullback.fst diagT m = (x₂ ≫ q₂) ≫ m ≫ πT₁ := by
            rw [Category.assoc, ← pullback.condition_assoc, hdiagT_π₁, Category.comp_id]
          rw [h1, h2, hxq₂]
        exact pullback.hom_ext hxfst hxq₂
      · intro u v huv
        have huvW : yoneda.map (u ≫ pullback.fst c.chart y₂) ≫ c.sourceMap.hom =
            yoneda.map v ≫ zW := by
          have h1 := congrArg (fun α : P.obj T => (pullback.fst p.hom ξ.hom).app T α) huv
          have h2 : (pullback.fst p.hom ξ.hom).app T (θ.app T u) =
              c.sourceMap.hom.app T (u ≫ pullback.fst c.chart y₂) := by
            have := congrArg (fun α : yoneda.obj C₂ ⟶ W.obj => α.app T)
              (pullback.lift_fst (yoneda.map (pullback.fst c.chart y₂) ≫ c.sourceMap.hom)
                (yoneda.map (pullback.snd c.chart y₂)) hθ_comm)
            exact ConcreteCategory.congr_hom this u
          have h3 : (pullback.fst p.hom ξ.hom).app T (z.app T v) = zW.app T v := rfl
          rw [h2, h3] at h1
          apply yonedaEquiv.injective
          change c.sourceMap.hom.app T (𝟙 T.unop ≫ u ≫ pullback.fst c.chart y₂) =
            zW.app T (𝟙 T.unop ≫ v)
          rw [Category.id_comp, Category.id_comp]
          exact h1
        have huvK : u ≫ pullback.snd c.chart y₂ = v ≫ zK := by
          have h1 := congrArg (fun α : P.obj T => (pullback.snd p.hom ξ.hom).app T α) huv
          have h2 : (pullback.snd p.hom ξ.hom).app T (θ.app T u) =
              u ≫ pullback.snd c.chart y₂ := by
            have := congrArg (fun α : yoneda.obj C₂ ⟶ yoneda.obj (Spec (CommRingCat.of K)) =>
                α.app T)
              (pullback.lift_snd (yoneda.map (pullback.fst c.chart y₂) ≫ c.sourceMap.hom)
                (yoneda.map (pullback.snd c.chart y₂)) hθ_comm)
            exact ConcreteCategory.congr_hom this u
          have h3 : (pullback.snd p.hom ξ.hom).app T (z.app T v) = v ≫ zK := by
            have := congrArg (fun α : yoneda.obj Z ⟶ yoneda.obj (Spec (CommRingCat.of K)) =>
                α.app T) hzK.symm
            exact ConcreteCategory.congr_hom this v
          exact h2.symm.trans (h1.trans h3)
        let w' : T.unop ⟶ Z' := yoneda.preimage (hpb1.lift
          (yoneda.map (u ≫ pullback.fst c.chart y₂)) (yoneda.map v) huvW)
        have hw'_a₁ : w' ≫ a₁ = u ≫ pullback.fst c.chart y₂ := by
          apply yoneda.map_injective
          rw [yoneda.map_comp, yoneda.map_preimage, hpb1.lift_fst]
        have hw'_g₁ : w' ≫ g₁ = v := by
          apply yoneda.map_injective
          rw [yoneda.map_comp, yoneda.map_preimage, hpb1.lift_snd]
        let t₀ : T.unop ⟶ c.target := u ≫ pullback.fst c.chart y₂ ≫ c.chart
        have ht₀_eq : t₀ ≫ diagT = w' ≫ m := by
          apply yoneda.map_injective
          refine hpbT.hom_ext ?_ ?_
          · rw [← yoneda.map_comp, ← yoneda.map_comp, Category.assoc, hdiagT_π₁, Category.comp_id,
              Category.assoc, hm_π₁, ← Category.assoc, hw'_a₁, Category.assoc]
          · rw [← yoneda.map_comp, ← yoneda.map_comp, Category.assoc, hdiagT_π₂, Category.comp_id,
              Category.assoc, hm_π₂, ← Category.assoc, hw'_g₁, ← Category.assoc, ← huvK]
            simp only [t₀, Category.assoc, pullback.condition]
        let x : T.unop ⟶ Q' := pullback.lift t₀ w' ht₀_eq
        refine ⟨x, ?_, ?_⟩
        · change x ≫ fQ' = u
          apply pullback.hom_ext
          · simp [x, fQ', q₂, hw'_a₁]
          · rw [Category.assoc, pullback.lift_snd, huvK, ← hw'_g₁]
            simp only [x, gQ', q₂, ← Category.assoc, pullback.lift_snd]
        · change x ≫ gQ' = v
          simp [x, gQ', q₂, hw'_g₁]
    refine ⟨fun {Z} z => ?_, fun {Z Q} z fQ gQ hpbQ => ?_⟩
    · obtain ⟨Q', fQ', gQ', hpbQ', -⟩ := hpb_exists z
      exact ⟨Q', gQ', yoneda.map fQ', hpbQ'⟩
    · obtain ⟨Q', fQ', gQ', hpbQ', hgQ'⟩ := hpb_exists z
      let isoY : yoneda.obj Q ≅ yoneda.obj Q' := hpbQ.isoIsPullback _ _ hpbQ'
      let isoS : Q ≅ Q' := yoneda.preimageIso isoY
      have hg_eq : isoS.hom ≫ gQ' = gQ := by
        apply yoneda.map_injective
        rw [yoneda.map_comp, show yoneda.map isoS.hom = isoY.hom from yoneda.map_preimage isoY.hom]
        exact hpbQ.isoIsPullback_hom_snd _ _ hpbQ'
      rw [← hg_eq]
      infer_instance
  -- Step 4: Push forward the dimension along `θ : C₂ ⟶ P` and transport along `eR.symm`.
  have hdimP := hasSpaceDimensionAt_of_etale_map_forward
    (IsAlgebraicSpace.yoneda_obj C₂) hP_space hθ_etale pt₂ hdimC₂
  have hdimR := hasSpaceDimensionAt_of_presheaf_iso eR.symm (θ.app _ pt₂) hdimP
  have hpt_match : eR.symm.hom.app (op (Spec (CommRingCat.of K))) (θ.app _ pt₂) = R.pointOf pt := by
    change R.pointOf (objP (op (Spec (CommRingCat.of K))) (θ.app _ pt₂)) = R.pointOf pt
    apply (R.pointOf_eq_iff).2
    have hf : (pullback.fst p.hom ξ.hom).app (op (Spec (CommRingCat.of K))) (θ.app _ pt₂) =
        (ξ ≫ d).hom.app (op (Spec (CommRingCat.of K))) (𝟙 _) := by
      have h1 : (pullback.fst p.hom ξ.hom).app (op (Spec (CommRingCat.of K))) (θ.app _ pt₂) =
          c.sourceMap.hom.app (op (Spec (CommRingCat.of K))) c.lift := by
        have hlift : (pullback.fst p.hom ξ.hom).app (op (Spec (CommRingCat.of K))) (θ.app _ pt₂) =
            c.sourceMap.hom.app (op (Spec (CommRingCat.of K))) (pt₂ ≫ pullback.fst c.chart y₂) :=
          ConcreteCategory.congr_hom
            (congrArg (fun α : yoneda.obj C₂ ⟶ W.obj => α.app (op (Spec (CommRingCat.of K))))
              (pullback.lift_fst (yoneda.map (pullback.fst c.chart y₂) ≫ c.sourceMap.hom)
                (yoneda.map (pullback.snd c.chart y₂)) hθ_comm))
            pt₂
        rw [hlift, pullback.lift_fst]
      have h2 : c.sourceMap.hom.app (op (Spec (CommRingCat.of K))) c.lift =
          (ξ ≫ d).hom.app (op (Spec (CommRingCat.of K))) (𝟙 _) := by
        have hc := congrArg (fun m => m.hom.app (op (Spec (CommRingCat.of K))) (𝟙 _)) c.lift_comp
        exact hc
      exact h1.trans h2
    have hs : (pullback.snd p.hom ξ.hom).app (op (Spec (CommRingCat.of K))) (θ.app _ pt₂) =
        𝟙 (Spec (CommRingCat.of K)) := by
      have hlift : (pullback.snd p.hom ξ.hom).app (op (Spec (CommRingCat.of K))) (θ.app _ pt₂) =
          pt₂ ≫ pullback.snd c.chart y₂ :=
        ConcreteCategory.congr_hom
          (congrArg (fun α : yoneda.obj C₂ ⟶ yoneda.obj (Spec (CommRingCat.of K)) =>
              α.app (op (Spec (CommRingCat.of K))))
            (pullback.lift_snd (yoneda.map (pullback.fst c.chart y₂) ≫ c.sourceMap.hom)
              (yoneda.map (pullback.snd c.chart y₂)) hθ_comm))
          pt₂
      rw [hlift, pullback.lift_snd]
    refine ⟨CategoricalPullback.mkIso ?_ ?_ (Subsingleton.elim _ _)⟩
    · rw [hpt_fst]
      exact ⟨HodgeAtoms.Stack.homOfEq W.obj hf, HodgeAtoms.Stack.homOfEq W.obj hf.symm,
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · rw [hpt_snd]
      exact ⟨HodgeAtoms.Stack.homOfEq (yoneda.obj (Spec (CommRingCat.of K))) hs,
        HodgeAtoms.Stack.homOfEq (yoneda.obj (Spec (CommRingCat.of K))) hs.symm,
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rwa [hpt_match] at hdimR

end HodgeAtoms.Stack
