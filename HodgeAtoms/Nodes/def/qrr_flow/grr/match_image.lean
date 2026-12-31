module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_product
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_weight
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.matched_flow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.matched_image.push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.scheme_match
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_scheme
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.chow_pushforward_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.match_scheme
import HodgeAtoms.Nodes.«def».qrr_flow.grr.eval_pair.api
public noncomputable section
open AlgebraicTopology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open QRR
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))


local notation "Tw" => qrrFlowTwistingOperationTotal
local notation "BC" => qrrFlowGRRBranchClass
local notation "NC" => qrrFlowGRRNodeCap
local notation "NP" => qrrFlowGRRNodePowers
local notation "NW" => qrrFlowGRRNodeWeight
local notation "EI" => qrrFlowGRREvalImage
local notation "Idx" => qrrFlowGRRWeightedIndex
local notation "SM" => stableMapDMRealization
local notation "Homog" F:arg n:arg β:arg k:arg =>
  DirectSum.summand ℚ (fun d => rationalChowGroup (StackOver.X (stableMapDMRealization F n β)) d) k

theorem qrrFlowGRRMatchImage (Y : SmoothProjectiveComplexVariety)
    (s : ℕ) (I : Finset (Fin s)) (δ δ₂ : H₂(Y))
    :
  letI : ∀ N, IsLocallyNoetherian (schemePower Y.over N).left :=
    fun N => (schemePower_projective_integral Y N).2.1
  let π (n : ℕ) (r : Fin n) : schemePower Y.over n ⟶ Y.over :=
    Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) r)
      (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) r)
  let L := schemePower Y.over (I.card + 1)
  let R := schemePower Y.over (Iᶜ.card + 2)
  let a := π _ (Fin.last I.card)
  let b := π (Iᶜ.card + 2) 0
  let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
  let wl : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
    (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
  let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
    (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
  let T := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
  let inc : W.left ⟶ T.left := pullback.lift wl.left r.left (by rw [Over.w, Over.w])
  let X := stableMapDMRealization Y (I.card + 1) δ
  let X' := stableMapDMRealization Y (Iᶜ.card + 2) δ₂
  let M := stableMapDMRealization Y (s + 1) (δ+δ₂)
  let N := TopologicalSpace.dim Y.over.left
  let i := descendantCycleDim Y (I.card + 1) (fun _ => 0) δ
  let j := descendantCycleDim Y (Iᶜ.card + 2) (fun _ => 0) δ₂
  let leftLabel : Fin I.card → Fin (s + 1) :=
    fun t => (I.orderEmbOfFin rfl t).castSucc
  let rightLabel : Fin (Iᶜ.card + 1) → Fin (s + 1) :=
    Fin.snoc (α := fun _ => Fin (s+1)) (fun t => (Iᶜ.orderEmbOfFin rfl t).castSucc) (Fin.last s)
  ∀ (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hM : IsSeparatedDMFiniteType M)
    (P : StackOver (Spec (.of ℂ))) (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P X')
    (prod : IsTwoCartesian x.left y.left X.toBase X'.toBase)
    (hT : IsSeparatedDMFiniteType (schemeOverStack T))
    (hW : IsSeparatedDMFiniteType (schemeOverStack W))
    (test : StackOver.Hom P (schemeOverStack T))
    (ι : StackOver.Hom (schemeOverStack W) (schemeOverStack T))
    (reg : IsStackRegularClosedImmersionOfCodimension N ι.left),
    ι.left = schemeStackMap inc → IsProperMorphismDMStacks hP hT test →
    Nonempty ((test.left ≫ schemeStackMap (pullback.fst L.hom R.hom) :
      P.X.toSchPseudofunctor ⟶ (schemeStack L.left).toSchPseudofunctor) ≅
        x.left ≫ (evaluationProductMorphism Y (I.card + 1) δ).left) →
    Nonempty ((test.left ≫ schemeStackMap (pullback.snd L.hom R.hom) :
      P.X.toSchPseudofunctor ⟶ (schemeStack R.left).toSchPseudofunctor) ≅
        y.left ≫ (evaluationProductMorphism Y (Iᶜ.card + 2) δ₂).left) →
    let Q := StackOver.twoFibreProduct test ι
    let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
    let u := StackOver.twoFibreProductFst test ι
    let v := StackOver.twoFibreProductSnd test ι
    let f : StackOver.Hom Q X := show Q.toOver ⟶ X.toOver from u ≫ x
    let g : StackOver.Hom Q X' := show Q.toOver ⟶ X'.toOver from u ≫ y
    ∀ (p : StackOver.Hom Q M) (hp : IsProperMorphismDMStacks hQ hM p)
      (e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (s+1)),
      (∀ t : Fin I.card, e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) = leftLabel t) →
      (∀ t : Fin (Iᶜ.card+1), e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) = rightLabel t) →
      Nonempty (OneNodeCutGluing Y (Fin.last I.card) 0 e f g p) →
      ∀ (u v : ℤ) (α : rationalChowGroup X.X u) (η : rationalChowGroup X'.X v),
      EI Y _ (δ+δ₂) (u+v-(N : ℤ))
        (DirectSum.lof ℚ ℤ _ _ (chowProperPushforward ℂ _ hQ hM p hp
          (refinedGysin hW hT hP ι test N reg (u+v)
            ((bigJFixed_chow_product hX hX' hP x y prod u v).exists.choose α η)))) =
        qrrFlowGRRCutProduct Y I u v (EI Y _ δ u (DirectSum.lof ℚ ℤ _ u α))
          (EI Y _ δ₂ v (DirectSum.lof ℚ ℤ _ v η)) := by
  intro π L R a b W wl r T inc X X' M N _i _j leftLabel rightLabel hX hX' hM P hP x y prod hT hW
    test ι reg hι htest cell₁ cell₂ Q hQ u v f g p hp e el er cut i j ξ η
  have cell := qrrMatchCell Y s I δ δ₂ hX hX' hM P hP x y prod hT hW test ι reg hι htest
    cell₁ cell₂ p hp e el er cut
  let tail (t : Fin s) : W ⟶ Y.over :=
    if h : t ∈ I then wl ≫ π _ (((I.orderIsoOfFin rfl).symm ⟨t, h⟩).castSucc)
    else r ≫ π _ (((Iᶜ.orderIsoOfFin rfl).symm ⟨t, Finset.mem_compl.mpr h⟩).castSucc.succ)
  let q := schemePowerLift Y.over _ (Fin.snoc (α := fun _ => W ⟶ Y.over) tail (r ≫ π _ (Fin.last _)))
  let cmp (n : ℕ) (k : ℤ) := LinearMap.lTensor ℚ (@exists_addEquiv_chowGroup_schemeStack ℂ _
    (schemePower Y.over n).left ⟨(schemePower Y.over n).hom⟩
    (schemePower_projective_integral Y n).2.2.2.1
    (schemePower_projective_integral Y n).2.1 k).choose.toAddMonoidHom.toIntLinearMap
  let Z := schemePower Y.over (s + 1)
  have : ∀ n, IsProjective (schemePower Y.over n).hom :=
    fun n => (schemePower_projective_integral Y n).2.2.1
  have : IsProper (a.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
  have : IsProper (b.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
  have : IsProper b.left := IsProper.of_comp b.left Y.over.hom
  have : IsProper W.hom :=
    inferInstanceAs (IsProper (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom)))
  have hL := schemeStackOver_dm_ft L
  have hR := schemeStackOver_dm_ft R
  have hZ := schemeStackOver_dm_ft Z
  have eL := properDMStack_hom_isProper hX hL (stableMapDMRealization_properties.{0} Y _ δ).2.2.2.2.2
    (evaluationProductMorphism Y (I.card+1) δ)
  have eR := properDMStack_hom_isProper hX' hR (stableMapDMRealization_properties.{0} Y _ δ₂).2.2.2.2.2
    (evaluationProductMorphism Y (Iᶜ.card+2) δ₂)
  have eZ := properDMStack_hom_isProper hM hZ (stableMapDMRealization_properties.{0} Y _ (δ+δ₂)).2.2.2.2.2
    (evaluationProductMorphism Y (s+1) (δ+δ₂))
  obtain ⟨c₁⟩ := cell₁
  obtain ⟨c₂⟩ := cell₂
  let fL : T ⟶ L := Over.homMk (pullback.fst L.hom R.hom) rfl
  let fR : T ⟶ R := Over.homMk (pullback.snd L.hom R.hom) pullback.condition.symm
  obtain ⟨xT, hx⟩ := trrScheme_map fL
  obtain ⟨yT, hy⟩ := trrScheme_map fR
  obtain ⟨m, hm⟩ := trrScheme_map q
  have prodT : IsTwoCartesian xT.left yT.left (schemeOverStack L).toBase (schemeOverStack R).toBase := by
    rw [hx, hy]
    exact schemePullbackIsTwoCartesian (IsPullback.of_hasPullback L.hom R.hom)
  let t : StackOver.Hom (schemeOverStack T) (schemeOverStack T) := 𝟙 (schemeOverStack T).toOver
  have sq (S : StackOver (Spec (.of ℂ))) (g : StackOver.Hom S (schemeOverStack T)) :
      IsTwoCartesian (StackOver.twoFibreProductSnd g ι).left (StackOver.twoFibreProductFst g ι).left
        ι.left g.left := isTwoCartesian_snd_fst g.left ι.left
  have hv : IsProperMorphismDMStacks hQ hW v := by
    exact isProperMorphismDMStacks_of_isTwoCartesian hP hT hQ hW htest (g := ι)
      (g' := StackOver.twoFibreProductFst test ι) (isTwoCartesian_swap (sq P test))
  have hv₀ : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hW hT hT ι t) hW
      (StackOver.twoFibreProductSnd t ι) := by
    exact isProperMorphismDMStacks_of_isTwoCartesian hT hT
      (twoFibreProduct_dmFiniteType hW hT hT ι t) hW (p := t) (dmStackProperIdentity _ hT) (g := ι)
      (g' := StackOver.twoFibreProductFst t ι) (isTwoCartesian_swap (sq (schemeOverStack T) t))
  have hm' : IsProperMorphismDMStacks hW hZ m := by
    exact properDMStack_hom_isProper hW hZ (schemeStackOver_isProper W) m
  have inc₁ : inc ≫ pullback.fst L.hom R.hom = pullback.fst a.left b.left := pullback.lift_fst _ _ _
  have inc₂ : inc ≫ pullback.snd L.hom R.hom = pullback.snd a.left b.left := pullback.lift_snd _ _ _
  have mono : Mono inc := ⟨fun g h w => pullback.hom_ext
    (by rw [← inc₁, ← Category.assoc, w, Category.assoc])
    (by rw [← inc₂, ← Category.assoc, w, Category.assoc])⟩
  let ext := (bigJFixed_chow_product hX hX' hP x y prod i j).exists.choose
  have square := chowProperPushforward_square_of_iso hQ hM hW hZ p
    (evaluationProductMorphism Y (s + 1) (δ+δ₂)) v m hp eZ hv hm' (by rw [hm]; exact cell)
    (i + j - (N : ℤ))
  have gysin := trrGysin_push hW hT hP inc ι hι N reg test htest hv hv₀ (i + j) (ext ξ η)
  have image := trrProduct_push hL hR hX hX' hT hP xT yT x y prodT prod
    (evaluationProductMorphism Y (I.card + 1) δ) (evaluationProductMorphism Y (Iᶜ.card + 2) δ₂)
    test (eqToIso (by rw [hx]; rfl) ≪≫ c₁) (eqToIso (by rw [hy]; rfl) ≪≫ c₂) eL eR htest i j ξ η
  rw [qrrFlowGRREvalImage_lof Y _ _ hM hZ eZ, qrrFlowGRREvalImage_lof Y _ _ hX hL eL,
    qrrFlowGRREvalImage_lof Y _ _ hX' hR eR]
  refine (congrArg (cmp (s + 1) (i + j - (N : ℤ))) ((LinearMap.congr_fun square _).trans
    (congrArg (chowProperPushforward ℂ _ hW hZ m hm') (gysin.trans
      (congrArg (fun z => chowProperPushforward ℂ _ _ hW (StackOver.twoFibreProductSnd t ι) hv₀
        (refinedGysin hW hT hT ι t N reg (i + j) z)) image))))).trans ?_
  exact qrrSchemeMatch Y I hL hR hT hW hZ xT hx yT hy prodT ι hι reg m hm hm' hv₀ i j _ _

end HodgeAtoms
