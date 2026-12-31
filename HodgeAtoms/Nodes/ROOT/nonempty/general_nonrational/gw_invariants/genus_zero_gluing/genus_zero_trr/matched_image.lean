module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.evaluation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_product
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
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

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

/-- Evaluation of a matched cycle. For any two classes on the two factors, the image under the
evaluation maps of the class matched along the node is the cut product of the two images. -/
@[blueprint "HodgeAtoms.trrMatched_image"]
theorem trrMatched_image (Y : SmoothProjectiveComplexVariety)
    (β δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {s : ℕ} (I : Finset (Fin s)) :
    letI : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
    let π (n : ℕ) (r : Fin n) : schemePower Y.over n ⟶ Y.over :=
      Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) r)
        (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) r)
    let L := schemePower Y.over (I.card + 2)
    let R := schemePower Y.over (Iᶜ.card + 3)
    let a := π _ (Fin.last (I.card + 1))
    let b := π (Iᶜ.card + 3) 0
    let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
    let l : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
      (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
    let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
      (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
    let tail (t : Fin s) : W ⟶ Y.over :=
      if h : t ∈ I then l ≫ π _ (((I.orderIsoOfFin rfl).symm ⟨t, h⟩).succ.castSucc)
      else r ≫ π _ (((Iᶜ.orderIsoOfFin rfl).symm ⟨t, Finset.mem_compl.mpr h⟩).succ.succ.succ)
    let q := schemePowerLift Y.over _ (Fin.cons (l ≫ π _ 0)
      (Fin.cons (r ≫ π _ 1) (Fin.cons (r ≫ π _ 2) tail)))
    let T := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
    let inc : W.left ⟶ T.left := pullback.lift l.left r.left (by rw [Over.w, Over.w])
    let X := stableMapDMRealization Y (I.card + 2) δ
    let X' := stableMapDMRealization Y (Iᶜ.card + 3) (β - δ)
    let M := stableMapDMRealization Y (s + 3) β
    let N := TopologicalSpace.dim Y.over.left
    let cmp (n : ℕ) (k : ℤ) := LinearMap.lTensor ℚ (@exists_addEquiv_chowGroup_schemeStack ℂ _
      (schemePower Y.over n).left ⟨(schemePower Y.over n).hom⟩
      (schemePower_projective_integral Y n).2.2.2.1
      (schemePower_projective_integral Y n).2.1 k).choose.toAddMonoidHom.toIntLinearMap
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
          x.left ≫ (evaluationProductMorphism Y (I.card + 2) δ).left) →
      Nonempty ((test.left ≫ schemeStackMap (pullback.snd L.hom R.hom) :
        P.X.toSchPseudofunctor ⟶ (schemeStack R.left).toSchPseudofunctor) ≅
          y.left ≫ (evaluationProductMorphism Y (Iᶜ.card + 3) (β-δ)).left) →
      let Q := StackOver.twoFibreProduct test ι
      let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
      let v := StackOver.twoFibreProductSnd test ι
      ∀ (p : StackOver.Hom Q M) (hp : IsProperMorphismDMStacks hQ hM p),
      Nonempty ((p.left ≫ (evaluationProductMorphism Y (s + 3) β).left :
        Q.X.toSchPseudofunctor ⟶ (schemeStack (schemePower Y.over (s + 3)).left).toSchPseudofunctor) ≅
          v.left ≫ schemeStackMap q.left) →
      ∀ (hL : IsSeparatedDMFiniteType (schemeOverStack L))
        (hR : IsSeparatedDMFiniteType (schemeOverStack R))
        (hZ : IsSeparatedDMFiniteType (schemeOverStack (schemePower Y.over (s + 3))))
        (e : IsProperMorphismDMStacks hX hL (evaluationProductMorphism Y (I.card + 2) δ))
        (e' : IsProperMorphismDMStacks hX' hR (evaluationProductMorphism Y (Iᶜ.card + 3) (β-δ)))
        (e'' : IsProperMorphismDMStacks hM hZ (evaluationProductMorphism Y (s + 3) β))
        (i j : ℤ) (ξ : rationalChowGroup X.X i) (η : rationalChowGroup X'.X j),
      cmp (s + 3) (i + j - (N : ℤ))
          (chowProperPushforward ℂ _ hM hZ (evaluationProductMorphism Y (s + 3) β) e''
            (chowProperPushforward ℂ _ hQ hM p hp (refinedGysin hW hT hP ι test N reg (i + j)
              ((bigJFixed_chow_product hX hX' hP x y prod i j).exists.choose ξ η)))) =
        trrCutProduct Y I i j
          (cmp (I.card + 2) i
            (chowProperPushforward ℂ i hX hL (evaluationProductMorphism Y (I.card + 2) δ) e ξ))
          (cmp (Iᶜ.card + 3) j
            (chowProperPushforward ℂ j hX' hR
              (evaluationProductMorphism Y (Iᶜ.card + 3) (β-δ)) e' η)) := by
  intro π L R a b W l r tail q T inc X X' M N cmp hX hX' hM P hP x y prod hT hW test ι reg hι
    htest cell₁ cell₂ Q hQ v p hp cell hL hR hZ e e' e'' i j ξ η
  let Z := schemePower Y.over (s + 3)
  have : ∀ n, IsProjective (schemePower Y.over n).hom :=
    fun n => (schemePower_projective_integral Y n).2.2.1
  have : IsProper (a.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
  have : IsProper (b.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
  have : IsProper b.left := IsProper.of_comp b.left Y.over.hom
  have : IsProper W.hom :=
    inferInstanceAs (IsProper (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom)))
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
    (evaluationProductMorphism Y (s + 3) β) v m hp e'' hv hm' (by rw [hm]; exact cell)
    (i + j - (N : ℤ))
  have gysin := trrGysin_push hW hT hP inc ι hι N reg test htest hv hv₀ (i + j) (ext ξ η)
  have image := trrProduct_push hL hR hX hX' hT hP xT yT x y prodT prod
    (evaluationProductMorphism Y (I.card + 2) δ) (evaluationProductMorphism Y (Iᶜ.card + 3) (β-δ))
    test (eqToIso (by rw [hx]; rfl) ≪≫ c₁) (eqToIso (by rw [hy]; rfl) ≪≫ c₂) e e' htest i j ξ η
  refine (congrArg (cmp (s + 3) (i + j - (N : ℤ))) ((LinearMap.congr_fun square _).trans
    (congrArg (chowProperPushforward ℂ _ hW hZ m hm') (gysin.trans
      (congrArg (fun z => chowProperPushforward ℂ _ _ hW (StackOver.twoFibreProductSnd t ι) hv₀
        (refinedGysin hW hT hT ι t N reg (i + j) z)) image))))).trans ?_
  exact trrScheme_match Y I hL hR hT hW hZ xT hx yT hy prodT ι hι reg m hm hm' hv₀ i j _ _

end HodgeAtoms
