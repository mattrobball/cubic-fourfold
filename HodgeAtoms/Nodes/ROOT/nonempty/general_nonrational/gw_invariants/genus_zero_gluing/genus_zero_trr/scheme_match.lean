module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_product
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.power_head
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api.smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.scheme_match.product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_scheme.compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Chow.StacksHomotopyBridge (tauCeti_chowEquiv)
open scoped Classical TensorProduct

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

/-- Two bilinear maps on rationalized groups agree if they agree on integral elements. -/
theorem trrRational_bilinear {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℚ C] (f g : (ℚ ⊗[ℤ] A) →ₗ[ℚ] (ℚ ⊗[ℤ] B) →ₗ[ℚ] C)
    (h : ∀ a b, f ((1 : ℚ) ⊗ₜ[ℤ] a) ((1 : ℚ) ⊗ₜ[ℤ] b) = g ((1 : ℚ) ⊗ₜ[ℤ] a) ((1 : ℚ) ⊗ₜ[ℤ] b)) :
    f = g := by
  have one₁ (c : ℚ) (d : A) : c ⊗ₜ[ℤ] d = c • ((1 : ℚ) ⊗ₜ[ℤ] d) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have one₂ (c : ℚ) (d : B) : c ⊗ₜ[ℤ] d = c • ((1 : ℚ) ⊗ₜ[ℤ] d) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  induction x with
  | tmul c a =>
    induction y with
    | tmul d b =>
      rw [one₁ c a, one₂ d b]
      simp only [map_smul, LinearMap.smul_apply, h]
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  | add x z hx hz => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hz]

/-- Reading an integral class through an isomorphism of the target group, over the rational
numbers. -/
theorem trrRational_descend {A B C S : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup S] (e : A ≃+ C) (s s' : S →+ A) (hs : s' = s) (P : B →+ C)
    (w : ℚ ⊗[ℤ] S) (t : ℚ ⊗[ℤ] B) (b : B) (c : A)
    (h : (e.toAddMonoidHom.comp s').toIntLinearMap.baseChange ℚ w = P.toIntLinearMap.baseChange ℚ t)
    (ht : t = (1 : ℚ) ⊗ₜ[ℤ] b) (hc : c = e.symm (P b)) :
    s.toIntLinearMap.baseChange ℚ w = (1 : ℚ) ⊗ₜ[ℤ] c := by
  subst hs ht hc
  apply (LinearEquiv.lTensor ℚ e.toIntLinearEquiv).injective
  refine (trrRational_comp e.toAddMonoidHom s' w).symm.trans (h.trans ?_)
  refine (LinearMap.baseChange_tmul _ _ _).trans ?_
  exact congrArg (fun x => (1 : ℚ) ⊗ₜ[ℤ] x) (e.apply_symm_apply _).symm

/-- On powers of a smooth projective variety Y the cut product is computed by stacks: exterior
product, refined Gysin map of the inclusion of the matched power, and pushforward to the power
of Y with the common label removed. -/
@[blueprint "HodgeAtoms.trrScheme_match"]
theorem trrScheme_match (Y : SmoothProjectiveComplexVariety) {s : ℕ} (I : Finset (Fin s)) :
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
    let N := TopologicalSpace.dim Y.over.left
    let cmp (n : ℕ) (k : ℤ) := LinearMap.lTensor ℚ (@exists_addEquiv_chowGroup_schemeStack ℂ _
      (schemePower Y.over n).left ⟨(schemePower Y.over n).hom⟩
      (schemePower_projective_integral Y n).2.2.2.1
      (schemePower_projective_integral Y n).2.1 k).choose.toAddMonoidHom.toIntLinearMap
    ∀ (hL : IsSeparatedDMFiniteType (schemeOverStack L))
      (hR : IsSeparatedDMFiniteType (schemeOverStack R))
      (hT : IsSeparatedDMFiniteType (schemeOverStack T))
      (hW : IsSeparatedDMFiniteType (schemeOverStack W))
      (hZ : IsSeparatedDMFiniteType (schemeOverStack (schemePower Y.over (s + 3))))
      (x : StackOver.Hom (schemeOverStack T) (schemeOverStack L))
      (_ : x.left = schemeStackMap (pullback.fst L.hom R.hom))
      (y : StackOver.Hom (schemeOverStack T) (schemeOverStack R))
      (_ : y.left = schemeStackMap (pullback.snd L.hom R.hom))
      (prod : IsTwoCartesian x.left y.left (schemeOverStack L).toBase (schemeOverStack R).toBase)
      (ι : StackOver.Hom (schemeOverStack W) (schemeOverStack T))
      (_ : ι.left = schemeStackMap inc)
      (reg : IsStackRegularClosedImmersionOfCodimension N ι.left)
      (m : StackOver.Hom (schemeOverStack W) (schemeOverStack (schemePower Y.over (s + 3))))
      (_ : m.left = schemeStackMap q.left) (hm : IsProperMorphismDMStacks hW hZ m),
    let t : StackOver.Hom (schemeOverStack T) (schemeOverStack T) := 𝟙 (schemeOverStack T).toOver
    let hV := twoFibreProduct_dmFiniteType hW hT hT ι t
    let p : StackOver.Hom (StackOver.twoFibreProduct t ι) (schemeOverStack W) :=
      StackOver.twoFibreProductSnd t ι
    ∀ (hp : IsProperMorphismDMStacks hV hW p) (i j : ℤ)
      (ξ : rationalChowGroup (schemeOverStack L).X i) (η : rationalChowGroup (schemeOverStack R).X j),
      cmp (s + 3) (i + j - (N : ℤ))
          (chowProperPushforward ℂ _ hW hZ m hm (chowProperPushforward ℂ _ hV hW p hp
            (refinedGysin hW hT hT ι t N reg (i + j)
              ((bigJFixed_chow_product hL hR hT x y prod i j).exists.choose ξ η)))) =
        trrCutProduct Y I i j (cmp (I.card + 2) i ξ) (cmp (Iᶜ.card + 3) j η) := by
  intro π L R a b W l r tail q T inc N cmp hL hR hT hW hZ x hx y hy prod ι hι reg m hm' hm t hV p hp
    i j ξ η
  let Z := schemePower Y.over (s + 3)
  let : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let : ∀ n, AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
    fun n => (schemePower_projective_integral Y n).1
  let : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
    fun n => (schemePower_projective_integral Y n).2.1
  let : ∀ n, IsProjective (schemePower Y.over n).hom :=
    fun n => (schemePower_projective_integral Y n).2.2.1
  let : ∀ n, LocallyOfFiniteType (schemePower Y.over n).hom :=
    fun n => (schemePower_projective_integral Y n).2.2.2.1
  let : ∀ n, LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
    fun n => (schemePower_projective_integral Y n).2.2.2.1
  let D := (I.card + 2) * N
  let E := (Iᶜ.card + 2) * N
  let U := schemePower Y.over (Iᶜ.card + 2)
  let d : R ⟶ U := schemePowerDropFirst Y.over (Iᶜ.card + 2)
  have hr : IsPullback b.left d.left Y.over.hom U.hom :=
    trrPower_head_pullback Y.over (Iᶜ.card + 2)
  have hlr : IsPullback l.left r.left a.left b.left := IsPullback.of_hasPullback _ _
  have hw := hlr.paste_vert hr
  rw [Over.w a] at hw
  let : SmoothOfRelativeDimension D L.hom := schemePower_smoothOfRelativeDimension Y.over N _
  let : SmoothOfRelativeDimension E U.hom := schemePower_smoothOfRelativeDimension Y.over N _
  let : SmoothOfRelativeDimension (N + E) R.hom := by
    rw [show N + E = (Iᶜ.card + 3) * N by unfold E N; ring]
    exact schemePower_smoothOfRelativeDimension Y.over N _
  obtain ⟨hWi, hWs, hWp⟩ := trrCutProduct_space D E l (r ≫ d) hw
  let : IsProper (a.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
  let : IsProper (b.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
  let : IsProper a.left := IsProper.of_comp a.left Y.over.hom
  let : IsProper b.left := IsProper.of_comp b.left Y.over.hom
  let : IsProper W.hom := inferInstance
  let : LocallyOfFiniteType (W.left ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType W.hom)
  let : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian W.hom
  let : LocallyOfFiniteType (Y.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.over.hom)
  let : IsProper (q.left ≫ Z.hom) := by rw [Over.w]; infer_instance
  let : IsProper q.left := IsProper.of_comp q.left Z.hom
  let e (n : ℕ) (k : ℤ) := (@exists_addEquiv_chowGroup_schemeStack ℂ _
    (schemePower Y.over n).left ⟨(schemePower Y.over n).hom⟩
    (schemePower_projective_integral Y n).2.2.2.1
    (schemePower_projective_integral Y n).2.1 k).choose
  have he (n : ℕ) (k : ℤ) : chowGroupSchemeStackHom ℂ (schemePower Y.over n).left k =
      (e n k).toAddMonoidHom :=
    chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ (schemePower Y.over n).left k
  let cmpQ (n : ℕ) (k : ℤ) := (e n k).toAddMonoidHom.toIntLinearMap.baseChange ℚ
  let F := ((cmpQ (s + 3) (i + j - (N : ℤ))).comp ((chowProperPushforward ℂ _ hW hZ m hm).comp
    ((chowProperPushforward ℂ _ hV hW p hp).comp (refinedGysin hW hT hT ι t N reg (i + j)))))
  let f := (bigJFixed_chow_product hL hR hT x y prod i j).exists.choose.compr₂ F
  let g := (trrCutProduct Y I i j).compl₁₂ (cmpQ (I.card + 2) i) (cmpQ (Iᶜ.card + 3) j)
  suffices h : f = g from LinearMap.congr_fun (LinearMap.congr_fun h ξ) η
  apply trrRational_bilinear
  intro u v
  have hN := Stacks.AlgebraicGeometry.relativeDimension_of_smoothOfRelativeDimension Y.over.hom N
  have prodW := trrScheme_product Y.over L R a b N D (N + E) (D + E) hN (by omega) inc
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hL hR hT hW x hx y hy prod ι hι reg hp i j u v
  have push := trrScheme_push W Z q (i + j - (N : ℤ)) hW hZ m hm' hm
    (chowProperPushforward ℂ _ hV hW p hp (refinedGysin hW hT hT ι t N reg (i + j)
      ((bigJFixed_chow_product hL hR hT x y prod i j).exists.choose
        ((1 : ℚ) ⊗ₜ[ℤ] u) ((1 : ℚ) ⊗ₜ[ℤ] v))))
  have cut := trrCutProduct_tmul Y I i j 1 1 (e (I.card + 2) i u) (e (Iᶜ.card + 3) j v)
  rw [one_mul] at cut
  have hu : chowGroupSchemeStackHom ℂ L.left i u = e (I.card + 2) i u :=
    DFunLike.congr_fun (he (I.card + 2) i) u
  have hv : chowGroupSchemeStackHom ℂ R.left j v = e (Iᶜ.card + 3) j v :=
    DFunLike.congr_fun (he (Iᶜ.card + 3) j) v
  rw [hu, hv] at prodW
  exact (trrRational_descend (tauCeti_chowEquiv (X := Z.left) Z.hom (i + j - (N : ℤ)))
    (e (s + 3) (i + j - (N : ℤ))).toAddMonoidHom _ (he (s + 3) (i + j - (N : ℤ)))
    (Stacks.Chow.properChowPushforward (Stacks.Chow.fieldChowSituation ℂ) W.hom Z.hom q.left
      (Over.w q) (i + j - (N : ℤ)) (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _))
    _ _ _ _ push prodW rfl).trans cut.symm

end HodgeAtoms
