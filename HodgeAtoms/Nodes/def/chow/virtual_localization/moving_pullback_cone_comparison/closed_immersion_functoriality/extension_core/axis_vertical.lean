module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_dual
import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_conormal.api
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped MonoidalCategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
variable {W : StackInGroupoids.{0}}
set_option quotPrecheck false in
local notation "S(" Q "," x "," b ")" =>
  ((Scheme.Modules.pullbackId (x).base).hom.app ((Q).pullback x).obj).app ⊤
    (((Q).pullbackIso x).hom.app (op (Over.mk (𝟙 x))) b)
set_option quotPrecheck false in
local notation "P(" Q "," k "," θ ")" =>
  (dualPullbackIsoOfIso (k).base _ _ (stackFiniteLocallyFree_trans Q k)).hom.app ⊤
    (Scheme.Hom.pullbackSections (k).base _ ⊤ θ)

theorem coneSpecialization_axisVertical {hW : IsDeligneMumford W}
    {d : ℕ} {Q : StackFiniteLocallyFreeModule W}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W hW d Q)
    (ξ : StackConormalSurjection D.zero Q) (hξ : BundleVerticalConormal D ξ)
    (A : ClosedBaseChangeChart D.zero) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    {x : W.toSchPseudofunctor.CoGrothendieck}
    (f : (map D.proj).obj (schemePointObject A.t) ⟶ x)
    {I : Type} [Fintype I] (b : I → Q.carrier.val.obj (op x)) (r : I → Γ(A.T, ⊤))
    (ev : D.universal.1 (op (schemePointObject A.t)) =
      -(∑ i, r i • (show Q.carrier.val.obj (op ((map D.proj).obj (schemePointObject A.t))) from
        Q.carrier.val.map f.op (b i))))
    (i : I) (θ : Γ((Q.pullback x).dual.obj, ⊤))
    (hd : ∀ l, (verticalEvaluation (Q.pullback x) S(Q,x,b l)).app ⊤ θ =
      if i = l then (1 : Γ(x.base, ⊤)) else 0) :
    ∃ θ' : Γ((Q.pullback A.u).dual.obj, ⊤),
      (∀ l, (verticalEvaluation (Q.pullback A.u)
        S(Q,A.u,Q.carrier.val.map (verticalChartArrow D A ≫ f).op (b l))).app ⊤ θ' =
          if i = l then (1 : Γ(A.u.base, ⊤)) else 0) ∧
      ∃ σ : Γ(A.immersion.ker.sheaf, ⊤), A.immersion.ker.sheafι.app ⊤ σ = r i ∧
        (ξ.map A hA).app ⊤ θ' =
          -(Scheme.Modules.Hom.app A.immersion.conormalObjIsoPullbackKer.inv ⊤
            (A.immersion.pullbackSections A.immersion.ker.sheaf ⊤ σ)) := by
  let y := (map D.proj).obj (schemePointObject A.t)
  let k := verticalChartArrow D A
  let t : Γ((Q.pullback y).dual.obj, ⊤) := P(Q,f,θ)
  have ht (l : I) : (verticalEvaluation (Q.pullback y)
      S(Q,y,Q.carrier.val.map f.op (b l))).app ⊤ t =
      if i = l then (1 : Γ(A.T, ⊤)) else 0 := by
    refine (coneSpecialization_axisDual Q f θ (b l)).trans ?_
    rw [hd]
    split
    · exact map_one f.base.appTop.hom
    · exact map_zero f.base.appTop.hom
  refine ⟨P(Q,k,t), ?_, ?_⟩
  · intro l
    have h := coneSpecialization_axisDual Q k t (Q.carrier.val.map f.op (b l))
    have hc := congrArg (fun g => g.hom (b l)) (Q.carrier.val.presheaf.map_comp f.op k.op)
    change (verticalEvaluation _ S(Q,A.u,(Q.carrier.val.presheaf.map (f.op ≫ k.op)).hom (b l))).app ⊤ _ = _
    rw [hc]
    refine h.trans ?_
    rw [ht]
    split
    · exact map_one k.base.appTop.hom
    · exact map_zero k.base.appTop.hom
  · obtain ⟨σ,hs,he⟩ := hξ.apply A hA t
    refine ⟨-σ, ?_, ?_⟩
    · let V := Q.pullback y
      let g : V.obj ⟶ 𝟙_ y.base.Modules := (ρ_ V.obj).inv ≫
        MonoidalClosed.uncurry (A := V.obj) (X := 𝟙_ y.base.Modules)
          (Y := 𝟙_ y.base.Modules) ((Scheme.Modules.unitHomEquivTop V.dual.obj).symm t)
      let F : Q.carrier.val.obj (op y) →ₗ[Γ(A.T, ⊤)] Γ(A.T, ⊤) :=
        { toFun := fun a => g.app ⊤ S(Q,y,a)
          map_add' := fun a b => by simp only [map_add]
          map_smul' := fun a b => by
            change g.app ⊤ (((Scheme.Modules.pullbackId y.base).hom.app V.obj).app ⊤
              (((Q.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))).hom (a • b))) = _
            rw [map_smul, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
            rfl }
      have hv (l : I) : F (Q.carrier.val.map f.op (b l)) = if i = l then 1 else 0 :=
        (verticalEvaluation_apply V _ t).symm.trans (ht l)
      rw [map_neg, hs]
      change - F (D.universal.1 (op (schemePointObject A.t))) = _
      rw [ev, map_neg, neg_neg, map_sum]
      simp only [map_smul, hv, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    · rw [map_neg, map_neg, neg_neg]
      exact he
end HodgeAtoms.Stack
