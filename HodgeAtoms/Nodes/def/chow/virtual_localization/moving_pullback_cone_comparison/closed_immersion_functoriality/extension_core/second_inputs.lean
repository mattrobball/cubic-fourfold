module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped MonoidalCategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "S(" Q "," x "," b ")" =>
  ((Scheme.Modules.pullbackId (x).base).hom.app ((Q).pullback x).obj).app ⊤
    (((Q).pullbackIso x).hom.app (op (Over.mk (𝟙 x))) b)
set_option quotPrecheck false in
local notation "K(" j "," s ")" =>
  Scheme.Modules.Hom.app (j).conormalObjIsoPullbackKer.inv ⊤
    (Scheme.Hom.pullbackSections j (j).ker.sheaf ⊤ s)

theorem coneSpecialization_secondInputs {W M : StackInGroupoids.{0}} {hM : IsDeligneMumford M}
    {d : ℕ} {Q : StackFiniteLocallyFreeModule M}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection M hM d Q)
    (ξ : StackConormalSurjection D.zero Q) (hξ : BundleVerticalConormal D ξ)
    (w : StackInGroupoids.Hom W M)
    (C : ClosedBaseChangeChart D.zero) (hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
    (x : W.toSchPseudofunctor.CoGrothendieck) {T : Scheme.{0}}
    (j : x.base ⟶ T) [AlgebraicGeometry.IsClosedImmersion j]
    (a : (map w).obj x ⟶ C.u) (b : T ⟶ C.T)
    (sq : IsPullback j (show x.base ⟶ C.u.base from a.base) b C.immersion)
    {y : M.toSchPseudofunctor.CoGrothendieck}
    (f : (map D.proj).obj (schemePointObject C.t) ⟶ y)
    {I : Type} [Fintype I] (v : I → Q.carrier.val.obj (op y))
    (r : I → Γ(C.T, ⊤))
    (ev : D.universal.1 (op (schemePointObject C.t)) =
      -(∑ i, r i • (show Q.carrier.val.obj (op ((map D.proj).obj (schemePointObject C.t))) from
        Q.carrier.val.map f.op (v i))))
    (hd : ∀ i, ∃ θ : Γ((Q.pullback y).dual.obj, ⊤), ∀ l,
      (verticalEvaluation (Q.pullback y) S(Q,y,v l)).app ⊤ θ =
        if i = l then (1 : Γ(y.base, ⊤)) else 0)
    (s : I → Γ(j.ker.sheaf, ⊤))
    (hs : ∀ i, j.ker.sheafι.app ⊤ (s i) = b.appTop (r i)) :
    let L := stackFiniteLocallyFree_pullback w Q
    let E := L.pullback x
    let q : E.dual.obj ⟶ j.conormal.obj :=
      (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans Q a)).inv ≫
        (Scheme.Modules.pullback a.base).map (ξ.map C hC) ≫
        @conormalCartesianMap _ _ _ _ _ _ _ _ C.closed _ sq
    ∀ (c : I → L.carrier.val.obj (op x))
      (_ : ∀ l, c l = Q.carrier.val.map a.op
        (Q.carrier.val.map (verticalChartArrow D C ≫ f).op (v l)))
      (i : I), ∃ θ : Γ(E.dual.obj, ⊤),
        (∀ l, (verticalEvaluation E S(L,x,c l)).app ⊤ θ =
          if i = l then (1 : Γ(x.base, ⊤)) else 0) ∧ q.app ⊤ θ = -K(j,s i) := by
  intro L E q c hc i
  obtain ⟨θ,hθ⟩ := hd i
  obtain ⟨t,ht,σ,hσ,hξt⟩ := coneSpecialization_axisVertical D ξ hξ C hC f v r ev i θ hθ
  have hp : (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans Q a)).hom ≫ q =
      (Scheme.Modules.pullback a.base).map (ξ.map C hC) ≫
        @conormalSquareMap _ _ _ _ _ _ _ _ C.closed _ sq.w := by
    unfold q
    rw [Iso.hom_inv_id_assoc, @conormalCartesianMap_eq_conormalSquareMap _ _ _ _ _ _ _ _ C.closed _ sq]
  obtain ⟨z,hz,hval⟩ := coneSpecialization_axisComponent Q a C.immersion j b sq.w
    (ξ.map C hC) q hp (fun l => Q.carrier.val.map (verticalChartArrow D C ≫ f).op (v l))
    i t ht σ (s i) ((hs i).trans (congrArg (fun d => b.appTop d) hσ.symm)) hξt
  refine ⟨z, fun l => ?_, hval⟩
  dsimp only [E, L]
  rw [hc, coneSpecialization_axisPullback]
  exact hz l
end HodgeAtoms.Stack
