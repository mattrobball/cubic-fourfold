module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_frame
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

theorem coneSpecialization_axisPullback {W M : StackInGroupoids.{0}}
    (w : StackInGroupoids.Hom W M) (Q : StackFiniteLocallyFreeModule M)
    (x : W.toSchPseudofunctor.CoGrothendieck)
    (v : Q.carrier.val.obj (op ((map w).obj x))) :
    S(stackFiniteLocallyFree_pullback w Q,x,v) = S(Q,(map w).obj x,v) := by
  let y := (map w).obj x
  have he {f g : y ⟶ y} (h : f = g) :
      HEq ((Q.pullbackIso y).hom.app (op (Over.mk f)) v)
        ((Q.pullbackIso y).hom.app (op (Over.mk g)) v) := by
    subst g
    rfl
  exact congrArg (fun t => ((Scheme.Modules.pullbackId y.base).hom.app (Q.pullback y).obj).app ⊤ t)
    (eq_of_heq (he ((map w).map_id x)))

theorem coneSpecialization_axisInputs {W M : StackInGroupoids.{0}} {hM : IsDeligneMumford M}
    {d : ℕ} {Q : StackFiniteLocallyFreeModule M} {N : StackFiniteLocallyFreeModule W}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection M hM d Q)
    (ξ : StackConormalSurjection D.zero Q) (hξ : BundleVerticalConormal D ξ)
    (w : StackInGroupoids.Hom W M) (ν : StackConormalSurjection w N)
    (C : ClosedBaseChangeChart D.zero) (hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
    (B : ClosedBaseChangeChart w) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
    (x : W.toSchPseudofunctor.CoGrothendieck) {T : Scheme.{0}}
    (j : x.base ⟶ T) [AlgebraicGeometry.IsClosedImmersion j]
    (a : (map w).obj x ⟶ C.u) (b : T ⟶ C.T) (sq : j ≫ b = a.base ≫ C.immersion)
    (g : x ⟶ B.u) (h : T ⟶ B.T) (sq' : j ≫ h = g.base ≫ B.immersion)
    {y : M.toSchPseudofunctor.CoGrothendieck}
    (f : (map D.proj).obj (schemePointObject C.t) ⟶ y)
    {I J : Type} [Fintype I] (v : I → Q.carrier.val.obj (op y))
    (u : J → N.carrier.val.obj (op B.u)) (r : I → Γ(C.T, ⊤))
    (ev : D.universal.1 (op (schemePointObject C.t)) =
      -(∑ i, r i • (show Q.carrier.val.obj (op ((map D.proj).obj (schemePointObject C.t))) from
        Q.carrier.val.map f.op (v i))))
    (hd : ∀ i, ∃ θ : Γ((Q.pullback y).dual.obj, ⊤), ∀ l,
      (verticalEvaluation (Q.pullback y) S(Q,y,v l)).app ⊤ θ =
        if i = l then (1 : Γ(y.base, ⊤)) else 0)
    (s : I ⊕ J → Γ(j.ker.sheaf, ⊤))
    (hs : ∀ i, j.ker.sheafι.app ⊤ (s (.inl i)) = b.appTop (r i))
    (hn : ∀ i, ∃ θ : Γ((N.pullback B.u).dual.obj, ⊤),
      (∀ l, (verticalEvaluation (N.pullback B.u) S(N,B.u,u l)).app ⊤ θ =
        if i = l then (1 : Γ(B.u.base, ⊤)) else 0) ∧
      ∃ t : Γ(B.immersion.ker.sheaf, ⊤),
        j.ker.sheafι.app ⊤ (s (.inr i)) = h.appTop (B.immersion.ker.sheafι.app ⊤ t) ∧
        (ν.map B hB).app ⊤ θ = -K(B.immersion,t)) :
    let E := stackFiniteLocallyFree_pullback w Q
    let F := stackFiniteLocallyFree_pullback (𝟙 W.toSchPseudofunctor) N
    let L := stackFiniteLocallyFree_biprod E F
    let X := E.pullback x
    let Y := F.pullback x
    let p := stackFiniteLocallyFree_biprod_fst E F
    let q := stackFiniteLocallyFree_biprod_snd E F
    ∀ (lam : (L.pullback x).dual.obj ⟶ j.conormal.obj)
      (_ : (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans Q a)).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.fst : X ⊞ Y ⟶ X).op).hom ≫ lam =
        (Scheme.Modules.pullback a.base).map (ξ.map C hC) ≫
          @conormalSquareMap _ _ _ _ _ _ _ _ C.closed _ sq)
      (_ : (dualPullbackIsoOfIso g.base _ _ (stackFiniteLocallyFree_trans N g)).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : X ⊞ Y ⟶ Y).op).hom ≫ lam =
        (Scheme.Modules.pullback g.base).map (ν.map B hB) ≫
          @conormalSquareMap _ _ _ _ _ _ _ _ B.closed _ sq')
      (c : I ⊕ J → L.carrier.val.obj (op x))
      (_ : ∀ i, p.val.app (op x) (c (.inl i)) =
        Q.carrier.val.map a.op (Q.carrier.val.map (verticalChartArrow D C ≫ f).op (v i)) ∧
        q.val.app (op x) (c (.inl i)) = 0)
      (_ : ∀ i, p.val.app (op x) (c (.inr i)) = 0 ∧
        q.val.app (op x) (c (.inr i)) = N.carrier.val.map g.op (u i))
      (i : I ⊕ J), ∃ θ : Γ((L.pullback x).dual.obj, ⊤),
        (∀ l, (verticalEvaluation (L.pullback x) S(L,x,c l)).app ⊤ θ =
          if i = l then (1 : Γ(x.base, ⊤)) else 0) ∧ lam.app ⊤ θ = -K(j,s i) := by
  intro E F L X Y p q lam hp hq c hl hr
  refine coneSpecialization_axisFrame E F x j
    (fun i => Q.carrier.val.map a.op (Q.carrier.val.map (verticalChartArrow D C ≫ f).op (v i)))
    (fun i => N.carrier.val.map g.op (u i)) s lam c hl hr ?_ ?_
  · intro i
    obtain ⟨θ,hθ⟩ := hd i
    obtain ⟨t,ht,σ,hσ,hξt⟩ := coneSpecialization_axisVertical D ξ hξ C hC f v r ev i θ hθ
    let P := (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.fst : X ⊞ Y ⟶ X).op).hom
    obtain ⟨z,hz,hval⟩ := coneSpecialization_axisComponent Q a C.immersion j b sq
      (ξ.map C hC) (P ≫ lam) hp
      (fun l => Q.carrier.val.map (verticalChartArrow D C ≫ f).op (v l)) i t ht σ (s (.inl i))
      ((hs i).trans (congrArg (fun d => b.appTop d) hσ.symm)) hξt
    refine ⟨z, fun l => ?_, hval⟩
    have hh := coneSpecialization_axisPullback w Q x
    dsimp only [E, X]
    rw [hh]
    exact hz l
  · intro i
    obtain ⟨θ,hθ,t,ht,hν⟩ := hn i
    let P := (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : X ⊞ Y ⟶ Y).op).hom
    obtain ⟨z,hz,hval⟩ := coneSpecialization_axisComponent N g B.immersion j h sq'
      (ν.map B hB) (P ≫ lam) hq u i θ hθ t (s (.inr i)) ht hν
    refine ⟨z, fun l => ?_, hval⟩
    have hh := coneSpecialization_axisPullback (𝟙 W.toSchPseudofunctor) N x
    dsimp only [F, Y]
    rw [hh]
    exact hz l
end HodgeAtoms.Stack
