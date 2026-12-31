module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_component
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

theorem coneSpecialization_axisFrame {W : StackInGroupoids.{0}}
    (E F : StackFiniteLocallyFreeModule W) (x : W.toSchPseudofunctor.CoGrothendieck)
    {T : Scheme.{0}} (j : x.base ⟶ T) [AlgebraicGeometry.IsClosedImmersion j]
    {I J : Type} (v : I → E.carrier.val.obj (op x)) (u : J → F.carrier.val.obj (op x))
    (s : I ⊕ J → Γ(j.ker.sheaf, ⊤)) :
    let L := stackFiniteLocallyFree_biprod E F
    let X := E.pullback x
    let Y := F.pullback x
    let p := stackFiniteLocallyFree_biprod_fst E F
    let q := stackFiniteLocallyFree_biprod_snd E F
    let P := (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.fst : X ⊞ Y ⟶ X).op).hom
    let R := (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : X ⊞ Y ⟶ Y).op).hom
    ∀ (lam : (L.pullback x).dual.obj ⟶ j.conormal.obj)
      (c : I ⊕ J → L.carrier.val.obj (op x))
      (_ : ∀ i, p.val.app (op x) (c (.inl i)) = v i ∧ q.val.app (op x) (c (.inl i)) = 0)
      (_ : ∀ i, p.val.app (op x) (c (.inr i)) = 0 ∧ q.val.app (op x) (c (.inr i)) = u i)
      (_ : ∀ i, ∃ z : Γ(X.dual.obj, ⊤),
        (∀ l, (verticalEvaluation X S(E,x,v l)).app ⊤ z =
          if i = l then (1 : Γ(x.base, ⊤)) else 0) ∧ (P ≫ lam).app ⊤ z = -K(j,s (.inl i)))
      (_ : ∀ i, ∃ z : Γ(Y.dual.obj, ⊤),
        (∀ l, (verticalEvaluation Y S(F,x,u l)).app ⊤ z =
          if i = l then (1 : Γ(x.base, ⊤)) else 0) ∧ (R ≫ lam).app ⊤ z = -K(j,s (.inr i)))
      (i : I ⊕ J), ∃ θ : Γ((L.pullback x).dual.obj, ⊤),
        (∀ l, (verticalEvaluation (L.pullback x) S(L,x,c l)).app ⊤ θ =
          if i = l then (1 : Γ(x.base, ⊤)) else 0) ∧ lam.app ⊤ θ = -K(j,s i) := by
  intro L X Y p q P R lam c hl hr hv hu i
  cases i with
  | inl i =>
    obtain ⟨z,hz,hval⟩ := hv i
    refine ⟨P.app ⊤ z, fun l => ?_, hval⟩
    have pair := coneSpecialization_axisBiprod E F x (c l)
    dsimp only at pair
    have hit := pair.1 z
    dsimp only [P, R, L, X, Y]
    rw [hit]
    cases l with
    | inl l =>
      rw [(hl l).1]
      simpa only [Sum.inl.injEq] using hz l
    | inr l =>
      rw [(hr l).1, verticalEvaluation_apply]
      have hzero : S(E,x,0) = 0 := by
        have hh := ((E.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))).hom.map_zero
        refine (congrArg (fun z => ((Scheme.Modules.pullbackId x.base).hom.app (E.pullback x).obj).app ⊤ z) hh).trans ?_
        exact map_zero _
      rw [hzero, map_zero]
      simp only [reduceCtorEq, ite_false]
  | inr i =>
    obtain ⟨z,hz,hval⟩ := hu i
    refine ⟨R.app ⊤ z, fun l => ?_, hval⟩
    have pair := coneSpecialization_axisBiprod E F x (c l)
    dsimp only at pair
    have hit := pair.2 z
    dsimp only [P, R, L, X, Y]
    rw [hit]
    cases l with
    | inl l =>
      rw [(hl l).2, verticalEvaluation_apply]
      have hzero : S(F,x,0) = 0 := by
        have hh := ((F.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))).hom.map_zero
        refine (congrArg (fun z => ((Scheme.Modules.pullbackId x.base).hom.app (F.pullback x).obj).app ⊤ z) hh).trans ?_
        exact map_zero _
      rw [hzero, map_zero]
      simp only [reduceCtorEq, ite_false]
    | inr l =>
      rw [(hr l).2]
      simpa only [Sum.inr.injEq] using hz l
end HodgeAtoms.Stack
