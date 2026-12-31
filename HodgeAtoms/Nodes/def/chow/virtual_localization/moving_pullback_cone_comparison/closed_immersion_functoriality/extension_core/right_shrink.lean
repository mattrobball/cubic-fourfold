module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_dual
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.conormal_presents_generators
public import HodgeAtoms.Nodes.def.chow.virtual_localization.stack_conormal_surjection
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped MonoidalCategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack
set_option quotPrecheck false in
local notation "S(" Q "," x "," b ")" =>
  ((Scheme.Modules.pullbackId (x).base).hom.app ((Q).pullback x).obj).app ⊤
    (((Q).pullbackIso x).hom.app (op (Over.mk (𝟙 x))) b)

/-- A Cartesian change of smooth charts transports ideal representatives, their
negative conormal classes under the surjection and the dual frame pairing together. -/
theorem coneSpecialization_rightShrink {F X : StackInGroupoids.{0}}
    {w : StackInGroupoids.Hom F X} {N : StackFiniteLocallyFreeModule F}
    (ν : StackConormalSurjection w N) (B B' : ClosedBaseChangeChart w)
    (sm : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
    (sm' : IsRepresentableWith (HoldsViaSome @Smooth) B'.t)
    (a : B'.u ⟶ B.u) (b : schemePointObject B'.t ⟶ schemePointObject B.t)
    (km : (map w).map a ≫ B.arrow = B'.arrow ≫ b)
    (pj : IsPullback B'.immersion a.base b.base B.immersion)
    {l : ℕ} (c : Fin l → N.carrier.val.obj (op B.u))
    (C : Fin l → N.carrier.val.obj (op B'.u))
    (hc : ∀ i, C i = N.carrier.val.map a.op (c i))
    (θ : Fin l → Γ((N.pullback B.u).dual.obj, ⊤))
    (s : Fin l → Γ(B.immersion.ker.sheaf, ⊤))
    (hν : ∀ i, (ν.map B sm).app ⊤ (θ i) =
      -(Scheme.Modules.Hom.app B.immersion.conormalObjIsoPullbackKer.inv ⊤
        (B.immersion.pullbackSections B.immersion.ker.sheaf ⊤ (s i))))
    (hθ : ∀ i h, (verticalEvaluation (N.pullback B.u) S(N,B.u,c h)).app ⊤ (θ i) =
      if i = h then (1 : Γ(B.u.base, ⊤)) else 0) :
    ∃ (θ' : Fin l → Γ((N.pullback B'.u).dual.obj, ⊤))
      (s' : Fin l → Γ(B'.immersion.ker.sheaf, ⊤)),
      (∀ i, B'.immersion.ker.sheafι.app ⊤ (s' i) =
        b.base.appTop (B.immersion.ker.sheafι.app ⊤ (s i))) ∧
      (∀ i, (ν.map B' sm').app ⊤ (θ' i) =
        -(Scheme.Modules.Hom.app B'.immersion.conormalObjIsoPullbackKer.inv ⊤
          (B'.immersion.pullbackSections B'.immersion.ker.sheaf ⊤ (s' i)))) ∧
      (∀ i h, (verticalEvaluation (N.pullback B'.u) S(N,B'.u,C h)).app ⊤ (θ' i) =
        if i = h then (1 : Γ(B'.u.base, ⊤)) else 0) := by
  choose s' hs' he using fun i => @conormalCartesianMap_app_top _ _ _ _ B.immersion B'.immersion B.closed B'.closed a.base b.base pj (s i)
  let p := (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom
  refine ⟨fun i => p.app ⊤ (a.base.pullbackSections _ ⊤ (θ i)), s', hs', ?_, ?_⟩
  · intro i
    refine (congrArg (fun g => Scheme.Modules.Hom.app g ⊤
      (a.base.pullbackSections (N.pullback B.u).dual.obj ⊤ (θ i)))
      (ν.naturality B' B sm' sm a b km pj).symm).trans ?_
    refine (congrArg (fun z => (@conormalCartesianMap _ _ _ _ B.immersion B'.immersion a.base b.base B.closed B'.closed pj).app ⊤ z)
      (Scheme.Hom.pullbackSections_naturality a.base _ ⊤ (ν.map B sm) (θ i))).trans ?_
    rw [hν, map_neg]
    erw [map_neg, he i]
  · intro i h
    rw [hc]
    refine (coneSpecialization_axisDual N a (θ i) (c h)).trans ?_
    rw [hθ]
    split <;> first | exact map_one a.base.appTop.hom | exact map_zero a.base.appTop.hom
end HodgeAtoms.Stack
