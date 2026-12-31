module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.pair_base.api
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.left_evaluation
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_class
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_lifts
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_image
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.right_equation
public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms

theorem coneSpecialization_chartFrameLifts {F X S : StackInGroupoids.{0}}
    {i : StackInGroupoids.Hom F X} {p : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom F S}
    {e : i ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {N : StackFiniteLocallyFreeModule F} (Q : StackConormalSurjection i N)
    {P : DifferentialStackModules F}
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P)
    (l : P ⟶ dmConormalModule i hX hF)
    (hp : ConormalSurjectionPresents Q ((ε ≪≫ (⟨-𝟙 P, -𝟙 P, by simp, by simp⟩ : P ≅ P)).hom ≫ l))
    {W : RelativeConeEmbeddingChart p} [IsAffine W.U] [IsAffine W.P]
    {Z : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack Z) F)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (j : Z ⟶ W.U) [AlgebraicGeometry.IsClosedImmersion j]
    (hc : AlgebraicGeometry.IsClosedImmersion (j ≫ W.i))
    (ov : Stack.ofPresheafHom (yoneda.map (j ≫ W.i)) ≫ W.toTarget ≅ t ≫ q) :
    let V : RelativeConeEmbeddingChart q := ⟨Z,t,ht,W.P,W.toTarget,W.smooth,j ≫ W.i,hc,ov⟩
    ∀ (sq : EmbeddingChartMorphism (g := i) (i := 𝟙 S.toSchPseudofunctor) e W V),
    sq.h = j → sq.r = 𝟙 W.P →
    IsTwoCartesianWithCell i W.toSource V.toSource (schemeStackMap sq.h) sq.c₁ →
    ∀ (hb : AlgebraicGeometry.IsClosedImmersion sq.pointMap.base),
    ∀ hm : Nonempty (IsTerminal (CostructuredArrow.mk sq.pointMap)),
    let U := normalSheafChartEtaleObject V
    let T := normalSheafChartEtaleObject W
    let B : ClosedBaseChangeChart i := ⟨W.U,W.toSource,V.point,sq.pointMap,hb,hm⟩
    let sm := isRepresentableWith_smooth_of_etale W.etale
    let D := stackFiniteLocallyFree_dual N
    let pt := Functor.elementsMk U.object.V.obj (op V.U) (𝟙 V.U)
    let a : ((sectionPairFunctor i hX hF).obj T.object).obj.obj (op U.object) :=
      ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
    letI := W.isClosedImmersion
    letI := V.isClosedImmersion
    ∀ {n m : ℕ} (w : Fin n → Γ(W.i.conormal.obj, ⊤))
      (u : Fin n ⊕ Fin m → Γ(V.i.conormal.obj, ⊤))
      (v : Fin m → P.val.obj (op U.object)) (θ : Fin m → Γ((N.pullback V.point).dual.obj, ⊤))
      (s : Fin m → ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier U.object)),
      (∀ k, u (.inl k) = sq.conormalSection (w k)) →
      (∀ k, ε.inv.val.app (op U.object) (v k) = stackFiniteLocallyFree_toEtaleSection D (op U.object) (s k)) →
      (∀ k, ((D.pullbackIso V.point).hom.app (op (Over.mk (𝟙 V.point)))).hom ((s k).1 pt) =
        Scheme.Hom.pullbackSections (𝟙 V.point.base) (N.pullback V.point).dual.obj ⊤ (θ k)) →
      (∀ k (lift : Γ(V.i.ker.sheaf, ⊤)), u (.inr k) =
        Scheme.Modules.Hom.app V.i.conormalObjIsoPullbackKer.inv ⊤ (V.i.pullbackSections V.i.ker.sheaf ⊤ lift) →
        ∀ b σ : Γ(sq.h.ker.sheaf, ⊤), sq.h.ker.sheafι.app ⊤ b = W.i.appTop (V.i.ker.sheafι.app ⊤ lift) →
        ∀ z : (cotangentKernelInSourceRing.{1}
          (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op U.object),
          dmConormalKernelInclusion i hX hF U.object z =
            dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
              (dmChartFunction T (sq.h.ker.sheafι.app ⊤ σ)) →
          l.val.app (op U.object) (v k) = dmConormalClass i hX hF U.object z →
          sq.h.pullbackSections sq.h.ker.sheaf ⊤ b = sq.h.pullbackSections sq.h.ker.sheaf ⊤ σ) →
    ∃ (r : Fin n → Γ(W.i.ker.sheaf, ⊤)) (d : Fin n ⊕ Fin m → Γ(V.i.ker.sheaf, ⊤))
      (b : Fin m → Γ(sq.pointMap.base.ker.sheaf, ⊤)),
      (∀ k, w k = Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.inv ⊤ (W.i.pullbackSections W.i.ker.sheaf ⊤ (r k))) ∧
      (∀ k, u k = Scheme.Modules.Hom.app V.i.conormalObjIsoPullbackKer.inv ⊤
        (V.i.pullbackSections V.i.ker.sheaf ⊤ (d k))) ∧
      (∀ k, V.i.ker.sheafι.app ⊤ (d (.inl k)) = W.i.ker.sheafι.app ⊤ (r k)) ∧
      (∀ k, sq.pointMap.base.ker.sheafι.app ⊤ (b k) = W.i.appTop (V.i.ker.sheafι.app ⊤ (d (.inr k)))) ∧
      (∀ k, (Q.map B sm).app ⊤ (θ k) = -(Scheme.Modules.Hom.app sq.pointMap.base.conormalObjIsoPullbackKer.inv ⊤
        (sq.pointMap.base.pullbackSections sq.pointMap.base.ker.sheaf ⊤ (b k)))) := by
  intro V sq hj hr cart hb hm U T B sm D pt a n m w u v θ s left hs hθ test
  have := W.isClosedImmersion
  have := V.isClosedImmersion
  refine (coneSpecialization_nestedLifts W.i j w u ?_).elim fun r zz =>
    zz.elim fun d zz => zz.elim fun b zz => zz.elim fun hw zz =>
    zz.elim fun hu zz => zz.elim fun hfirst hsecond => ?_
  · intro k x y hx hy
    rw [left, hx]
    apply coneSpecialization_conormalImage (W := W) (W' := V) sq x y
    rw [hr, Scheme.Hom.id_appTop]
    exact hy
  have ch := (coneSpecialization_chartClass (hF := hF) (hX := hX) (W := W) (V := V)
    Q ε l hp sq cart hb hm).2
  let R (k : Fin m) (x : Γ(W.U, ⊤)) := ∃ z : (cotangentKernelInSourceRing.{1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op U.object),
      dmConormalKernelInclusion i hX hF U.object z =
        dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a) (dmChartFunction T x) ∧
      l.val.app (op U.object) (v k) = dmConormalClass i hX hF U.object z
  have mk := fun k => coneSpecialization_rightEquation sq.pointMap_base hj _ (b k) (hsecond k)
    ((Q.map B sm).app ⊤ (θ k)) (R k)
    (by obtain ⟨σ,z,he,hi,hl⟩ := ch (v k) (θ k) (s k) (hs k) (hθ k)
        exact ⟨σ,he,z,hi,hl⟩)
    (fun x σ hx ⟨z,hi,hl⟩ => test k _ (hu (.inr k)) x σ hx z hi hl)
  choose c hc he using mk
  exact ⟨r,d,c,hw,hu,hfirst,hc,he⟩
end HodgeAtoms
