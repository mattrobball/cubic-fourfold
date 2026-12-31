module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_pair
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_pair_of_chart
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing
set_option cleanup.letToHave false

open Opposite TopologicalSpace Order
open scoped Classical

open scoped AlgebraicGeometry

open TauCeti.AlgebraicGeometry.Spaces CochainComplex DerivedCategory HomologicalComplex CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor.CoGrothendieck
-- The module structures on sections require unfolding the chart point projections.
set_option backward.isDefEq.respectTransparency false in
/-- Transport both prescribed frames through pointwise lifts to equations. -/
theorem coneSpecialization_packFrames
    {k : Type} [Field k] {W M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (w : StackOver.Hom W M) (p : StackOver.Hom M B) (q : StackOver.Hom W B)
    {r₁ r₀ c : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (E'' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hE'' : BehrendFantechiConeWitness hW hB q E'' (r₁ + c) r₀)
      (κ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
      (κ'' : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E''.resolution.d (-1) 0) (by decide) ≅ E''.resolution)
    (N : StackFiniteLocallyFreeModule W.X)
    (ν : StackConormalSurjection w.left N)
    (j : (stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N).carrier ⟶ hE''.M₁.carrier)
    (p' : hE''.M₁.carrier ⟶ (stackFiniteLocallyFree_pullback w.left hE.M₁).carrier)
    (η₀ : StackPoints W.X) :
      let Pres : GlobalTwoTermPresentation M.X hM.1 (DerivedCategory.Q.obj E.resolution) :=
        RingedSiteGlobalTwoTermPresentation.mk
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))
          (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
          E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
      let Q := stackFiniteLocallyFree_pullback w.left hE.M₁
      let U := stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N
        ∀ (A : RelativeConeEmbeddingChart p.left) (_ : IsAffine A.U) (_ : IsAffine A.P)
          (_ : AlgebraicGeometry.IsIntegral A.P) (s : A.P ⟶ Spec (.of k))
          (_ : A.toTarget.vcomp B.toBase = schemeStackMap s) (_ : SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s)
          (x : A.U) (_ : StackPoints.ofScheme A.toSource x = stackPointsMap w.left η₀)
          (Z : Scheme.{0}) (_ : IsAffine Z) (t : StackInGroupoids.Hom (schemeStack Z) W.X)
          (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
          (jZ : Z ⟶ A.U) (hjZ : AlgebraicGeometry.IsClosedImmersion jZ)
          (hcZ : AlgebraicGeometry.IsClosedImmersion (jZ ≫ A.i))
          (ov : Stack.ofPresheafHom (yoneda.map (jZ ≫ A.i)) ≫ A.toTarget ≅ t ≫ q.left),
        let V₂ : RelativeConeEmbeddingChart q.left := ⟨Z,t,ht,A.P,A.toTarget,A.smooth,jZ ≫ A.i,hcZ,ov⟩
        letI := A.isClosedImmersion
        ∀ (aZ : (Pseudofunctor.CoGrothendieck.map w.left).obj V₂.point ⟶ A.point) (_hbase : aZ.base = jZ)
          (hc : AlgebraicGeometry.IsClosedImmersion aZ.base)
          (htm : Nonempty (IsTerminal (CostructuredArrow.mk aZ)))
          (_ : IsTwoCartesian t (schemeStackMap jZ) w.left A.toSource)
          (sm : IsRepresentableWith (HoldsViaSome @Smooth) A.toSource)
          (n l : ℕ)
          (b₀ : Module.Basis (Fin n) Γ(A.U, ⊤) (hE.M₁.carrier.val.obj (op A.point)))
          (b₁ : Module.Basis (Fin n) Γ(Z, ⊤) (Q.carrier.val.obj (op V₂.point)))
          (c₀ : Module.Basis (Fin l) Γ(Z, ⊤) (U.carrier.val.obj (op V₂.point)))
          (a₁ : Module.Basis (Fin n ⊕ Fin l) Γ(Z, ⊤) (hE''.M₁.carrier.val.obj (op V₂.point)))
          (v : Fin n → Γ(A.i.ker.sheaf, ⊤)) (t₂ : Fin n ⊕ Fin l → Γ((jZ ≫ A.i).ker.sheaf, ⊤))
          (v₂ : Fin l → Γ(aZ.base.ker.sheaf, ⊤)) (θ : Fin l → Γ((N.pullback V₂.point).dual.obj, ⊤)),
        let C : ClosedBaseChangeChart w.left := ⟨A.U,A.toSource,V₂.point,aZ,hc,htm⟩
        let idx := (finSumFinEquiv (m := n) (n := l)).symm
        let α := fun i => A.i.ker.sheafι.app ⊤ (v i)
        let β := fun i => V₂.i.ker.sheafι.app ⊤ (t₂ (.inr i))
        ∀ (w₁ : Fin n → Γ(A.i.conormal.obj, ⊤))
          (u : Fin n ⊕ Fin l → Γ(V₂.i.conormal.obj, ⊤)),
          (∀ k, w₁ k = Scheme.Modules.Hom.app A.i.conormalObjIsoPullbackKer.inv ⊤
            (A.i.pullbackSections A.i.ker.sheaf ⊤ (v k))) →
          (∀ k, u k = Scheme.Modules.Hom.app V₂.i.conormalObjIsoPullbackKer.inv ⊤
            (V₂.i.pullbackSections V₂.i.ker.sheaf ⊤ (t₂ k))) →
        let w₂ := fun k => u (idx k)
        0 ≤ b + (r₀ : ℤ) →
        Submodule.span Γ(A.U, ⊤) (Set.range w₁) = ⊤ →
        Submodule.span Γ(Z, ⊤) (Set.range u) = ⊤ →
        (∀ i, V₂.i.ker.sheafι.app ⊤ (t₂ (.inl i)) = α i) →
        (∀ i, aZ.base.ker.sheafι.app ⊤ (v₂ i) = A.i.appTop (β i)) →
        (∀ i, (ν.map C sm).app ⊤ (θ i) = -(Scheme.Modules.Hom.app aZ.base.conormalObjIsoPullbackKer.inv ⊤
          (aZ.base.pullbackSections aZ.base.ker.sheaf ⊤ (v₂ i)))) →
        (∀ i, (eqToHom (stackFiniteLocallyFree_pullback_carrier_val w.left hE.M₁)).app (op V₂.point) (b₁ i) =
          hE.M₁.carrier.val.map aZ.op (b₀ i)) →
        (∀ {z : W.X.toSchPseudofunctor.CoGrothendieck} (g : z ⟶ V₂.point),
          (∀ i, p'.val.app (op z) (hE''.M₁.carrier.val.map g.op (a₁ (.inl i))) = Q.carrier.val.map g.op (b₁ i)) ∧
          ∀ i, hE''.M₁.carrier.val.map g.op (a₁ (.inr i)) = j.val.app (op z) (U.carrier.val.map g.op (c₀ i))) →
        (∀ i h,
          let u := ((Scheme.Modules.pullbackId Z).hom.app (N.pullback V₂.point).obj).app ⊤
              ((N.pullbackIso V₂.point).hom.app (op (Over.mk (𝟙 V₂.point))) (c₀ h))
          (verticalEvaluation (N.pullback V₂.point) u).app ⊤ (θ i) = if i = h then (1 : Γ(Z, ⊤)) else 0) →
        IsConormalFrame hM.1 hB.1 E.presentation (E.resolution.d (-1) 0)
          ((DerivedCategory.Q.mapIso κ).hom ≫ E.morphism) hE.M₁ hE.dualIso₁ A (fun i => w₁ i) (fun i => b₀ i) →
        (∃ (atlas : SmoothAtlas B.X.toSchPseudofunctor) (Ω : QuasicoherentSheaf A.U)
          (diff : A.i.conormal.obj ⟶ Ω.obj),
          IsChartCotangentDifferential hB.1 atlas A Ω.obj diff ∧
        ∀ (z : M.X.toSchPseudofunctor.CoGrothendieck) (ψ : z ⟶ A.point) [IsAffine z.base],
          let T := Over.mk (A.pointBase ψ)
          let O := (ringCatSheaf (StackBigFlatSite.structureSheaf M.X.toSchPseudofunctor M.X.isGroupoid)).obj.obj (op z)
          let F := fun u : Fin (n) → Γ(T.left, ⊤) => ∑ i, (show O from u i) •
            (show hE.M₁.carrier.val.obj (op z) from hE.M₁.carrier.val.map ψ.op (b₀ i))
          ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj Ω.obj ⟶ (MonoidalCategory.tensorUnit (C := T.left.Modules)),
            hE.δ.val.app (op z) b = F (fun i =>
              ((Scheme.Modules.pullback T.hom).map diff ≫ v).app ⊤
                (T.hom.pullbackSections A.i.conormal.obj ⊤ (w₁ i)))) →
        IsConormalFrame hW.1 hB.1 E''.presentation (E''.resolution.d (-1) 0)
          ((DerivedCategory.Q.mapIso κ'').hom ≫ E''.morphism) hE''.M₁ hE''.dualIso₁ V₂ (fun i => w₂ i) (fun i => a₁ (idx i)) →
        (∃ (atlas : SmoothAtlas B.X.toSchPseudofunctor) (Ω : QuasicoherentSheaf V₂.U)
          (diff : V₂.i.conormal.obj ⟶ Ω.obj),
          IsChartCotangentDifferential hB.1 atlas V₂ Ω.obj diff ∧
        ∀ (z : W.X.toSchPseudofunctor.CoGrothendieck) (ψ : z ⟶ V₂.point) [IsAffine z.base],
          let T := Over.mk (V₂.pointBase ψ)
          let O := (ringCatSheaf (StackBigFlatSite.structureSheaf W.X.toSchPseudofunctor W.X.isGroupoid)).obj.obj (op z)
          let F := fun u : Fin (n+l) → Γ(T.left, ⊤) => ∑ i, (show O from u i) •
            (show hE''.M₁.carrier.val.obj (op z) from hE''.M₁.carrier.val.map ψ.op (a₁ (idx i)))
          ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj Ω.obj ⟶ (MonoidalCategory.tensorUnit (C := T.left.Modules)),
            hE''.δ.val.app (op z) b = F (fun i =>
              ((Scheme.Modules.pullback T.hom).map diff ≫ v).app ⊤
                (T.hom.pullbackSections V₂.i.conormal.obj ⊤ (w₂ i)))) →
        let Z₀ := (normalSheafChartEtaleObject A).object
        ∀ (y : Fin n → Pres.neg.val.obj (op Z₀))
          (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor hE.M₁.carrier Z₀)),
          (∀ i, (ub i).1 (Functor.elementsMk Z₀.V.obj (op A.U) (𝟙 A.U)) = b₀ i) →
          (∀ i h, evaluateSheafDualSection (structureSheafCommRing M.X.toSchPseudofunctor) Pres.neg Z₀
            (y h) (hE.dualIso₁.hom.val.app (op Z₀) (stackFiniteLocallyFree_toEtaleSection hE.M₁ (op Z₀) (ub i))) =
              if i = h then 1 else 0) →
      (
      let R := structureSheafCommRing M.X.toSchPseudofunctor
      let Z₀ := (normalSheafChartEtaleObject A).object
      let hU : IsDeligneMumford (schemeStack A.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A.U)
      let hP : IsDeligneMumford (schemeStack A.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A.P)
      let RU := structureSheafCommRing (schemeStack A.U).toSchPseudofunctor
      let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism A.toSource hM.1 hU
      let pull : DifferentialStackModules M.X ⥤ SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack A.U).toSchPseudofunctor)) := Sheaf.modulePullback R RU η
      let D := dmStackDerivedPullback A.toSource hM.1 hU
      letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
      let trivialChart := ((schemeEtaleComparisonFunctor A.U).obj (Scheme.Etale.mk (𝟙 A.U))).object
      let opensSite := zariskiRestrictionSiteFunctor (schemeStack A.U).toSchPseudofunctor A.U trivialChart.v trivialChart.isEtale
      let opens : A.U.Opens ≌ AsSmall.{1} A.U.Opens := AsSmall.equiv
      let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism A.U
      let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
      ∃ (F₁ : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack A.U).toSchPseudofunctor)))
        (modelM : uliftModulePresheaf.{1} A.U.ringCatSheaf.obj ((Scheme.Modules.pullback A.i).obj A.i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf A.U F₁)
        (IP : RelativeDmCotangentPresentation (schemeStackMap A.i))
        (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (IP.cotangentObject hU hP.isAlgebraicStack) ≅
          ((DerivedCategory.singleFunctor _ 0).obj F₁)⟦(1 : ℤ)⟧)
        (γ : pull.obj Pres.neg ⟶ F₁)
        (pt : (sectionPairPresheaf A.toSource Z₀ hM.1 hU).obj (op (opensSite.obj ⊤))),
        Epi γ ∧ isChartConormalEnd A.i IP F₁ modelM closed ∧
        RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
          (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) Pres.differential (by decide)) F₁
          (D.map (Pres.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hM.1 hU hB.1 hP.isAlgebraicStack p.left (schemeStackMap A.i)
            A.toSource A.toTarget A.overTarget.symm E.presentation IP).val ≫ conormalTruncationMap closed)
          (pull.map (doubleXIso₀ Pres.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
        (∃ f : ((sliceChartFunctor hM.1 Z₀).obj (opensSite.obj ⊤)).left ⟶ Z₀,
          f = ((sliceChartFunctor hM.1 Z₀).obj (opensSite.obj ⊤)).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
          ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
            HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
              (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) ∧
        (∀ k, γ.val.app (op (opensSite.obj ⊤))
            (etaleSectionPullbackPub A.toSource hM.1 hU Pres.neg Z₀ (opensSite.obj ⊤) pt (y k)) =
          (uD.hom.app F₁).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
            (letI := A.isClosedImmersion; Scheme.Modules.Hom.app A.i.conormalObjIsoPullbackKer.hom ⊤ (w₁ k))))))
        → ConeSpecializationFramePair hW hM hB w p q E hE E'' hE'' κ κ'' N ν j p' η₀ := by
  refine fun A haU haP hin s hbs hdim x hxA Z hza τZ hτZ iZ hiZ hcZ ov
    aZ hbase hclos termZ cartZ sm n l b₀ b₁ c₀ a₁ v t₂ v₂ θ w₁ u hv ht => ?_
  have e₁ := funext hv
  have e₂ := funext ht
  subst w₁ u
  refine fun hpos span₀ span₂ hfirst hsecond hν hb₁ hn₁ heval frame tan frame₂ tan₂ y ub hub hpair rep => ?_
  refine coneSpecialization_framePairOfChart hW hM hB w p q E hE E'' hE'' κ κ'' N ν j p' η₀
    A haU haP hin s hbs hdim x hxA Z hza τZ hτZ iZ hiZ hcZ ov ?_
  refine ⟨aZ,hbase,hclos,termZ,cartZ,sm,n,l,b₀,b₁,c₀,a₁,v,t₂,v₂,θ,?_⟩
  refine ⟨hpos,span₀,span₂,hfirst,hsecond,hν,hb₁,@hn₁,heval,?_⟩
  exact ⟨frame,tan,frame₂,tan₂,⟨⟨y,ub,hub,hpair,rep⟩⟩⟩
end HodgeAtoms
