module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.quotient_square
public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_rightClass {F X : StackInGroupoids.{0}} {i : StackInGroupoids.Hom F X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {N : StackFiniteLocallyFreeModule F} (Q : StackConormalSurjection i N)
    {P : DifferentialStackModules F}
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P)
    (l : P ⟶ dmConormalModule i hX hF)
    (hp : ConormalSurjectionPresents Q ((ε ≪≫ (⟨-𝟙 P, -𝟙 P, by simp, by simp⟩ : P ≅ P)).hom ≫ l)) :
      ∀ (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)) (_ : IsDmCartesianChart c)
        (hc : AlgebraicGeometry.IsClosedImmersion c.schemeMap),
        let φ : StackInGroupoids.Hom (ofAlgSpace c.source.object.V) (ofAlgSpace c.target.object.V) :=
          HodgeAtoms.Stack.ofPresheafHom c.square.1.hom
        let y : Pseudofunctor.CoGrothendieck (ofAlgSpace c.source.object.V).toSchPseudofunctor :=
          schemePointObject (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)
        let j : c.source.object.V.obj.Elements := Functor.elementsMk _ (op c.source.U)
          (c.source.chart.inv.hom.app (op c.source.U) (𝟙 c.source.U))
        let y₂ : Pseudofunctor.CoGrothendieck (ofAlgSpace c.target.object.V).toSchPseudofunctor :=
          schemePointObject (T := c.target.U) (ofPresheafHom c.target.chart.inv.hom)
        let x := (Pseudofunctor.CoGrothendieck.map c.source.object.v).obj y
        ∀ (e : (Pseudofunctor.CoGrothendieck.map φ).obj y ⟶ y₂) (_ : e.base = c.schemeMap)
          (A : ClosedBaseChangeChart i) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t) (a : x ⟶ A.u)
          (b : (Pseudofunctor.CoGrothendieck.map c.target.object.v).obj (y₂) ⟶ schemePointObject A.t)
          (_ : (Pseudofunctor.CoGrothendieck.map i).map a ≫ A.arrow =
            squareCellComponent c.source.object.v i φ c.target.object.v c.square.2.symm y ≫
              (Pseudofunctor.CoGrothendieck.map c.target.object.v).map e ≫ b)
          (sq : IsPullback c.schemeMap (show c.source.U ⟶ A.u.base from a.base)
            (show c.target.U ⟶ A.T from b.base) A.immersion),
          let D := stackFiniteLocallyFree_dual N
          let E : FiniteLocallyFreeSheaf c.source.U := N.pullback x
          let qc : E.dual.obj ⟶ c.schemeMap.conormal.obj :=
            (dualPullbackIsoOfIso (show c.source.U ⟶ A.u.base from a.base) (N.pullback A.u) E
              (stackFiniteLocallyFree_trans N a)).inv ≫
              (Scheme.Modules.pullback (show c.source.U ⟶ A.u.base from a.base)).map (Q.map A hA) ≫
              @conormalCartesianMap A.u.base c.source.U A.T c.target.U A.immersion c.schemeMap
                a.base b.base A.closed hc sq
          let I := c.schemeMap.ker.sheaf
          ∀ (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier c.source.object))
            (z : Γ(E.dual.obj, ⊤)) (σ : Γ(I, ⊤))
            (w : (cotangentKernelInSourceRing.{1}
              (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op c.source.object)),
            ((D.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))).hom
                (show D.carrier.val.obj (op x) from
                  (show D.carrier.val.obj (op (etaleElemToCoGroth c.source.object
                    j)) from s.1 j)) =
              Scheme.Hom.pullbackSections (𝟙 c.source.U) E.dual.obj ⊤ z →
            qc.app ⊤ z = -(
              Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
                (Scheme.Hom.pullbackSections c.schemeMap I ⊤ σ)) →
            dmConormalKernelInclusion i hX hF c.source.object w =
              dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF c.square)
                (dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ σ)) →
            ∀ v : P.val.obj (op c.source.object),
              ε.inv.val.app (op c.source.object) v =
                stackFiniteLocallyFree_toEtaleSection D (op c.source.object) s →
              l.val.app (op c.source.object) v = dmConormalClass i hX hF c.source.object w := by
  intro c hcart hc φ y j y₂ x e he A hA a b hab sq D E qc I s z σ w hs hz hw v hv
  let V := op c.source.object
  have hn : stackFiniteLocallyFree_toEtaleSection D V (-s) =
      -stackFiniteLocallyFree_toEtaleSection D V s := by
    let t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier V.unop) →+
        (stackFiniteLocallyFree_toEtale D).val.obj V :=
      AddMonoidHom.mk' (stackFiniteLocallyFree_toEtaleSection D V)
        (stackFiniteLocallyFree_toEtaleSection_add D V)
    exact t.map_neg s
  have hz' : qc.app ⊤ (-z) =
      Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
        (Scheme.Hom.pullbackSections c.schemeMap I ⊤ σ) := by
    rw [← neg_eq_iff_eq_neg.mpr hz]
    exact map_neg (qc.app ⊤).hom z
  have h := (conormalSurjectionPresents_iff Q _).mp hp c hcart hc e he A hA a b hab sq
    (-s) (-z) σ w (by
      change ((D.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))).hom (-(s.1 j)) = _
      rw [map_neg,hs,map_neg])
  have h := (show _ from h (by
    dsimp only [qc,E,I,x,y] at hz'
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact hz') hw)
  have hv' : ε.hom.val.app V (ε.inv.val.app V v) = v :=
    congrArg (fun a : P ⟶ P => a.val.app V v) ε.inv_hom_id
  change l.val.app V (- (ε.hom.val.app V (stackFiniteLocallyFree_toEtaleSection D V (-s)))) = _ at h
  have hneg : ε.hom.val.app V (- (ε.inv.val.app V v)) = -v :=
    (map_neg (ε.hom.val.app V).hom (ε.inv.val.app V v)).trans (congrArg Neg.neg hv')
  rw [hn,← hv,hneg,neg_neg] at h
  exact h

end HodgeAtoms
