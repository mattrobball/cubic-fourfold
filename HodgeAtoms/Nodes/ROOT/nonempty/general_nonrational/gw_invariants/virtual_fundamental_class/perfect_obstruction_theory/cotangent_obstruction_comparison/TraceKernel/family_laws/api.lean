module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.recovered_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.natural_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false


local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)



open TauCeti.SheafOfModules (ringCatSheaf)

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
local notation "Oet[" X "]" => TauCeti.SheafOfModules.ringCatSheaf (Ret[X])
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Apply coefficient naturality with additive equivalences and the component isomorphisms. -/
theorem dmTraceKernel_natural_equiv_at
    {M X D Y : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hT : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom X M) (t : StackInGroupoids.Hom D X)
    (f : StackInGroupoids.Hom D Y) (TY : DifferentialStackModules Y)
    (E : Der[M]) (A : Der[D])
    (k : A ⟶ (dmStackDerivedPullback t hT hD).obj ((dmStackDerivedPullback g hM hT).obj E)) :
      let W := dmModulePullbackObj hY hD f TY
      let V := (DerivedCategory.singleFunctor (DifferentialStackModules D) 0).obj W
      let L := dmStackDerivedPullback t hT hD
      let Lg := dmStackDerivedPullback g hM hT
      let G := modulePullback (Ret[X]) (Ret[D]) (inducedEtaleRingedToposMorphism t hT hD)
      ∀ (pair : ExactPairing V A)
        (c : ∀ i : ℤ, (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i) ⋙ L) ⋙ tensorLeft V ≅
          G ⋙ tensorLeft W ⋙ DerivedCategory.singleFunctor (DifferentialStackModules D) (-i))
        (ε : ∀ J : DifferentialStackModules X, J.IsQuasicoherent → ∀ i : ℤ,
          dmExtGroup hM hT g E J i ≃+ dmCohomGroup hY hT hD f t TY J i),
      (∀ (J : DifferentialStackModules X) (hJ : J.IsQuasicoherent) (i : ℤ),
        let B := (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i)).obj J
        let Z := (DerivedCategory.singleFunctor (DifferentialStackModules D) (-i)).obj
          (dmModulePullbackObj hY hD f TY ⊗ dmModulePullbackObj hT hD t J)
        letI : ExactPairing V A := pair
        ∀ x : Lg.obj E ⟶ B, (ε J hJ i) x =
          (show 𝟙_ Der[D] ⟶ Z from tensorLeftHomEquiv (𝟙_ Der[D]) V A (L.obj B)
            ((ρ_ A).hom ≫ k ≫ L.map x) ≫ ((c i).app J).hom)) →
      ∀ (J J' : DifferentialStackModules X) (hJ : J.IsQuasicoherent) (hJ' : J'.IsQuasicoherent)
        (α : J ⟶ J') (i : ℤ) (x : dmExtGroup hM hT g E J i),
        (ε J' hJ' i).toFun (show dmExtGroup hM hT g E J' i
            from x ≫ (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i)).map α) =
          (show dmCohomGroup hY hT hD f t TY J' i from
            (ε J hJ i).toFun x ≫ (DerivedCategory.singleFunctor
              (DifferentialStackModules D) (-i)).map
                (𝟙 (dmModulePullbackObj hY hD f TY) ⊗ₘ
                  (modulePullback (Ret[X]) (Ret[D])
                    (inducedEtaleRingedToposMorphism t hT hD)).map α)) := by
  intro W V L Lg G pair c ε ha J J' hJ hJ' α i
  exact dmTraceKernel_natural_at hM hT hD hY g t f TY E A k pair i (c i)
    (fun N hN => (ε N hN i).toFun) (fun N hN => ha N hN i) J J' hJ hJ' α

/-- The kernel formula forces coefficient naturality. Given affine change of
base and positive cohomological vanishing, it yields all family laws. -/
theorem dmTraceKernel_family_laws
    {S : Scheme.{0}} (moduli : StackOver S) {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford moduli.X)
    (hY : IsDeligneMumford Y')
    (Ω TY : DifferentialStackModules Y') (E : Der[moduli.X])
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) TY)
    [pairY : ExactPairing ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY)
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω)]
    (hc : hasAffineNodalSchemeCharts π)
    (k : (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
      (dmModulePullbackObj hY hU F Ω) ⟶ (dmStackDerivedPullback π hM hU).obj E)
    (a : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU hY E TY)
    (h : IsTraceKernelFamily moduli π F hU hM hY Ω TY E hΩ hTY hc k a) :
  let isQcoh (X : Scheme.{0}) (J : DifferentialStackModules (schemeStack X)) : Prop :=
    SheafOfModules.isQuasicoherent (Oet[schemeStack X]) J
  let POf (T : Over S) (g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X) :
      StackInGroupoids.{0} :=
    twoFibreProductStack π g'
  let rOf (T : Over S) (g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X) :
      StackInGroupoids.Hom (POf T g') U :=
    TauCeti.Stack.twoFiberProduct.fst.{1, 0} π g'
  let fOf (T : Over S) (g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X) :
      StackInGroupoids.Hom (POf T g') Y' :=
    (rOf T g').vcomp F
  let πOf (T : Over S) (g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X) :
      StackInGroupoids.Hom (POf T g') (schemeStack T.left) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} π g'
  let hPOf (T : Over S) (g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X) :
      IsDeligneMumford (POf T g') :=
    dmStackFibreProduct_isDeligneMumford π g' hU hM
      (schemeStack_isDeligneMumford T.left)
  (∀ (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli)
    (J : DifferentialStackModules (schemeStack T.left)) (_ : J.IsQuasicoherent)
    (i : ℤ), 1 < i → ∀ z : dmCohomGroup hY (schemeStack_isDeligneMumford T.left)
      (hPOf T g.left) (fOf T g.left) (πOf T g.left) TY J i, z = 0) →
      (∀ (T₁ T : Over S) [IsAffine T₁.left] [IsAffine T.left]
        (u : T₁ ⟶ T) (g : StackOver.Hom (schemeOverStack T) moduli)
        (J : DifferentialStackModules (schemeStack T.left))
        (hJ : isQcoh T.left J) (i : ℤ),
        let T' := schemeStack T.left
        let T₁' := schemeStack T₁.left
        let u' : StackInGroupoids.Hom T₁' T' := schemeStackMap u.left
        let g' : StackInGroupoids.Hom T' moduli.X := g.left
        let g₁' : StackInGroupoids.Hom T₁' moduli.X := u'.vcomp g'
        let g₁ : StackOver.Hom (schemeOverStack T₁) moduli :=
          Over.homMk g₁' (by
              change (u'.vcomp g').vcomp moduli.toBase =
                (schemeStackMap T₁.hom).vcomp
                  (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
              have h0 : (schemeStackMap T₁.hom).vcomp
                  (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) =
                  schemeStackMap T₁.hom :=
                stackInGroupoidsCategory.comp_id (schemeStackMap T₁.hom)
              have h1 : (u'.vcomp g').vcomp moduli.toBase = u'.vcomp (g'.vcomp moduli.toBase) :=
                stackInGroupoidsCategory.assoc u' g' moduli.toBase
              have h2 : g'.vcomp moduli.toBase = schemeStackMap T.hom := Over.w g
              rw [h0, h1, h2, ← schemeStackMap_comp_eq, Over.w u])
        let hT := schemeStack_isDeligneMumford T.left
        let hT₁ := schemeStack_isDeligneMumford T₁.left
        let uJ : DifferentialStackModules T₁' := dmModulePullbackObj hT hT₁ u' J
        ∃ huJ : isQcoh T₁.left uJ,
          ∀ (v : StackInGroupoids.Hom (POf T₁ g₁') (POf T g'))
            (er : Cell(POf T₁ g₁', U; v.vcomp (rOf T g'), rOf T₁ g₁'))
            (eπ : Cell(POf T₁ g₁', T'; v.vcomp (πOf T g'), (πOf T₁ g₁').vcomp u')),
            Bicategory.whiskerRight (B := SchPseudofunctor.{0}) er.hom π ≫
                (twoFibreProductComm.{0, 1} π g₁').hom ≫
                (Pseudofunctor.StrongTrans.associator (πOf T₁ g₁') u' g').inv =
              (Pseudofunctor.StrongTrans.associator v (rOf T g') π).hom ≫
                Bicategory.whiskerLeft (B := SchPseudofunctor.{0}) v
                  (twoFibreProductComm.{0, 1} π g').hom ≫
                (Pseudofunctor.StrongTrans.associator v (πOf T g') g').inv ≫
                Bicategory.whiskerRight (B := SchPseudofunctor.{0}) eπ.hom g' →
            let ef : Cell(POf T₁ g₁', Y'; v.vcomp (fOf T g'), fOf T₁ g₁') :=
              (Pseudofunctor.StrongTrans.associator v (rOf T g') F).symm ≪≫
                Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) er F
            ∀ x : dmExtGroup hM hT g' E J i,
              (a.equivAt T₁ g₁ uJ huJ i).toFun (dmExtBaseChangeMap hM hT hT₁ g' u' E J i x) =
                dmCohomBaseChangeMap hY hT hT₁ (hPOf T g') (hPOf T₁ g₁')
                  u' (fOf T g') (fOf T₁ g₁') (πOf T g') (πOf T₁ g₁') v ef eπ TY J i
                  ((a.equivAt T g J hJ i).toFun x)) →
  dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU hY E TY
    (some (fun e => e = a)) := by
  intro isQcoh POf rOf fOf πOf hPOf hpos hbase
  refine ⟨a, ⟨?_, hbase, ?_⟩, rfl⟩
  · intro T _ g
    let X := schemeStack T.left
    let hT := schemeStack_isDeligneMumford T.left
    let D := twoFibreProductStack π g.left
    let hD := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
    let r : StackInGroupoids.Hom D U := TauCeti.Stack.twoFiberProduct.fst π g.left
    let t : StackInGroupoids.Hom D X := TauCeti.Stack.twoFiberProduct.snd π g.left
    let e := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hT hD g.left t).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hD (twoFibreProductComm π g.left)).symm ≪≫
      dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hU hD π r
    let Lr := dmStackDerivedPullback r hU hD
    let A := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
      (dmModulePullbackObj hY hU F Ω)
    let pair := (@traceKernel_test_pairing Y' U D F r hY hU hD Ω TY hΩ hTY pairY).choose
    let c := fun i => (@dmTraceKernel_tensorComparison U moduli.X Y' X π F g.left
      hM hU hY hT TY hTY hc i).choose_spec.choose
    have law := dmTraceKernel_natural_equiv_at hM hT hD hY g.left t (r.vcomp F) TY E
      (Lr.obj A) (Lr.map k ≫ e.inv.app E) pair c (a.equivAt T g)
    have formula := h.formula T g
    have result := law formula
    exact result
  · intro T _ g J hJ i hi
    have hz : ∀ z : dmCohomGroup hY (schemeStack_isDeligneMumford T.left)
        (hPOf T g.left) (fOf T g.left) (πOf T g.left) TY J i, z = 0 := by
      rcases hi with hn | hp
      · exact dmCohomGroup_eq_zero_of_neg hY _ _ _ _ TY J i hn
      · exact hpos T g J hJ i hp
    refine ⟨?_, hz⟩
    intro x
    apply (a.equivAt T g J hJ i).injective
    exact (hz _).trans (hz _).symm

end HodgeAtoms.Stack
