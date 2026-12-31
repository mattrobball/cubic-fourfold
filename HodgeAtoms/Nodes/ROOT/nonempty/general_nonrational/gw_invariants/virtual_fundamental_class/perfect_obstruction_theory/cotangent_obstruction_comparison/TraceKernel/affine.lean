module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.recovered_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.family_laws.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.kernel_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pairing_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tensor_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.value
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_sections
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

/-- The trace formula commutes with affine base change on coefficients. -/
theorem dmTraceKernel_affine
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
                  ((a.equivAt T g J hJ i).toFun x)) := by
  intro isQcoh POf rOf fOf πOf hPOf T₁ T _ _ u g J hJ i T' T₁' u' g' g₁' g₁ hT hT₁ uJ
  have huJ : isQcoh T₁.left uJ := modulePullback_isQuasicoherent u' hT hT₁ J hJ
  refine ⟨huJ, ?_⟩
  intro v er et he ef x
  let hP := hPOf T g'
  let hP₁ := hPOf T₁ g₁'
  let r := rOf T g'
  let r₁ := rOf T₁ g₁'
  let t := πOf T g'
  let t₁ := πOf T₁ g₁'
  let f := fOf T g'
  let f₁ := fOf T₁ g₁'
  refine (dmTraceKernel_formula_at moduli π F hU hM hY Ω TY E hΩ hTY hc k a h T₁ g₁ uJ huJ i
    (dmExtBaseChangeMap hM hT hT₁ g' u' E J i x)).trans ?_
  exact (dmTraceKernel_value_baseChange hM hU hY hT hT₁ hP hP₁ π F g' u' r r₁ t t₁ v
    (twoFibreProductComm π g') (twoFibreProductComm π g₁') er et he Ω TY E hΩ hTY k
    (dmTraceKernel_tensorComparison π F g' hM hU hY hT TY hTY hc i).choose
    (dmTraceKernel_tensorComparison π F g₁' hM hU hY hT₁ TY hTY hc i).choose J i x).trans
    (congrArg (dmCohomBaseChangeMap hY hT hT₁ hP hP₁ u' f f₁ t t₁ v ef et TY J i)
      (dmTraceKernel_formula_at moduli π F hU hM hY Ω TY E hΩ hTY hc k a h T g J hJ i x).symm)

/-- Positive-degree vanishing completes the group laws for the formula family. -/
theorem dmTraceKernel_laws_of_vanishing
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
  dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU hY E TY
    (some (fun e => e = a)) := by
  intro isQcoh POf rOf fOf πOf hPOf hpos
  exact dmTraceKernel_family_laws moduli π F hU hM hY Ω TY E hΩ hTY hc k a h hpos
    (dmTraceKernel_affine moduli π F hU hM hY Ω TY E hΩ hTY hc k a h)

end HodgeAtoms.Stack
