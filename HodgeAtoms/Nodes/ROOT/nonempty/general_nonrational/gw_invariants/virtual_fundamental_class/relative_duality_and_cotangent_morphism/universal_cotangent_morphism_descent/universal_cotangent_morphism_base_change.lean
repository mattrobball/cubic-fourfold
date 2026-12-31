module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- Compatibility of the composite with Cartesian pullback and the canonical maps to
the relative cotangent complexes of the pulled-back stacks. -/
@[blueprint "universal_cotangent_morphism_base_change"]
def UniversalCotangentMorphismBaseChange
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    {B C : StackInGroupoids.{u}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (p₀ : StackInGroupoids.Hom U C)
    (e₀ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (p₀.vcomp q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (P : RelativeDmCotangentPresentation p) (P₀ : RelativeDmCotangentPresentation p₀)
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    (A : Der[U]) (d : A ⟶ P₀.cotangentObject hU hC)
    (c : (dmStackDerivedPullback π hM hU).obj (P.cotangentObject hM hB) ⟶
      P₀.cotangentObject hU hC)
    (φ : (unboundedTotalDirectImage E[π,hM,hU]).obj
      (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
        (system.descent π hU hM hc).data.line) ⟶ P.cotangentObject hM hB) : Prop :=
  let K : Der[M] := P.cotangentObject hM hB
  let Lᵤ : Der[U] := P₀.cotangentObject hU hC
  let D := (system.descent π hU hM hc).data
  let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj D.line
  ∀ {T V : StackInGroupoids.{u}} (g : StackInGroupoids.Hom T M)
    (k : StackInGroupoids.Hom V U) (π' : StackInGroupoids.Hom V T)
    (sq : Square[V.toSchPseudofunctor; k, π'; π, g])
    (hT : IsDeligneMumford T) (hV : IsDeligneMumford V),
    ∃ hc' : hasAffineNodalSchemeCharts π',
      let D' := (system.descent π' hV hT hc').data
      let H' := (DerivedCategory.singleFunctor (DifferentialStackModules V) (-1)).obj D'.line
      let G := dmStackDerivedPullback g hM hT
      let J := dmStackDerivedPullback k hU hV
      let L := dmStackDerivedPullback π' hT hV
      let R := unboundedTotalDirectImage E[π',hT,hV]
      let e := cartesianSquareCell sq
      let θ := (dmDerivedPullbackCompIso g π' hM hT hV).symm ≪≫
        (dmEtaleDerivedTwoMorphism hM hV e).symm ≪≫ dmDerivedPullbackCompIso π k hM hU hV
      let c' : L.obj (G.obj K) ⟶ J.obj Lᵤ := θ.hom.app K ≫ J.map c
      let γ' := (canonicalProjectionMorphism (Ret[T]) (Ret[V]) E[π',hT,hV]).1 H' (G.obj K)
      let trace' : R.obj H' ⟶ 𝟙_ Der[T] :=
        @NodalTraceData.trace V T π' hV hT tr D' ≫ (etaleDerivedTensorUnitIso T).inv
      let ℓ := shiftedLinePullback E[k,hU,hV] D.line D'.line
        (system.lineBaseChange sq hU hM hV hT hc hc').hom
      letI : J.Braided := pullback_symmetric_monoidal _ _ E[k,hU,hV]
      let b := nodalCartesianDerivedComparison sq hU hM hV hT (A ⊗ H)
      let t : J.obj (A ⊗ H) ⟶ J.obj A ⊗ H' :=
        Functor.OplaxMonoidal.δ J A H ≫ (J.obj A ◁ ℓ)
      ∃ (hbc' : IsIso c') (hproj' : IsIso γ'),
        let φ' : R.obj (J.obj A ⊗ H') ⟶ G.obj K :=
          @universalCotangentMorphismComposite V T π' hV hT (J.obj A) H' (J.obj Lᵤ)
            (G.obj K) (J.map d) c' hbc' trace' hproj'
        IsIso b ∧ IsIso t ∧ G.map φ = b ≫ R.map t ≫ φ' ∧
        ∀ (aB : SmoothAtlas B.toSchPseudofunctor)
          (aC : SmoothAtlas C.toSchPseudofunctor),
          let pT := g.vcomp p
          let pV := k.vcomp p₀
          let PT := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pT) hT hB aB
          let PV := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pV) hV hC aC
          let KT : Der[T] := PT.cotangentObject hT hB
          let LV : Der[V] := PV.cotangentObject hV hC
          let jT : G.obj K ⟶ KT :=
            (@RelativeDmCotangentDescent M B T B hM hT hB hB p pT g
              (𝟙 B.toSchPseudofunctor) (Pseudofunctor.StrongTrans.rightUnitor pT).symm
              P PT _ _).val
          let jV : J.obj Lᵤ ⟶ LV :=
            (@RelativeDmCotangentDescent U C V C hU hV hC hC p₀ pV k
              (𝟙 C.toSchPseudofunctor) (Pseudofunctor.StrongTrans.rightUnitor pV).symm
              P₀ PV _ _).val
          let e' := (Pseudofunctor.StrongTrans.associator π' g p).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e.symm p ≪≫
            Pseudofunctor.StrongTrans.associator k π p ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) k e₀ ≪≫
            (Pseudofunctor.StrongTrans.associator k p₀ q).symm
          let cT : L.obj KT ⟶ LV :=
            (@RelativeDmCotangentDescent T B V C hT hV hB hC pT pV π' q e' PT PV _ _).val
          let γT := (canonicalProjectionMorphism (Ret[T]) (Ret[V]) E[π',hT,hV]).1 H' KT
          ∃ (hcT : IsIso cT) (hγT : IsIso γT),
            let ψ : R.obj (J.obj A ⊗ H') ⟶ KT :=
              @universalCotangentMorphismComposite V T π' hV hT (J.obj A) H' LV KT
                (J.map d ≫ jV) cT hcT trace' hγT
            G.map φ ≫ jT = b ≫ R.map t ≫ ψ

end HodgeAtoms.Stack
