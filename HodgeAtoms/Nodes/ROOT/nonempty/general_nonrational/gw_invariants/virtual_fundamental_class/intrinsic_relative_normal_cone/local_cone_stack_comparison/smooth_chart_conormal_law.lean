module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

/-- The law relating a conormal differential `d : I/I² ⟶ i^* Ω` on a degree-zero relative
cotangent model to the ordinary conormal differential on one affine chart `Q` of a base change
of `p` along `v`, for a given identification `e : r^* Ω ≅ Ω_{Q/R}` and a given smooth atlas
`aV` of `h_V`. -/
@[blueprint "smooth_chart_conormal_law"]
structure IsSmoothChartConormalLaw
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P U : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (i : U ⟶ P) [IsClosedImmersion i] (Ω : P.Modules)
    (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P
        ((DerivedCategory.homologyFunctor _ 0).obj
          ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS)))
    (d : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω)
    (R : CommRingCat.{u}) (V : Scheme.{u}) (eV : V ≅ Spec R)
    (v : StackInGroupoids.Hom (schemeStack V) S)
    (Q : Scheme.{u}) [IsAffine Q]
    (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
    (r : Q ⟶ P) (s : Q ⟶ V)
    (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v) ≅ schemeStackMap r)
    (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) ≅ schemeStackMap s)
    (aV : SmoothAtlas (schemeStack V).toSchPseudofunctor)
    (e : letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      (Scheme.Modules.pullback r).obj Ω ≅ Q.relativeDifferentials R) : Prop where
  /-- The projection of the chart to `P` is flat. -/
  flat : Flat r
  /-- The identification is the unique degree-zero comparison morphism induced by the
  descended relative cotangent map of the pasted square. -/
  hom_eq :
    letI := flat
    letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
    let D := Q.relativeDifferentials R
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
    let L := A.cotangentObject hP hS
    let chartSquare := fun {T F B A₀ S₀ : SchPseudofunctor.{u}}
        (c : T ⟶ F) (ρ : F ⟶ B) (τ : F ⟶ A₀) (f : B ⟶ S₀) (v : A₀ ⟶ S₀)
        (r : T ⟶ B) (s : T ⟶ A₀)
        (cell : ρ ≫ f ≅ τ ≫ v) (er : c ≫ ρ ≅ r) (es : c ≫ τ ≅ s) =>
      show r ≫ f ≅ s ≫ v from
        whiskerRightIso er.symm f ≪≫ associator c ρ f ≪≫
          whiskerLeftIso c cell ≪≫ (associator c τ v).symm ≪≫ whiskerRightIso es v
    let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
    let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
    let hA := hV.isAlgebraicStack
    let pQ := schemeStackMap s
    letI locQ := HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory Q
    let ρ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v
    let τ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v
    let comm := @chartSquare (schemeStack Q).toSchPseudofunctor
      (twoFibreProductStack p v).toSchPseudofunctor (schemeStack P).toSchPseudofunctor
      (schemeStack V).toSchPseudofunctor S.toSchPseudofunctor
      chart ρ τ p v (schemeStackMap r) pQ (twoFibreProductComm.{u, u + 1} p v) er es
    let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pQ) hQ hA aV
    let μ :=
      (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
        hP hQ hS hA p pQ (schemeStackMap r) v comm A AQ locP locQ).val ≫
      (@dmCotangentPresentationIso (schemeStack Q) (schemeStack V) hQ hV pQ AQ locQ).inv
    let b := (@ordinarySchemeDegreeZeroModel R Q V eV s locQ).exists.choose
    let L' := @dmEtaleCotangentComplex (schemeStack Q) (schemeStack V) pQ hQ hV locQ
    let m :=
      ((@flatSchemeDegreeZeroComparison P Q r flat locP locQ L L' Ω D model
        b).choose_spec.choose_spec μ).exists.choose
    e.hom = m
  /-- The Cartesian conormal comparison of the base change of `i` along `r` is invertible. -/
  isIso_conormalCartesianMap : IsIso (conormalCartesianMap (IsPullback.of_hasPullback r i))
  /-- The pullback of `d` agrees with the ordinary conormal differential over `Spec R`. -/
  conormal_comp :
    letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
    let j := pullback.fst r i
    let g := pullback.snd r i
    let sq := IsPullback.of_hasPullback r i
    (Scheme.Modules.pullback g).map d ≫
      (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr sq.w.symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp j r).inv.app Ω ≫
      (Scheme.Modules.pullback j).map e.hom =
    conormalCartesianMap sq ≫
      (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose

end HodgeAtoms.Stack
