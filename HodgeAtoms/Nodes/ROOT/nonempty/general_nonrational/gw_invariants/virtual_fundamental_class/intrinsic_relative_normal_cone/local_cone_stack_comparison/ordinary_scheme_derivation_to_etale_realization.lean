module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.induced_etale_structure_map_pullback

public noncomputable section
attribute [local instance high] CategoryTheory.SemiCartesianMonoidalCategory.toMonoidalCategory

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski HodgeAtoms
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor

set_option backward.isDefEq.respectTransparency false in
private theorem etaleZariskiSectionNaturality (X : Scheme.{u}) {V W : X.Opensᵒᵖ}
    (i : V ⟶ W) (a : X.presheaf.obj V) :
    let ε := etaleZariskiRingedToposMorphism X
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let ringMap :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv _ _
        ε.structureMap
    let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X chart.v chart.isEtale
    let ρ (V : X.Opensᵒᵖ) (a : X.presheaf.obj V) : (SmallRing X).obj.obj (G.op.obj V) :=
      ringMap.hom.app (e.functor.op.obj V) (ULift.up a)
    ρ W (X.presheaf.map i a) = (SmallRing X).obj.map (G.op.map i) (ρ V a) := by
  intro ε e ringMap chart G ρ
  have h := ConcreteCategory.congr_hom (ringMap.hom.naturality (e.functor.op.map i))
    (ULift.up a)
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem etaleBaseSectionPreimage {R : CommRingCat.{u}} {X A : Scheme.{u}}
    (eA : A ≅ Spec R) (s : X ⟶ A) (U : X.Opens) (r : R) :
    letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hA := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap s) hA hX
    let ε := etaleZariskiRingedToposMorphism X
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let ringMap :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv _ _
        ε.structureMap
    let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X chart.v chart.isEtale
    let ρ (V : X.Opensᵒᵖ) (a : X.presheaf.obj V) : (SmallRing X).obj.obj (G.op.obj V) :=
      ringMap.hom.app (e.functor.op.obj V) (ULift.up a)
    ∃ t, ρ (op U) ((X.baseRingToStructurePresheaf R).app (op U) r) =
        φ.structureMap.hom.app (op (G.obj U)) t := by
  let : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
  intro hX hA φ ε e ringMap chart G ρ
  let K := etaleTopology (schemeStack X).toSchPseudofunctor
  let a := eA.hom.appTop ((Scheme.ΓSpecIso R).inv r)
  have hr : X.restrictFunctorΓ.inv.app (op U)
      ((X.baseRingToStructurePresheaf R).app (op U) r) = (U.ι ≫ s).appTop a := by
    have hres : X.presheaf.map U.leTop.op ≫ X.restrictFunctorΓ.inv.app (op U) =
        U.ι.appTop := by
      rw [Scheme.Opens.ι_appTop, Scheme.restrictFunctorΓ_inv_app, ← Functor.map_comp]
      congr 1
    rw [Scheme.baseRingToStructurePresheaf_app, CommRingCat.comp_apply,
      ← CommRingCat.comp_apply, hres]
    refine (congrArg (fun b : Γ(X, ⊤) => U.ι.appTop b)
      (Scheme.Modules.baseRingToGlobalSections_apply R X r)).trans ?_
    change U.ι.appTop ((s ≫ eA.hom).appTop ((Scheme.ΓSpecIso R).inv r)) = _
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, a]
  obtain ⟨t, ht⟩ := inducedEtaleStructureMapPullback s U a
  have hρ : ρ (op U) ((X.baseRingToStructurePresheaf R).app (op U) r) =
      φ.structureMap.hom.app (op (G.obj U)) t := by
    refine (etaleZariskiStructureMapOnOpens X U _).trans ?_
    exact (congrArg (fun b : Γ(U.toScheme, ⊤) =>
      (toSheafify K (structurePresheaf (schemeStack X).toSchPseudofunctor)).app
        (op (G.obj U)) ((representedGlobalSectionsEvaluation U.toScheme).symm b))
      hr).trans ht.symm
  exact ⟨t, hρ⟩

set_option backward.isDefEq.respectTransparency false in
private theorem etaleRealizationSectionOperations (X : Scheme.{u})
    (N : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) :
    let ε := etaleZariskiRingedToposMorphism X
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let ringMap :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv _ _
        ε.structureMap
    let E := schemeEtaleZariskiModulePresheaf X N
    let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X chart.v chart.isEtale
    let ρ (V : X.Opensᵒᵖ) (a : X.presheaf.obj V) : (SmallRing X).obj.obj (G.op.obj V) :=
      ringMap.hom.app (e.functor.op.obj V) (ULift.up a)
    (∀ (V : X.Opensᵒᵖ) (x y : N.val.obj (G.op.obj V)),
      @Add.add (E.obj V) _ x y = (x + y : N.val.obj (G.op.obj V))) ∧
    (∀ (V : X.Opensᵒᵖ) (a : X.presheaf.obj V) (x : N.val.obj (G.op.obj V)),
      @SMul.smul (X.ringCatSheaf.obj.obj V) (E.obj V) _ a x =
        @SMul.smul ((ringCatSheaf (SmallRing X)).obj.obj (G.op.obj V))
          (N.val.obj (G.op.obj V)) _ (ρ V a) x) ∧
    (∀ V : X.Opensᵒᵖ, (0 : N.val.obj (G.op.obj V)) = (0 : E.obj V)) := by
  intro ε e ringMap E chart G ρ
  let J := e.inverse.inducedTopology (Opens.grothendieckTopology X)
  let K := etaleTopology (schemeStack X).toSchPseudofunctor
  let M := (SheafOfModules.toSheaf (ringCatSheaf (SmallRing X)) ⋙
    sheafCompose K (forget AddCommGrpCat.{u + 1})).obj N
  let B := (sheafCompose K (forget CommRingCat.{u + 1})).obj (SmallRing X)
  let : Limits.PreservesLimitsOfSize.{0, 0} ε.geometric.R :=
    ε.geometric.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts ε.geometric.R := inferInstance
  let : BraidedCategory (Sheaf J (Type (u + 1))) := BraidedCategory.ofCartesianMonoidalCategory
  let : BraidedCategory (Sheaf K (Type (u + 1))) := BraidedCategory.ofCartesianMonoidalCategory
  let : ε.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts ε.geometric.R
  have pair (L N : Sheaf K (Type (u + 1))) (V : X.Opensᵒᵖ)
      (x : L.obj.obj (G.op.obj V)) (y : N.obj.obj (G.op.obj V)) :
      (Functor.LaxMonoidal.μ ε.geometric.R L N).hom.app (e.functor.op.obj V) (x, y) = (x, y) := by
    exact Prod.ext
      (ConcreteCategory.congr_hom (CC := fun A => A) (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst ε.geometric.R L N))
          (e.functor.op.obj V)) (x, y))
      (ConcreteCategory.congr_hom (CC := fun A => A) (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd ε.geometric.R L N))
          (e.functor.op.obj V)) (x, y))
  have hadd (V : X.Opensᵒᵖ) (x y : N.val.obj (G.op.obj V)) :
      @Add.add (E.obj V) _ x y = (x + y : N.val.obj (G.op.obj V)) := by
    exact (Sheaf.moduleDirectImage_add_app ε N (e.functor.op.obj V) inferInstance x y).trans
      (congrArg ((Sheaf.moduleSheafAdditiveObject (SmallRing X) N).add.hom.app (G.op.obj V))
        (pair M M V x y))
  have hsmul (V : X.Opensᵒᵖ) (a : X.presheaf.obj V) (x : N.val.obj (G.op.obj V)) :
      @SMul.smul (X.ringCatSheaf.obj.obj V) (E.obj V) _ a x =
        @SMul.smul ((ringCatSheaf (SmallRing X)).obj.obj (G.op.obj V))
          (N.val.obj (G.op.obj V)) _ (ρ V a) x := by
    exact (Sheaf.moduleDirectImage_smul_app ε N (e.functor.op.obj V) (ULift.up a) x).trans
      ((Sheaf.moduleDirectImageOverDirectImageRing_smul_app ε N (e.functor.op.obj V)
        (ρ V a) x).trans
        (congrArg ((Sheaf.moduleSheafScalarAction (SmallRing X) N).hom.app (G.op.obj V))
          (pair B M V (ρ V a) x)))
  refine ⟨hadd, hsmul, fun V => ?_⟩
  let z : E.obj V := (0 : N.val.obj (G.op.obj V))
  apply add_right_cancel (G := E.obj V) (b := z)
  have hz := zero_add (0 : N.val.obj (G.op.obj V))
  exact (hadd V 0 0).trans (hz.trans (zero_add z).symm)

set_option backward.isDefEq.respectTransparency false in
/-- There is an R-derivation to the zariski realization of the etale differential. -/
@[blueprint "ordinary_scheme_derivation_to_etale_realization"]
theorem ordinarySchemeDerivationToEtaleRealization {R : CommRingCat.{u}} {X A : Scheme.{u}}
    (eA : A ≅ Spec R) (s : X ⟶ A) :
    letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hA := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap s) hA hX
    let P := sheafDifferentialPair φ.structureMap
    let ε := etaleZariskiRingedToposMorphism X
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let ringMap :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv _ _
        ε.structureMap
    let E := schemeEtaleZariskiModulePresheaf X P.1
    ∃ δ : PresheafOfModulesOfCommRing.Derivation' E (X.baseRingToStructurePresheaf R),
      ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
        let J := op (e.functor.obj U)
        let xEt := ringMap.hom.app J (ULift.up x)
        δ.d (X := op U) x = P.2.d xEt := by
  let : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
  intro hX hA φ P ε e ringMap E
  let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
  let G := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X chart.v chart.isEtale
  let K := etaleTopology (schemeStack X).toSchPseudofunctor
  let ρ (V : X.Opensᵒᵖ) (a : X.presheaf.obj V) : (SmallRing X).obj.obj (G.op.obj V) :=
    ringMap.hom.app (e.functor.op.obj V) (ULift.up a)
  obtain ⟨hadd, hsmul, hzero⟩ := etaleRealizationSectionOperations X P.1
  -- Compute the section ring homomorphism before transporting its ring operations.
  let ψ (V : X.Opensᵒᵖ) : X.presheaf.obj V →+* (SmallRing X).obj.obj (G.op.obj V) :=
    ((toSheafify K (structurePresheaf (schemeStack X).toSchPseudofunctor)).app
      (G.op.obj V)).hom.comp
      ((representedGlobalSectionsEvaluation V.unop.toScheme).symm.toRingHom.comp
        (X.restrictFunctorΓ.inv.app V).hom)
  have hψ (V : X.Opensᵒᵖ) (x : X.presheaf.obj V) : ρ V x = ψ V x :=
    etaleZariskiStructureMapOnOpens X V.unop x
  have ha (V : X.Opensᵒᵖ) (a b : X.presheaf.obj V) :
      ρ V (a + b) = ρ V a + ρ V b := by
    exact (hψ V _).trans ((map_add (ψ V) a b).trans (congrArg₂ (· + ·) (hψ V a).symm (hψ V b).symm))
  have hm (V : X.Opensᵒᵖ) (a b : X.presheaf.obj V) :
      ρ V (a * b) = ρ V a * ρ V b := by
    exact (hψ V _).trans ((map_mul (ψ V) a b).trans (congrArg₂ (· * ·) (hψ V a).symm (hψ V b).symm))
  let d (V : X.Opensᵒᵖ) : X.presheaf.obj V →+ E.obj V :=
    AddMonoidHom.mk' (fun a => P.2.d (ρ V a)) (fun a b =>
      (congrArg P.2.d (ha V a b)).trans
        ((map_add P.2.d _ _).trans (hadd V _ _).symm))
  refine ⟨{
    d := fun {V} => d V
    d_mul := ?_
    d_map := ?_
    d_app := ?_
  }, ?_⟩
  · intro V a b
    exact (congrArg P.2.d (hm V a b)).trans ((P.2.d_mul _ _).trans
      ((hadd V _ _).symm.trans (congrArg₂ (fun x y : E.obj V => x + y)
        (hsmul V a _).symm (hsmul V b _).symm)))
  · intro V W i a
    have h : ρ W (X.presheaf.map i a) = (SmallRing X).obj.map (G.op.map i) (ρ V a) :=
      etaleZariskiSectionNaturality X i a
    exact (congrArg P.2.d h).trans (P.2.d_map (G.op.map i) _)
  · rintro ⟨U⟩ r
    obtain ⟨t, hρ⟩ := etaleBaseSectionPreimage eA s U r
    have hz := P.2.d_app (X := op (G.obj U)) t
    exact (congrArg (P.2.d (X := op (G.obj U))) hρ).trans (hz.trans (hzero (op U)))
  · exact fun _ _ => rfl

end HodgeAtoms.Stack
