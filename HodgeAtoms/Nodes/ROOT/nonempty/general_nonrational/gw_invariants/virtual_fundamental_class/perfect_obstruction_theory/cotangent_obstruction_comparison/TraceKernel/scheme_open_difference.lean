module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.scheme_difference_value
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_ring
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
public section

open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p
set_option hygiene false in
set_option quotPrecheck false in
local notation "Fst" q:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
set_option hygiene false in
set_option quotPrecheck false in
local notation "Snd" q:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

open CategoryTheory.Limits
open HodgeAtoms.Nodes.«def».c.square_zero_thickening

set_option backward.isDefEq.respectTransparency false in
/-- The scheme diagonal difference factors through ordinary differentials.
On the identity étale chart of an open of the scheme, it sends the differential
of the image of a section to the second lift minus the first. -/
theorem traceKernel_scheme_open_difference
    {Y : Scheme.{u}} {V : StackInGroupoids.{u}} (hV : IsDeligneMumford V)
    (q : StackInGroupoids.Hom (schemeStack Y) V) (hq : HasSeparatedUnramifiedDiagonal q)
    (hD : IsDeligneMumford (twoFibreProductStack q q))
    {T T' : Scheme.{u}} (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    (t : Rep T ⟶ Rep Y)
    (k : Rep T' ⟶ (twoFibreProductStack q q).toSchPseudofunctor)
    (σ : t ≫ StackDiagonal q ≅ schemeStackMap i ≫ k)
    (M N : Rep T' ⟶ Rep Y) (em : k ≫ Fst q ≅ M) (en : k ≫ Snd q ≅ N)
    (ρ : t ≅ schemeStackMap i ≫ M) (τ : t ≅ schemeStackMap i ≫ N)
    (A : RelativeDmCotangentPresentation (X := schemeStack Y) (S := twoFibreProductStack q q) (StackDiagonal q))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack Y))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))] :
    let D := twoFibreProductStack q q
    let δ : StackInGroupoids.Hom (schemeStack Y) D := StackDiagonal q
    let hW : IsDeligneMumford (schemeStack Y) := SchemeDM Y
    let f := inducedEtaleRingedToposMorphism q hV hW
    let φ := f.structureMap
    let g := inducedEtaleRingedToposMorphism t hW (SchemeDM T)
    let I := schemeMapToEtaleRingedTopos i
    let Q := cotangentKernelInQuotientRing.{u+1} I.structureMap
    let hs := (squareZeroEtaleQuotient i hi).1
    let hz := (squareZeroEtaleQuotient i hi).2
    let m := (cotangentSquareZeroKernel_existsUnique I.structureMap hs hz).exists.choose
    let h₀ := (derivedPullbackTopHomology_isIso g (dmEtaleCotangentComplex q hW hV) 0
      (ringedToposCotangentComplex_isLE f)).choose
    let h₁ := (derivedPullbackTopHomology_isIso g (dmEtaleCotangentComplex δ hW hD) (-1)
      (dmEtaleDiagonalCotangent_isLE hW q hq hD)).choose
    let diff := derivedCotangentDifferenceTransport _ _ h₀ h₁
      (dmEtaleTestDiagonalHomologyIso hW hV q hq hD t) Q
      (dmSquareZeroCotangentMap hW hD i δ t k σ A B ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app (dmEtaleCotangentComplex (schemeStackMap i)
          (SchemeDM T) (SchemeDM T')) ≫ (cotangentSquareZeroQuotientTruncation I.structureMap hs hz).hom)
    let Ω := (sheafDifferentialPair φ).1
    let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ).choose
    let G := ringedToposTotalLeftPullback _ _ g
    let P := inducedEtaleRingedToposMorphism M hW (SchemeDM T')
    let R := inducedEtaleRingedToposMorphism N hW (SchemeDM T')
    let εY := etaleZariskiRingedToposMorphism Y
    let ringMapY := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      εY.geometric).homEquiv _ _ εY.structureMap
    ∃ ψ : (modulePullback _ _ g).obj Ω ⟶ Q,
      diff = (G.map α ≫ ringedToposSinglePullbackComparison g 0 Ω) ≫
        (DerivedCategory.singleFunctor _ 0).map ψ ∧
      ∀ (W : Y.Opens) (x : Γ(Y,W)),
        let Z := OpenAt Y W
        let U := OpenAt T ⊤
        let U' := OpenAt T' ⊤
        let j := (exists_chartPullbackPoint i ⊤).choose
        ∀ (p : (g.geometric.L.obj
          ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj Z))).obj.obj (op U))
          (p₁ : (P.geometric.L.obj
            ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj Z))).obj.obj (op U'))
          (p₂ : (R.geometric.L.obj
            ((presheafToSheaf _ (Type (u+1))).obj (yoneda.obj Z))).obj.obj (op U')),
          (m.val.app (op U)).hom ((ψ.val.app (op U)).hom (modulePullbackPointValue g Ω p
            ((sheafDifferentialPair φ).2.d
              (ringMapY.hom.app (op (AsSmall.equiv.functor.obj W)) (ULift.up x))))) =
            cotangentPulledBackRingSections I.geometric (𝟙 _) j
              (cotangentPulledBackRingSections R.geometric R.structureMap p₂
                (((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism Y)).hom.app
                  (op (AsSmall.equiv.functor.obj W))).hom (ULift.up x))) -
            cotangentPulledBackRingSections I.geometric (𝟙 _) j
              (cotangentPulledBackRingSections P.geometric P.structureMap p₁
                (((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism Y)).hom.app
                  (op (AsSmall.equiv.functor.obj W))).hom (ULift.up x))) := by
  obtain ⟨ψ, hdiff, hpoint⟩ :=
    traceKernel_scheme_difference_value hV q hq hD i hi t k σ M N em en ρ τ A B
  refine ⟨ψ, hdiff, ?_⟩
  intro W x Z U U' j p p₁ p₂
  have hb : (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      (etaleZariskiRingedToposMorphism Y).geometric).homEquiv _ _
      (etaleZariskiRingedToposMorphism Y).structureMap).hom.app
      (op (AsSmall.equiv.functor.obj W)) (ULift.up x)) =
      (((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism Y)).hom.app
        (op (AsSmall.equiv.functor.obj W))).hom (ULift.up x)) := by
    rw [moduleDirectImageRingMap_def]
    rfl
  have h := hpoint (Z := OpenAt Y W) (U := OpenAt T ⊤) (U' := OpenAt T' ⊤) p p₁ p₂ j
    (isSubterminal_chartOpen Y W)
    (((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism Y)).hom.app
      (op (AsSmall.equiv.functor.obj W))).hom (ULift.up x))
  rw [hb]
  exact h

end HodgeAtoms.Stack
