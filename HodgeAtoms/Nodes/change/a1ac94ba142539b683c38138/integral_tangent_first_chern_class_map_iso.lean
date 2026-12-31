module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeConjecture.Lemmas.Topology.Dimension.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory MonoidalClosed
open scoped Simplicial

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Let `X` and `Z` be smooth integral projective schemes over `ℂ` of relative
dimensions `d` and `e`, and let `i : X ≅ Z` be an isomorphism over `ℂ`. Then the
pullback along the induced continuous map of complex points sends the integral
first Chern class of the tangent bundle of `Z` to that of `X`. (The relative
dimensions are equal, as an isomorphism preserves the scheme dimension.) -/
theorem integralTangentFirstChernClass_map_iso
    (X Z : Over S) (d e : ℕ)
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Z.left]
    [IsProjective X.hom] [IsProjective Z.hom]
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Z.hom]
    (i : X ≅ Z) :
    Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap i.hom))
        (tangentFirstChernClass Z e).1 = (tangentFirstChernClass X d).1 := by
  classical
  -- Isomorphism of the underlying schemes, and the order isomorphism it induces.
  let eScheme : X.left ≅ Z.left := (Over.forget S).mapIso i
  have hOrderIso : X.left ≃o Z.left :=
    { toEquiv := eScheme.hom.homeomorph.toEquiv
      map_rel_iff' := fun {a b} => by
        simp only [Scheme.le_iff_specializes]
        exact ⟨fun h => by
          have h' : eScheme.hom.homeomorph b ⤳ eScheme.hom.homeomorph a := h
          have h'' := h'.map eScheme.hom.homeomorph.symm.continuous
          rwa [eScheme.hom.homeomorph.symm_apply_apply,
            eScheme.hom.homeomorph.symm_apply_apply] at h'',
          fun h => h.map eScheme.hom.homeomorph.continuous⟩ }
  have hSmoothXh : Smooth X.hom := SmoothOfRelativeDimension.smooth d X.hom
  have hSmoothZh : Smooth Z.hom := SmoothOfRelativeDimension.smooth e Z.hom
  have hdimTop : TopologicalSpace.dim X.left = TopologicalSpace.dim Z.left := by
    rw [TopologicalSpace.dim_eq_krullDim, TopologicalSpace.dim_eq_krullDim,
      Order.krullDim_eq_of_orderIso hOrderIso]
  have hdimX : TopologicalSpace.dim X.left = d := SmoothOfRelativeDimension.dim_eq X.hom d
  have hdimZ : TopologicalSpace.dim Z.left = e := SmoothOfRelativeDimension.dim_eq Z.hom e
  have hdim : d = e := by rw [← hdimX, hdimTop, hdimZ]
  subst hdim
  -- Instances for the cotangent map of `i.hom.left` to be an isomorphism.
  let : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
  let : Z.left.Over (Spec (CommRingCat.of ℂ)) := ⟨Z.hom⟩
  let : i.hom.left.IsOver (Spec (CommRingCat.of ℂ)) := ⟨Over.w i.hom⟩
  have hSmoothX' : Smooth (X.left ↘ Spec (CommRingCat.of ℂ)) :=
    SmoothOfRelativeDimension.smooth d X.hom
  have hSmoothZ' : Smooth (Z.left ↘ Spec (CommRingCat.of ℂ)) :=
    SmoothOfRelativeDimension.smooth d Z.hom
  -- Helper: isomorphism on `ihom` from isomorphism in the first argument.
  have ihomPreIso : ∀ {X : Scheme} {M N P : X.Modules} (iso : M ≅ N),
      (ihom M).obj P ≅ (ihom N).obj P := fun {X M N P} iso =>
    { hom := (MonoidalClosed.pre iso.inv).app P
      inv := (MonoidalClosed.pre iso.hom).app P
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, iso.hom_inv_id, MonoidalClosed.pre_id]
        rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, iso.inv_hom_id, MonoidalClosed.pre_id]
        rfl }
  -- 1a. Pullback of relative differentials is isomorphic to relative differentials.
  have hCotIso : IsIso (TauCeti.AlgebraicGeometry.cotangentMap ℂ i.hom.left) := by
    rw [TauCeti.AlgebraicGeometry.cotangentMap_of_isOpenImmersion]
    infer_instance
  let cotIso : (Scheme.Modules.pullback i.hom.left).obj (Z.left.relativeDifferentials ℂ) ≅
      X.left.relativeDifferentials ℂ :=
    asIso (TauCeti.AlgebraicGeometry.cotangentMap ℂ i.hom.left)
  -- 1b. Pullback of `canonicalSheaf Z d` is isomorphic to `canonicalSheaf X d`.
  have hQcoh : (Z.left.relativeDifferentials ℂ).IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.isQuasicoherent_relativeDifferentials ℂ Z.left
  have : (Z.left.relativeDifferentials ℂ).IsQuasicoherent := hQcoh
  have hExtPullIso : IsIso ((Scheme.Modules.pullbackExteriorPowerComparison i.hom.left d).app
      (Z.left.relativeDifferentials ℂ)) :=
    inferInstance
  let extPullIso : (Scheme.Modules.pullback i.hom.left).obj (canonicalSheaf Z d) ≅
      (SheafOfModules.exteriorPower X.left.sheaf d).obj
        ((Scheme.Modules.pullback i.hom.left).obj (Z.left.relativeDifferentials ℂ)) :=
    @asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison i.hom.left d).app
      (Z.left.relativeDifferentials ℂ)) hExtPullIso
  let canIso : (Scheme.Modules.pullback i.hom.left).obj (canonicalSheaf Z d) ≅
      canonicalSheaf X d :=
    extPullIso ≪≫ (SheafOfModules.exteriorPower X.left.sheaf d).mapIso cotIso
  -- 1c. Pullback of the dual canonical sheaf is isomorphic to the dual canonical sheaf.
  let FLFCan : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z.left :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower Z.left d).obj
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ Z.left)
  have hFLFObj : FLFCan.obj = canonicalSheaf Z d := by
    change ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower Z.left d).obj
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ Z.left)).obj = _
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    rfl
  let pullIhom := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackIhomIso
    FLFCan i.hom.left).app (SheafOfModules.unit Z.left.ringCatSheaf)
  let dualIso : (Scheme.Modules.pullback i.hom.left).obj
        ((ihom (canonicalSheaf Z d)).obj (SheafOfModules.unit Z.left.ringCatSheaf)) ≅
      (ihom (canonicalSheaf X d)).obj (SheafOfModules.unit X.left.ringCatSheaf) :=
    (Scheme.Modules.pullback i.hom.left).mapIso (ihomPreIso (eqToIso hFLFObj.symm)) ≪≫
      pullIhom ≪≫
      ihomPreIso ((Scheme.Modules.pullback i.hom.left).mapIso (eqToIso hFLFObj) ≪≫ canIso) ≪≫
      (ihom (canonicalSheaf X d)).mapIso (Scheme.Modules.pullbackObjUnitIso i.hom.left)
  let LY : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left :=
    ⟨(ihom (canonicalSheaf X d)).obj (SheafOfModules.unit X.left.ringCatSheaf),
      (determinant_tangent_iso_dual_canonical X d).2⟩
  let LY' : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.left :=
    ⟨(ihom (canonicalSheaf Z d)).obj (SheafOfModules.unit Z.left.ringCatSheaf),
      (determinant_tangent_iso_dual_canonical Z d).2⟩
  let : T2Space (ComplexPoint X) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen X (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := X.hom))) z w)
  let : T2Space (ComplexPoint Z) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Z (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Z.hom))) z w)
  let : SecondCountableTopology (ComplexPoint X) := ComplexPoint.secondCountableTopology X
  let : SecondCountableTopology (ComplexPoint Z) := ComplexPoint.secondCountableTopology Z
  have hpb := algebraicLineBundleFirstChernClass_pullback X Z d d i.hom LY'
  have hiso := algebraicLineBundleFirstChernClass_of_iso X d
    (L := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.hom.left).obj LY')
    (M := LY) ⟨dualIso⟩
  exact hpb.trans hiso

/-- The complex image formula for the isomorphism invariance of the integral tangent
first Chern class: for a scheme isomorphism `i : X ≅ Z` over `ℂ` between smooth integral
projective schemes, the pullback along the induced map of complex points sends the
complex image of the integral tangent class of `Z` to that of `X`. -/
theorem complexIntegralClass_tangentFirstChernClass_map_iso
    (X Z : Over S) (d e : ℕ)
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Z.left]
    [IsProjective X.hom] [IsProjective Z.hom]
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Z.hom]
    (i : X ≅ Z) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap i.hom)) 2).hom
      (complexIntegralClass (TopCat.of (ComplexPoint Z)) 2 (tangentFirstChernClass Z e).1) =
    complexIntegralClass (TopCat.of (ComplexPoint X)) 2 (tangentFirstChernClass X d).1 := by
  rw [complexIntegralClass_singularCohomologyMap]
  exact congrArg _ (integralTangentFirstChernClass_map_iso X Z d e i)

end HodgeAtoms
