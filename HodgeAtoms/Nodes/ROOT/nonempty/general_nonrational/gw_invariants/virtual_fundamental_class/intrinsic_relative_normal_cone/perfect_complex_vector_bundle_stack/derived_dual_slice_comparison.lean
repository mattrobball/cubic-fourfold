module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_dual_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_dual_slice_comparison_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Monoidal

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u


set_option backward.isDefEq.respectTransparency false in
/-- The derived pullback followed by internal dual commutes with slice restriction
along a compatible square of ringed slice topoi. The ordinary restriction functors
are identified with `SheafOfModules.overFunctor`. -/
@[blueprint "derived_dual_slice_comparison"]
theorem derivedDual_sliceComparison
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{u}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf (T.over V)))]
    (v : Sheaf.RingedToposMorphism R T)
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vSlice : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vSlice) (Sheaf.RingedToposMorphism.comp v rFl))
    (_restrictionEt : Nonempty (Sheaf.modulePullback R (R.over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U))
    (_restrictionFl : Nonempty (Sheaf.modulePullback T (T.over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V))
    (eFl : rFl.geometric.L ≅ K.overPullback (Type u) V)
    (hStructFl :
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
        (sheafCompose (K.over V) (forget CommRingCat.{u})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose K (forget CommRingCat.{u})).obj T)) :
    let A := SheafOfModules.{u} (ringCatSheaf T)
    let B := SheafOfModules.{u} (ringCatSheaf (T.over V))
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := derived_symmetric_monoidal_tensor T
    letI := derived_symmetric_monoidal_tensor (T.over V)
    letI := (derivedSheafMonoidalClosed T).some
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let dual := (MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory A))
    let dualSlice := (MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory B))
    let L := Sheaf.ringedToposTotalLeftPullback R T v
    let LSlice := Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice
    let resEt := Sheaf.ringedToposTotalLeftPullback R (R.over U) rEt
    let resFl := Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl
    letI : resFl.Braided := Sheaf.pullback_symmetric_monoidal T (T.over V) rFl
    let b : L ⋙ resFl ≅ resEt ⋙ LSlice :=
      Stack.ringedToposDerivedPullbackSquareIso rEt rFl v vSlice square
    ∃ (e : (L.op ⋙ dual) ⋙ resFl ≅ resEt.op ⋙ (LSlice.op ⋙ dualSlice)),
      ∀ E : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)),
        e.hom.app (Opposite.op E) =
          monoidalInternalDualComparison resFl (L.obj E) ≫
            dualSlice.map (Quiver.Hom.op (b.inv.app E)) := by
  let A := SheafOfModules.{u} (ringCatSheaf T)
  let B := SheafOfModules.{u} (ringCatSheaf (T.over V))
  letI := derived_monoidal_structure T
  letI := derived_monoidal_structure (T.over V)
  letI := derived_symmetric_monoidal_tensor T
  letI := derived_symmetric_monoidal_tensor (T.over V)
  letI := (derivedSheafMonoidalClosed T).some
  letI := (derivedSheafMonoidalClosed (T.over V)).some
  let dual := (MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory A))
  let dualSlice := (MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory B))
  let L := Sheaf.ringedToposTotalLeftPullback R T v
  let LSlice := Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice
  let resEt := Sheaf.ringedToposTotalLeftPullback R (R.over U) rEt
  let resFl := Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl
  letI : resFl.Braided := Sheaf.pullback_symmetric_monoidal T (T.over V) rFl
  let b : L ⋙ resFl ≅ resEt ⋙ LSlice :=
    Stack.ringedToposDerivedPullbackSquareIso rEt rFl v vSlice square
  have hComparisonIso
      (E : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :
      IsIso (monoidalInternalDualComparison resFl (L.obj E)) := by
    let P := L.obj E
    let sourceDual :=
      letI := derivedSheafMonoidalClosedData T
      (ihom P).obj (𝟙_ (DerivedCategory A))
    let sourceAdj :=
      letI := derivedSheafMonoidalClosedData T
      ihom.adjunction P
    let targetAdj :=
      letI := derivedSheafMonoidalClosedData (T.over V)
      ihom.adjunction (resFl.obj P)
    let canonicalComparison :=
      letI := derivedSheafMonoidalClosedData T
      letI := derivedSheafMonoidalClosedData (T.over V)
      monoidalInternalDualComparison resFl P
    haveI : IsIso canonicalComparison :=
      derivedSliceDualComparison_isIso V T rFl eFl hStructFl P
    let sourceIso := sourceAdj.rightAdjointUniq (ihom.adjunction P)
    let targetIso := targetAdj.rightAdjointUniq (ihom.adjunction (resFl.obj P))
    have sourceEvaluation :
        P ◁ sourceIso.hom.app (𝟙_ (DerivedCategory A)) ≫ (ihom.ev P).app _ =
          sourceAdj.counit.app _ :=
      sourceAdj.rightAdjointUniq_hom_app_counit _ _
    have targetEvaluation :
        resFl.obj P ◁ targetIso.hom.app (𝟙_ (DerivedCategory B)) ≫
          (ihom.ev (resFl.obj P)).app _ = targetAdj.counit.app _ :=
      targetAdj.rightAdjointUniq_hom_app_counit _ _
    have canonicalEvaluation :
        resFl.obj P ◁ canonicalComparison ≫ targetAdj.counit.app (𝟙_ (DerivedCategory B)) =
          Functor.LaxMonoidal.μ resFl P (sourceDual) ≫
            resFl.map (sourceAdj.counit.app (𝟙_ (DerivedCategory A))) ≫
              Functor.OplaxMonoidal.η resFl := by
      letI := derivedSheafMonoidalClosedData T
      letI := derivedSheafMonoidalClosedData (T.over V)
      exact resFl.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev P
    have comparisonEvaluation :
        resFl.obj P ◁ monoidalInternalDualComparison resFl P ≫
          (ihom.ev (resFl.obj P)).app (𝟙_ (DerivedCategory B)) =
          Functor.LaxMonoidal.μ resFl P ((ihom P).obj (𝟙_ (DerivedCategory A))) ≫
            resFl.map ((ihom.ev P).app (𝟙_ (DerivedCategory A))) ≫
              Functor.OplaxMonoidal.η resFl :=
      resFl.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev P
    have comparisonSquare :
        resFl.map (sourceIso.hom.app (𝟙_ (DerivedCategory A))) ≫
          monoidalInternalDualComparison resFl P =
          canonicalComparison ≫ targetIso.hom.app (𝟙_ (DerivedCategory B)) := by
      apply uncurry_injective
      simp only [uncurry_eq, whiskerLeft_comp, Category.assoc]
      rw [comparisonEvaluation, Functor.LaxMonoidal.μ_natural_right_assoc,
        ← resFl.map_comp_assoc, sourceEvaluation, targetEvaluation, canonicalEvaluation]
    change IsIso (monoidalInternalDualComparison resFl P)
    rw [show monoidalInternalDualComparison resFl P =
        inv (resFl.map (sourceIso.hom.app (𝟙_ (DerivedCategory A)))) ≫
          canonicalComparison ≫ targetIso.hom.app (𝟙_ (DerivedCategory B)) by
      rw [← comparisonSquare, IsIso.inv_hom_id_assoc]]
    infer_instance
  refine ⟨NatIso.ofComponents
    (fun E => by
      letI := hComparisonIso E.unop
      exact asIso (monoidalInternalDualComparison resFl (L.obj E.unop)) ≪≫
        asIso (dualSlice.map (Quiver.Hom.op (b.inv.app E.unop))))
    (by
      intro E E' f
      simp only [Iso.trans_hom, asIso_hom]
      simpa [Functor.comp_map, Functor.op_map, dual, dualSlice] using
        derivedDual_sliceComparison_naturality L resFl resEt LSlice b E E' f
      ), ?_⟩
  intro E
  rfl

end HodgeAtoms
