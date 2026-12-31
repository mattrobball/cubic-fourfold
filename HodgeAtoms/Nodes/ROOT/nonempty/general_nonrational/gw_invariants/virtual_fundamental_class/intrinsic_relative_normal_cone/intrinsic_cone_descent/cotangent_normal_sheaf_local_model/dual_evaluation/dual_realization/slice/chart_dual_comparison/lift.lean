module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison.degree_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart.degree_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

/-!
# The lift of a dual map to a chart, compared with the dual on the chart
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- Cancelling the comparison of a term in an equation between composites. -/
private theorem comp_eq_of_square {A : Type*} [Category* A] {a b c d e f g : A} (β : a ⟶ b) (x : b ⟶ c)
    (k : c ⟶ d) (t : d ⟶ e) (j : a ⟶ f) (i : f ⟶ g) (l : g ⟶ d) (y : b ⟶ e) (n : a ⟶ e)
    (h₁ : β ≫ x ≫ k = j ≫ i ≫ l) (h₂ : x ≫ k ≫ t = y) (h₃ : j ≫ i ≫ l ≫ t = n) : β ≫ y = n := by
  rw [← h₂, ← h₃]
  simpa only [Category.assoc] using congrArg (· ≫ t) h₁

/-- A map followed by the counit, when the counit is known after an isomorphism. -/
private theorem map_comp_counit {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B) {a b c : A} {d m : B}
    (f : a ⟶ b) (i : b ≅ c) (g : F.obj b ⟶ d) (j : d ⟶ m) (ε : F.obj c ⟶ m)
    (h : F.map i.inv ≫ g ≫ j = ε) : (F.map f ≫ g) ≫ j = F.map (f ≫ i.hom) ≫ ε := by
  rw [← h, F.map_comp]
  simp only [Category.assoc]
  rw [← F.map_comp_assoc i.hom, i.hom_inv_id, F.map_id, Category.id_comp]

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{u + 1}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify (K.over V) AddCommGrpCat.{u + 1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  (R : Sheaf J CommRingCat.{u + 1}) (T : Sheaf K CommRingCat.{u + 1})
  (v : RingedToposMorphism R T) (rEt : RingedToposMorphism R (R.over U))
  (rFl : RingedToposMorphism T (T.over V)) (vSlice : RingedToposMorphism (R.over U) (T.over V))
  (square : RingedToposMorphism.Iso (rEt.comp vSlice) (v.comp rFl))
  (restrictionEt : modulePullback R (R.over U) rEt ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
  (restrictionFl : modulePullback T (T.over V) rFl ≅ SheafOfModules.overFunctor (ringCatSheaf T) V)
  [(SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) U).Additive]
  [(SheafOfModules.overFunctor.{u + 1} (ringCatSheaf T) V).Additive]
  [(modulePullback R T v).Additive] [(modulePullback (R.over U) (T.over V) vSlice).Additive]
  [(modulePullback R (R.over U) rEt).Additive] [(modulePullback T (T.over V) rFl).Additive]

set_option backward.isDefEq.respectTransparency false in
/-- Let `f` be a map from the restriction of a complex `P` to the chart to the two-term complex of the
direct image of `d : M ⟶ G`, and let `β₁` be a map from the dual of `M` to the restriction of the pullback of
the dual of the term of `P` in degree minus one which lifts, along the comparison of the restricted dual of
`P` with the dual of the restriction, the dual of the map adjoint to `f`. Then `β₁` followed by the comparison
of duals on the chart is minus the dual of the map adjoint to the component of `f` in degree minus one. -/
theorem lift_comp_chartDualComparison (P : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf R)) ℤ)
    {M G : SheafOfModules.{u + 1} (ringCatSheaf (T.over V))} (d : M ⟶ G)
    (Ξ : TwoTermDualData (R.over U) (T.over V) vSlice d) :
    let overEt := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) U
    let overFl := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf T) V
    let cochainEt := NatIso.mapHomologicalComplex restrictionEt (ComplexShape.up ℤ)
    let cochainFl := NatIso.mapHomologicalComplex restrictionFl (ComplexShape.up ℤ)
    let σ := (modulePullbackCompIso v rFl).symm ≪≫
      (modulePullbackTwoIso.{u + 1} (R := R) (S := T.over V) (f := rEt.comp vSlice)
        (f' := v.comp rFl) square).symm ≪≫ modulePullbackCompIso rEt vSlice
    let Fv := (modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)
    let Fs := (modulePullback (R.over U) (T.over V) vSlice).mapHomologicalComplex (ComplexShape.up ℤ)
    let PU := (overEt.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
    let ψ : (overFl.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (Fv.obj ((sheafCochainDual R).obj (op P))) ⟶ Fs.obj ((sheafCochainDual (R.over U)).obj (op PU)) :=
      cochainFl.inv.app (Fv.obj ((sheafCochainDual R).obj (op P))) ≫
        (mapCochainSquare σ.hom).app ((sheafCochainDual R).obj (op P)) ≫
          Fs.map (pullbackCochainDualComparison R (R.over U) rEt P) ≫
            Fs.map ((sheafCochainDual (R.over U)).map (cochainEt.app P).inv.op)
    let dualR := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))
    let dualT := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (T.over V))))
    let s : ((sheafCochainDual R).obj (op P)).X 1 ≅ dualR.obj (op (P.X (-1))) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    ∀ (f : PU ⟶ (cochainDoubleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))) (-1)).obj
          (Arrow.mk ((moduleDirectImage vSlice).map d)))
      (β₁ : dualT.obj (op M) ⟶ overFl.obj ((modulePullback R T v).obj (dualR.obj (op (P.X (-1))))))
      (_ : β₁ ≫ overFl.map ((modulePullback R T v).map s.inv) ≫
          (ψ ≫ pullbackCochainDualComparison (R.over U) (T.over V) vSlice PU).f 1 =
        doubleInclusion (Arrow.mk (dualT.map d.op)) ≫ Ξ.dualIso.inv.f 1 ≫
          ((sheafCochainDual (T.over V)).map (Fs.map f ≫ Ξ.counitChain).op).f 1),
      β₁ ≫ chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl (P.X (-1)) =
        -dualT.map ((modulePullback (R.over U) (T.over V) vSlice).map (f.f (-1) ≫
            (HomologicalComplex.doubleXIso₀ ((moduleDirectImage vSlice).map d)
              (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom) ≫
          (modulePullbackDirectImageCounit (R.over U) (T.over V) vSlice).app M).op := by
  refine fun f β₁ hβ₁ => ?_
  refine (comp_eq_of_square β₁ _ _ _ _ _ _ _ _ hβ₁ (chartDualComparison_degree_one U V R T v rEt rFl vSlice
    square restrictionEt restrictionFl P) (Ξ.comp_dual_map_one
      (((modulePullback (R.over U) (T.over V) vSlice).mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫
        Ξ.counitChain))).trans ?_
  refine congrArg (fun k => -(MonoidalClosed.internalHom.flip.obj
    (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (T.over V))))).map (Quiver.Hom.op k)) ?_
  exact map_comp_counit (modulePullback (R.over U) (T.over V) vSlice) (f.f (-1))
    (HomologicalComplex.doubleXIso₀ ((moduleDirectImage vSlice).map d)
      (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)) (Ξ.counitChain.f (-1)) _ _ Ξ.counitChain_neg_one

end HodgeAtoms.Stack
