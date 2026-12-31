module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart.degree_one

/-!
# The comparison of a chart in degree one
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The transformation of complexes around a square of additive functors, between two maps of functors and
two maps of complexes, in one degree and after a map into the term of the complex. -/
private theorem square_degree {A B B' E : Type*} [Category* A] [Category* B] [Category* B'] [Category* E]
    [Preadditive A] [Preadditive B] [Preadditive B'] [Preadditive E] (Q : A ⥤ B) (F G : B ⥤ E) (H : A ⥤ B')
    (K : B' ⥤ E) [Q.Additive] [F.Additive] [G.Additive] [H.Additive] [K.Additive] (ρ : G ≅ F)
    (σ : Q ⋙ G ⟶ H ⋙ K) (X : CochainComplex A ℤ) {Y Z : CochainComplex B' ℤ}
    (α : (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj X ⟶ Y) (β : Y ⟶ Z) {W : CochainComplex E ℤ}
    (γ : (K.mapHomologicalComplex (ComplexShape.up ℤ)).obj Z ⟶ W) (i : ℤ) {N : A} (y : N ⟶ X.X i) :
    F.map (Q.map y) ≫
        (((NatIso.mapHomologicalComplex ρ (ComplexShape.up ℤ)).inv.app
            ((Q.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫ (mapCochainSquare σ).app X ≫
          (K.mapHomologicalComplex (ComplexShape.up ℤ)).map α ≫
            (K.mapHomologicalComplex (ComplexShape.up ℤ)).map β) ≫ γ).f i =
      ρ.inv.app (Q.obj N) ≫ σ.app N ≫ K.map (H.map y ≫ α.f i ≫ β.f i) ≫ γ.f i := by
  have h₁ : F.map (Q.map y) ≫ ρ.inv.app (Q.obj (X.X i)) = ρ.inv.app (Q.obj N) ≫ G.map (Q.map y) :=
    ρ.inv.naturality (Q.map y)
  have h₂ : G.map (Q.map y) ≫ σ.app (X.X i) = σ.app N ≫ K.map (H.map y) := σ.naturality y
  have h₃ : (((NatIso.mapHomologicalComplex ρ (ComplexShape.up ℤ)).inv.app
            ((Q.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫ (mapCochainSquare σ).app X ≫
          (K.mapHomologicalComplex (ComplexShape.up ℤ)).map α ≫
            (K.mapHomologicalComplex (ComplexShape.up ℤ)).map β) ≫ γ).f i =
      ρ.inv.app (Q.obj (X.X i)) ≫ σ.app (X.X i) ≫ K.map (α.f i) ≫ K.map (β.f i) ≫ γ.f i := by
    simp only [HomologicalComplex.comp_f, Category.assoc, mapCochainSquare_app_f]
    rfl
  rw [h₃, reassoc_of% h₁, reassoc_of% h₂]
  simp only [K.map_comp, Category.assoc]

/-- Regrouping of the maps in one degree of the comparison on a chart. -/
private theorem degree_tail {A B : Type*} [Category* A] [Category* B] (K : A ⥤ B) {x₀ x₁ x₂ x₃ : B}
    {b₀ a₀ a₁ a₂ a₃ b₁ : A} (o : x₀ ⟶ x₁) (σ : x₁ ⟶ K.obj b₀) (q : b₀ ⟶ a₀) (b : a₀ ⟶ a₁) (c : a₁ ⟶ a₃)
    (d : K.obj a₃ ⟶ x₂) (t : x₂ ⟶ x₃) (s : a₁ ⟶ a₂) (q' : a₀ ⟶ b₀) (k : b₀ ⟶ a₂) (hb : b ≫ s = q' ≫ k)
    (hq : q ≫ q' = 𝟙 b₀) (s' : a₃ ⟶ b₁) (e : a₂ ⟶ b₁) (hc : c ≫ s' = s ≫ e) (k' : K.obj b₁ ⟶ x₃)
    (hd : d ≫ t = K.map s' ≫ k') :
    (o ≫ σ ≫ K.map (q ≫ b ≫ c) ≫ d) ≫ t = o ≫ σ ≫ K.map (k ≫ e) ≫ k' := by
  have hm : (q ≫ b ≫ c) ≫ s' = k ≫ e := by
    rw [Category.assoc, Category.assoc, hc, reassoc_of% hb, reassoc_of% hq]
  rw [← hm, K.map_comp _ s']
  simp only [Category.assoc, hd]

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
  (v : RingedToposMorphism R T) (rEt : RingedToposMorphism R (R.over U))
  (rFl : RingedToposMorphism T (T.over V)) (vSlice : RingedToposMorphism (R.over U) (T.over V))
  (square : RingedToposMorphism.Iso (rEt.comp vSlice) (v.comp rFl))
  (restrictionEt : modulePullback R (R.over U) rEt ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
  (restrictionFl : modulePullback T (T.over V) rFl ≅ SheafOfModules.overFunctor (ringCatSheaf T) V)

set_option backward.isDefEq.respectTransparency false in
/-- For a complex `P` of `R`-modules, the transformation of the restricted pullback of the signed dual of
`P` around the square of the slices, followed by the comparison with the signed dual of the pullback of the
restriction of `P`, is in degree one the comparison on the chart for the term of `P` in degree minus one. -/
theorem chartDualComparison_degree_one
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive]
    [(modulePullback R T v).Additive]
    [(modulePullback (R.over U) (T.over V) vSlice).Additive]
    [(modulePullback R (R.over U) rEt).Additive]
    [(modulePullback T (T.over V) rFl).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    let overEt := SheafOfModules.overFunctor.{w} (ringCatSheaf R) U
    let overFl := SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
    let cochainEt := NatIso.mapHomologicalComplex restrictionEt (ComplexShape.up ℤ)
    let cochainFl := NatIso.mapHomologicalComplex restrictionFl (ComplexShape.up ℤ)
    let σ := (modulePullbackCompIso v rFl).symm ≪≫
      (modulePullbackTwoIso.{w} (R := R) (S := T.over V) (f := rEt.comp vSlice)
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
    let dualR := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))
    let dualT := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))
    let s : ((sheafCochainDual R).obj (op P)).X 1 ≅ dualR.obj (op (P.X (-1))) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    let t : ((sheafCochainDual (T.over V)).obj (op (Fs.obj PU))).X 1 ≅
        dualT.obj (op ((Fs.obj PU).X (-1))) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    overFl.map ((modulePullback R T v).map s.inv) ≫
        (ψ ≫ pullbackCochainDualComparison (R.over U) (T.over V) vSlice PU).f 1 ≫ t.hom =
      chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl (P.X (-1)) := by
  letI : (modulePullback R (R.over U) rEt).Monoidal := modulePullbackMonoidal R (R.over U) rEt
  letI : (modulePullback (R.over U) (T.over V) vSlice).Monoidal :=
    modulePullbackMonoidal (R.over U) (T.over V) vSlice
  refine Eq.trans ?_ (chartDualComparison_eq U V R T v rEt rFl vSlice square restrictionEt restrictionFl
    (P.X (-1))).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (square_degree (modulePullback R T v) (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)
    (modulePullback T (T.over V) rFl) (modulePullback R (R.over U) rEt) (modulePullback (R.over U) (T.over V) vSlice) restrictionFl
    ((modulePullbackCompIso v rFl).symm ≪≫ (modulePullbackTwoIso.{w} (R := R) (S := T.over V)
      (f := rEt.comp vSlice) (f' := v.comp rFl) square).symm ≪≫ modulePullbackCompIso rEt vSlice).hom
    ((sheafCochainDual R).obj (op P)) (pullbackCochainDualComparison R (R.over U) rEt P)
    ((sheafCochainDual (R.over U)).map
      ((NatIso.mapHomologicalComplex restrictionEt (ComplexShape.up ℤ)).app P).inv.op)
    (pullbackCochainDualComparison (R.over U) (T.over V) vSlice (((SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) 1 _)).trans ?_)
  refine degree_tail (modulePullback (R.over U) (T.over V) vSlice) _ _ _ _ _ _ _ _ _ _
    (pullbackCochainDualComparison_f R (R.over U) rEt P 1) ?_ _ _
    (sheafCochainDual_map_one (R.over U) ((NatIso.mapHomologicalComplex restrictionEt (ComplexShape.up ℤ)).app P).inv) _
    (pullbackCochainDualComparison_f (R.over U) (T.over V) vSlice (((SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) 1)
  exact (((modulePullback R (R.over U) rEt).map_comp _ _).symm.trans (congrArg (modulePullback R (R.over U) rEt).map
    (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1).inv_hom_id)).trans
      ((modulePullback R (R.over U) rEt).map_id _)

end HodgeAtoms.Stack
