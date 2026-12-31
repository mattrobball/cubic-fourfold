module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.ringMapPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.transferDifference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public section
open Opposite CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal
universe w

variable {D : Type (w+1)} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
  [HasSheafify J AddCommGrpCat.{w+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
  {A B C : Sheaf J CommRingCat.{w+1}}
  (α : A ⟶ B) (β : B ⟶ C)
  [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf B))]
  [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf C))]

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the pullback of the degree zero generator difference through a ring square. -/
theorem ringMapSquareGenerator
    {D' : Type (w+1)} [SmallCategory D'] {J' : GrothendieckTopology D'}
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [HasSheafify J' AddCommGrpCat.{w+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    {A' B' C' : Sheaf J' CommRingCat.{w+1}} (α' : A' ⟶ B') (β' : B' ⟶ C')
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf B'))]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf C'))]
    (g : RingedToposMorphism C C')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (b : (ringedInverseImage g.geometric).obj B ⟶ B')
    (ha : (ringedInverseImage g.geometric).map α ≫ b = a ≫ α') :
    let f : RingedToposMorphism B B' := ⟨g.geometric, b⟩
    let p : RingedToposMorphism B C' := ⟨g.geometric, b ≫ β'⟩
    let i := ringedToposMorphismOfRingMap β
    let j := ringedToposMorphismOfRingMap β'
    ∀ (σ : RingedToposMorphism.Iso p (i.comp g)) (τ : RingedToposMorphism.Iso p (f.comp j)),
    σ.toGeometricIso.alpha = (Functor.leftUnitor g.geometric.L).symm →
    τ.toGeometricIso.alpha = (Functor.rightUnitor g.geometric.L).symm →
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C i).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B' C' j).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B B' f).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso C C' g).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' p).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' (i.comp g)).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' (f.comp j)).choose
    let L := cotangentCochainComplexOfSheafMap α
    let r := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso σ).trans (modulePullbackCompIso i g)).symm (ComplexShape.up ℤ)
    let t := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso τ).trans (modulePullbackCompIso f j)).symm (ComplexShape.up ℤ)
    let x :=
      (r.hom.app L ≫ t.inv.app L ≫
        ((modulePullback B' C' j).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (cotangentTransferComplexMap α α' f a ha))

    let L' := cotangentCochainComplexOfSheafMap α'
    let e := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap α)).extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
    let e' := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap α')).extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
    ∀ {V : D} {U : D'} (q : (g.geometric.L.obj
      ((presheafToSheaf J (Type (w+1))).obj (yoneda.obj V))).obj.obj (op U))
      (z : B.obj.obj (op V)),
    let m := e.val.app (op V) (cotangentSheafGenerator α 0 V (MvPolynomial.X z) -
        cotangentSheafGenerator α 0 V (MvPolynomial.X (0 : B.obj.obj (op V))))
    let m' := e'.val.app (op U) (cotangentSheafGenerator α' 0 U
        (MvPolynomial.X (cotangentPulledBackRingSections g.geometric b q z)) -
        cotangentSheafGenerator α' 0 U (MvPolynomial.X (0 : B'.obj.obj (op U))))
    ((x.f 0).val.app (op U)).hom (modulePullbackPointValue g _ q
       ((modulePullbackUnitOnTypes i (L.X 0)).hom.app (op V) m)) =
       (modulePullbackUnitOnTypes j (L'.X 0)).hom.app (op U) m' := by
  intro f p i j σ τ hσ hτ L r t x L' e e' V U q z m m'
  let v := ((sheafificationAdjunction J (Type (w+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)
  let u := ((sheafificationAdjunction J' (Type (w+1))).unit.app (yoneda.obj U)).app (op U) (𝟙 U)
  have h₁ : modulePullbackPointValue i (L.X 0) v m =
      (modulePullbackUnitOnTypes i (L.X 0)).hom.app (op V) m :=
    (modulePullbackPointValue_eq i (L.X 0) v m).trans (evaluateDirectImageSection_tautological ((SheafOfModules.toSheaf (ringCatSheaf C) ⋙
      sheafCompose J (forget AddCommGrpCat.{w+1})).obj ((modulePullback B C i).obj (L.X 0))) _)
  have h₂ : modulePullbackPointValue j (L'.X 0) u m' =
      (modulePullbackUnitOnTypes j (L'.X 0)).hom.app (op U) m' :=
    (modulePullbackPointValue_eq j (L'.X 0) u m').trans (evaluateDirectImageSection_tautological ((SheafOfModules.toSheaf (ringCatSheaf C') ⋙
      sheafCompose J' (forget AddCommGrpCat.{w+1})).obj ((modulePullback B' C' j).obj (L'.X 0))) _)
  have h := ringMapSquarePoint β β' g b σ τ hσ hτ (L.X 0) q m
  let l := (cotangentTransferComplexMap α α' f a ha).f 0
  have h₃ : (l.val.app (op U)).hom (modulePullbackPointValue f (L.X 0) q m) = m' :=
    transferGeneratorDifference α α' f a ha q z
  rw [← h₁, ← h₂]
  refine (congrArg (fun y => (((modulePullback B' C' j).map l).val.app (op U)).hom y) h).trans ?_
  exact (modulePullbackPointValue_naturality j l u _).trans
    (congrArg (modulePullbackPointValue j (L'.X 0) u) h₃)
end HodgeAtoms.Stack.CotangentLocal
