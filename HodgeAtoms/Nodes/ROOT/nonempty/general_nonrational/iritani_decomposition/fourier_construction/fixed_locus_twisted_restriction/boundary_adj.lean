module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.adj_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.direct_exact
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row_short_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.identity_triangle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_cech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.exact_boundary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp.api
public section
namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory Opposite CategoryTheory.Sheaf AlgebraicTopology
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "cochain" => ComplexShape.up ℤ
variable {C D E : Type 1} [SmallCategory C] [SmallCategory D] [SmallCategory E]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [H.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasWeakSheafify H AddCommGrpCat.{1}] [H.WEqualsLocallyBijective AddCommGrpCat.{1}]
  {A B : Sheaf J CommRingCat.{1}} {R : Sheaf K CommRingCat.{1}} {R' : Sheaf H CommRingCat.{1}}
open PresheafCotangent PresheafPolynomial
set_option cleanup.letToHave false

attribute [local instance] _root_.Child1
open DerivedCategory
/-- The connecting map is natural with the shift induced by direct image.
The correction from the smooth complex is compared before applying the
invertible first projection, so need not itself be invertible. -/
theorem bigJFixed_boundary_adj
    (t : A ⟶ B) (d : RingedToposMorphism B R) (p : RingedToposMorphism R R')
    (f : RingedToposMorphism B R')
    (q : RingedToposMorphism B B) (iq : RingedToposMorphism.Iso q (RingedToposMorphism.id _))
    (δ : RingedToposMorphism.Iso (d.comp p) (q.comp f))
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf B))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R'))]
    {ζ : (ringedToposTotalLeftPullback B R d).obj
      (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap t)) ⟶
      DerivedCategory.Q.obj (cotangentTowerRow ((ringedInverseImage d.geometric).map t) d.structureMap).X₁}
    {ζ' : (ringedToposTotalLeftPullback B R' f).obj
      (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap t)) ⟶
      DerivedCategory.Q.obj (cotangentTowerRow ((ringedInverseImage f.geometric).map t) f.structureMap).X₁}
    (hd : IsCotangentTowerPullbackDerivedMap t d ζ) (hf : IsCotangentTowerPullbackDerivedMap t f ζ') :
    let u := (ringedInverseImage d.geometric).map t
    let u' := (ringedInverseImage f.geometric).map t
    let v := d.structureMap
    let v' := f.structureMap

    let X := cotangentTowerRow u v
    let Y := cotangentTowerRow u' v'
    let M := Q.obj (cotangentCochainComplexOfSheafMap t)
    let T := ringedToposTotalLeftPullback R R' p
    let D₀ := ringedToposTotalLeftPullback B R d
    let D₁ := ringedToposTotalLeftPullback B R' f
    let x := (triangleOfSES (cotangentTowerRow_shortExact u v)).mor₃
    let y := (triangleOfSES (cotangentTowerRow_shortExact u' v')).mor₃
    ∀ {z : X.X₃ ⟶ cotangentCochainComplexOfSheafMap v}
      {z' : Y.X₃ ⟶ cotangentCochainComplexOfSheafMap v'},
      IsCotangentTowerComparison u v z → IsCotangentTowerComparison u' v' z' →
      ∀ (r : Q.obj X.X₃ ≅ Q.obj (cotangentCochainComplexOfSheafMap v))
        (s : Q.obj Y.X₃ ≅ Q.obj (cotangentCochainComplexOfSheafMap v')),
      r.hom = Q.map z → s.hom = Q.map z' →
      ∀ {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf B))} (a : K ⟶ M),
      ∃ (i : T.obj ((D₀.obj K)⟦(1 : ℤ)⟧) ≅ (D₁.obj K)⟦(1 : ℤ)⟧)
        (h : T.obj ((Q.obj X.X₁)⟦(1 : ℤ)⟧) ⟶ (Q.obj Y.X₁)⟦(1 : ℤ)⟧),
        T.map (r.inv ≫ x) ≫ h = ringedToposCotangentBaseChange d f q p δ ≫ s.inv ≫ y ∧
        T.map ((D₀.map a ≫ ζ)⟦(1 : ℤ)⟧') ≫ h = i.hom ≫ (D₁.map a ≫ ζ')⟦(1 : ℤ)⟧' ∧
        let e := ringedToposIsoSymm (δ.trans ((ringedToposCompWhiskerFirstIso iq f).trans (RingedToposMorphism.leftUnitor f)))
        letI := unboundedTotalDirectImageCommShift p
        letI : T.CommShift ℤ := (derivedPullbackDirectImageAdjunction R R' p).derivedAdj.leftAdjointCommShift ℤ
        let j := ringedToposPastedPullbackComp d p f e
        i = (T.commShiftIso (1 : ℤ)).app _ ≪≫
            (shiftFunctor _ (1 : ℤ)).mapIso (j.app K) := by
  intro u u' v v' X Y M T D₀ D₁ x y z z' hz hz' r s hr hs K₀ a
  let e := ringedToposIsoSymm (δ.trans ((ringedToposCompWhiskerFirstIso iq f).trans (RingedToposMorphism.leftUnitor f)))
  have he := bigJFixed_identity_triangle d p f q iq δ
  dsimp only at he
  let χ := RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso ≪≫
      RingedToposMorphism.inverseImageCompositionComparison d.geometric p.geometric
  have hb : (ringedInverseImage p.geometric).map v ≫ p.structureMap = χ.inv.app B ≫ v' := by
    rw [← he]
    exact (RingedToposMorphism.squareBaseRingMap d f q p δ).2
  have hbase : ringedToposCotangentBaseChange d f q p δ =
      ringedToposCotangentMap v v' p (χ.inv.app B) hb := by
    rw [ringedToposCotangentBaseChange_def]
    dsimp only
    congr 1
  have hg := ringedToposTotalLeftPullback_coherence.{1}.2.1 d
  have hp := ringedToposTotalLeftPullback_coherence.{1}.2.1 p
  have hf' := ringedToposTotalLeftPullback_coherence.{1}.2.1 f
  have hc := ringedToposTotalLeftPullback_coherence.{1}.2.1 (d.comp p)
  let := hg.choose
  let := hp.choose
  let := hf'.choose
  let := hc.choose
  let := hg.choose_spec
  let := hp.choose_spec
  let := hf'.choose_spec
  let := hc.choose_spec
  obtain ⟨m,hm,hn⟩ := bigJFixed_tower_natural t d p f e hd hf hb hz hz'
  let N := ringedToposPullbackCochainComparison R R' p
  let w := N.app X.X₁ ≫ Q.map m.τ₁
  let w' := N.app X.X₃ ≫ Q.map m.τ₃
  let j : D₀ ⋙ T ≅ D₁ :=
    (totalPullbackCompositionComparison d p).symm ≪≫ (totalPullbackTwoMorphismComparison e).symm
  have hj : j = ringedToposPastedPullbackComp d p f e := by
    have hs : j.symm = (ringedToposPastedPullbackComp d p f e).symm :=
      Iso.ext (ringedToposPastedPullbackComp_inv d p f e).symm
    exact congrArg Iso.symm hs
  have hl : T.map ζ ≫ w = j.hom.app M ≫ ζ' := hm.trans (Category.assoc _ _ _).symm
  have ht : w' ≫ s.hom = T.map r.hom ≫ ringedToposCotangentBaseChange d f q p δ := by
    unfold w'
    rw [hr,hs,hbase,Category.assoc]
    exact hn
  let := unboundedTotalDirectImageCommShift p
  let adj := (derivedPullbackDirectImageAdjunction R R' p).derivedAdj
  let : T.CommShift ℤ := adj.leftAdjointCommShift ℤ
  have : adj.CommShift ℤ := adj.commShift_of_rightAdjoint ℤ
  have : (unboundedTotalDirectImage p).IsTriangulated := bigJFixed_direct_exact p
  have : T.IsTriangulated := adj.isTriangulated_leftAdjoint
  have : NatTrans.CommShift (ringedToposPullbackCochainComparison R R' p) ℤ := bigJFixed_adj_shift p
  let J := T.commShiftIso (1 : ℤ)
  refine ⟨J.app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso (j.app K₀),
    J.hom.app _ ≫ w⟦(1 : ℤ)⟧', ?_, ?_, by rw [hj]⟩
  · have h : T.map x ≫ J.hom.app (Q.obj X.X₁) ≫ w⟦(1 : ℤ)⟧' = w' ≫ y :=
      (bigJFixed_boundary_cone _ T N (cotangentTowerRow_shortExact u v) (cotangentTowerRow_shortExact u' v') m).trans (Category.assoc _ _ _).symm
    apply (cancel_epi (T.map r.hom)).mp
    erw [← Category.assoc, ← T.map_comp, r.hom_inv_id_assoc, h,
      ← Category.assoc (T.map r.hom) (ringedToposCotangentBaseChange d f q p δ), ← ht]
    exact ((Category.assoc w' s.hom (s.inv ≫ y)).trans (congrArg (w' ≫ ·) (s.hom_inv_id_assoc y))).symm
  · have hn' : T.map (D₀.map a ≫ ζ) ≫ w = j.hom.app K₀ ≫ D₁.map a ≫ ζ' := by
      rw [T.map_comp, Category.assoc, hl, ← Category.assoc]
      exact (congrArg (fun f => f ≫ ζ') (j.hom.naturality a)).trans (Category.assoc _ _ _)
    change _ = (J.hom.app _ ≫ (j.hom.app K₀)⟦(1 : ℤ)⟧') ≫ _
    have eq := J.hom.naturality (D₀.map a ≫ ζ)
    dsimp only [Functor.comp_map] at eq
    rw [← Category.assoc, eq, Category.assoc, ← Functor.map_comp, hn',
      Functor.map_comp, Category.assoc]

end HodgeAtoms.Stack
