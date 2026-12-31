module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.ringCanonical
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.identity_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.transfer_naturality
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open CotangentLocal
universe w
variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B C : Sheaf J CommRingCat.{w}}
  (α : A ⟶ B) (β : B ⟶ C)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))]

attribute [local irreducible] ringedInverseImage
attribute [local implicit_reducible] ringedToposMorphismOfRingMap RingedToposMorphism.id
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A map of ring towers and the two projections to the respective middle rings
give a commutative cube of polynomial cotangent cochains. -/
theorem coneSpecialization_transferCube
    {D' : Type w} [SmallCategory D'] {J' : GrothendieckTopology D'}
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A' B' C' : Sheaf J' CommRingCat.{w}} (α' : A' ⟶ B') (β' : B' ⟶ C')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C'))]
    (g : RingedToposMorphism C C')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (b : (ringedInverseImage g.geometric).obj B ⟶ B')
    (ha : (ringedInverseImage g.geometric).map α ≫ b = a ≫ α')
    (hb : (ringedInverseImage g.geometric).map β ≫ g.structureMap = b ≫ β') :
    let f : RingedToposMorphism B B' := ⟨g.geometric, b⟩
    let p : RingedToposMorphism B C' := ⟨g.geometric, b ≫ β'⟩
    let i := ringedToposMorphismOfRingMap β
    let j := ringedToposMorphismOfRingMap β'
    let hc : (ringedInverseImage g.geometric).map (α ≫ β) ≫ g.structureMap = a ≫ (α' ≫ β') := by
      rw [Functor.map_comp, Category.assoc, hb, ← Category.assoc, ha, Category.assoc]
    let he : (ringedInverseImage g.geometric).map (𝟙 B) ≫ b = b ≫ 𝟙 B' := by simp
    let hd : (ringedInverseImage g.geometric).map (𝟙 B ≫ β) ≫ g.structureMap =
        b ≫ (𝟙 B' ≫ β') := by simpa only [Category.id_comp] using hb
    ∃ (σ : RingedToposMorphism.Iso p (i.comp g)) (τ : RingedToposMorphism.Iso p (f.comp j)),
    σ.toGeometricIso.alpha = (Functor.leftUnitor g.geometric.L).symm ∧
    τ.toGeometricIso.alpha = (Functor.rightUnitor g.geometric.L).symm ∧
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
    let f₁ := RingedToposMorphism.id B
    let g₁ := RingedToposMorphism.id C
    let u := RingedToposMorphism.inverseImageIdentityComparison J
    let a₁ := u.hom.app A ≫ α
    let ha₁ : (ringedInverseImage f₁.geometric).map α ≫ f₁.structureMap = a₁ ≫ 𝟙 B := by
      rw [Category.comp_id]; exact u.hom.naturality α
    let hb₁ : (ringedInverseImage g₁.geometric).map (α ≫ β) ≫ g₁.structureMap = a₁ ≫ (𝟙 B ≫ β) := by
      rw [Category.id_comp, show a₁ = u.hom.app A ≫ α from rfl, Category.assoc]; exact u.hom.naturality (α ≫ β)
    letI := (modulePullback_preserves_kflat_and_quasi_iso B B f₁).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso C C g₁).choose
    let E := (NatIso.mapHomologicalComplex (modulePullbackIdIso B) (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    let G := (NatIso.mapHomologicalComplex (modulePullbackIdIso C) (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    let x := E.inv.app (cotangentCochainComplexOfSheafMap α) ≫
      cotangentTransferComplexMap α (𝟙 B) f₁ a₁ ha₁
    let y := G.inv.app (cotangentCochainComplexOfSheafMap (α ≫ β)) ≫
      cotangentTransferComplexMap (α ≫ β) (𝟙 B ≫ β) g₁ a₁ hb₁
    let f₁' := RingedToposMorphism.id B'
    let g₁' := RingedToposMorphism.id C'
    let u' := RingedToposMorphism.inverseImageIdentityComparison J'
    let a₁' := u'.hom.app A' ≫ α'
    let ha₁' : (ringedInverseImage f₁'.geometric).map α' ≫ f₁'.structureMap = a₁' ≫ 𝟙 B' := by
      rw [Category.comp_id]; exact u'.hom.naturality α'
    let hb₁' : (ringedInverseImage g₁'.geometric).map (α' ≫ β') ≫ g₁'.structureMap = a₁' ≫ (𝟙 B' ≫ β') := by
      rw [Category.id_comp, show a₁' = u'.hom.app A' ≫ α' from rfl, Category.assoc]; exact u'.hom.naturality (α' ≫ β')
    letI := (modulePullback_preserves_kflat_and_quasi_iso B' B' f₁').choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso C' C' g₁').choose
    let E' := (NatIso.mapHomologicalComplex (modulePullbackIdIso B') (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    let G' := (NatIso.mapHomologicalComplex (modulePullbackIdIso C') (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    let x' := E'.inv.app (cotangentCochainComplexOfSheafMap α') ≫
      cotangentTransferComplexMap α' (𝟙 B') f₁' a₁' ha₁'
    let y' := G'.inv.app (cotangentCochainComplexOfSheafMap (α' ≫ β')) ≫
      cotangentTransferComplexMap (α' ≫ β') (𝟙 B' ≫ β') g₁' a₁' hb₁'
    let M := cotangentCochainComplexOfSheafMap (𝟙 B)
    let R := (modulePullback C C' g).mapHomologicalComplex (ComplexShape.up ℤ)
    let U := (modulePullback B C i).mapHomologicalComplex (ComplexShape.up ℤ)
    let V := (modulePullback B' C' j).mapHomologicalComplex (ComplexShape.up ℤ)
    let d := ringedCotangentCompositionChainMap α β
    let v := ringedCotangentCompositionChainMap (𝟙 B) β
    let d' := ringedCotangentCompositionChainMap α' β'
    let v' := ringedCotangentCompositionChainMap (𝟙 B') β'
    let l := r.hom.app L ≫ t.inv.app L ≫ V.map (cotangentTransferComplexMap α α' f a ha)
    let o := r.hom.app M ≫ t.inv.app M ≫ V.map (cotangentTransferComplexMap (𝟙 B) (𝟙 B') f b he)
    let z := cotangentTransferComplexMap (α ≫ β) (α' ≫ β') g a hc
    let w := cotangentTransferComplexMap (𝟙 B ≫ β) (𝟙 B' ≫ β') g b hd
    R.map d ≫ z = l ≫ d' ∧ R.map v ≫ w = o ≫ v' ∧
    d ≫ y = U.map x ≫ v ∧ d' ≫ y' = V.map x' ≫ v' ∧
    l ≫ V.map x' = R.map (U.map x) ≫ o ∧ z ≫ y' = R.map y ≫ w := by
  intro f p i j hc he hd
  obtain ⟨σ, τ, hσ, hτ, h⟩ := ringMapSquareCanonical α β α' β' g a b ha hb
  obtain ⟨σ', τ', hσ', hτ', h'⟩ := ringMapSquareCanonical (𝟙 B) β (𝟙 B') β' g b b he hb
  have hs : σ' = σ := RingedToposMorphism.Iso.eq_of_alpha_eq _ _ (hσ'.trans hσ.symm)
  have ht : τ' = τ := RingedToposMorphism.Iso.eq_of_alpha_eq _ _ (hτ'.trans hτ.symm)
  subst σ'
  subst τ'
  refine ⟨σ, τ, hσ, hτ, ?_⟩
  intro L r t f₁ g₁ u a₁ ha₁ hb₁ E G x y f₁' g₁' u' a₁' ha₁' hb₁' E' G' x' y'
    M R U V d v d' v' l o z w
  refine ⟨h, h', coneSpecialization_identitySquare α β,
    coneSpecialization_identitySquare α' β', ?_, ?_⟩
  · have hn := coneSpecialization_transferNaturality α α' (𝟙 B) (𝟙 B') α α'
      (Category.comp_id _).symm (Category.comp_id _).symm f a b ha he ha.symm
    have paste {C D E : Type (w+1)} [Category.{w} C] [Category.{w} D] [Category.{w} E]
        {P Q : C ⥤ D} (T : E ⥤ D) {F : C ⥤ E} (r : P ⟶ Q) (t : Q ⟶ F ⋙ T)
        {L M : C} {L' M' : E} (x : L ⟶ M) (x' : L' ⟶ M')
        (a : F.obj L ⟶ L') (b : F.obj M ⟶ M') (h : a ≫ x' = F.map x ≫ b) :
        (r.app L ≫ t.app L ≫ T.map a) ≫ T.map x' =
          P.map x ≫ r.app M ≫ t.app M ≫ T.map b := by
      rw [Category.assoc, Category.assoc, ← T.map_comp, h, T.map_comp,
        r.naturality_assoc, t.naturality_assoc, Functor.comp_map]
    exact paste V r.hom t.inv x x' _ _ hn
  · exact coneSpecialization_transferNaturality (α ≫ β) (α' ≫ β') (𝟙 B ≫ β) (𝟙 B' ≫ β')
      α α' (by rw [Category.id_comp]) (by rw [Category.id_comp]) g a b hc hd ha.symm

end HodgeAtoms.Stack
