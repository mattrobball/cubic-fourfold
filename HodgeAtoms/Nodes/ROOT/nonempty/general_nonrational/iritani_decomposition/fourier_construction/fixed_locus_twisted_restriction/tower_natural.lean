module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_cochain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_first_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.third_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_ses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.third_derived.api
public section
namespace HodgeAtoms.Stack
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
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The tower comparison commutes with both end identifications on a
triangle of ringed topoi, for arbitrary canonical end comparisons. -/
theorem bigJFixed_tower_natural
    (t : A ⟶ B) (d : RingedToposMorphism B R) (p : RingedToposMorphism R R')
    (f : RingedToposMorphism B R') (e : RingedToposMorphism.Iso f (d.comp p))
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf B))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R'))]
    [(modulePullback B R d).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback B R d).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback R R' p).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R' p).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback B R' f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback B R' f).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback B R' (RingedToposMorphism.comp d p)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback B R' (RingedToposMorphism.comp d p)).mapHomotopyCategory cochain ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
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
    let χ := RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso ≪≫
      RingedToposMorphism.inverseImageCompositionComparison d.geometric p.geometric
    let X := cotangentTowerRow u v
    let Y := cotangentTowerRow u' v'
    let M := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap t)
    let T := ringedToposTotalLeftPullback R R' p
    let F := modulePullback R R' p
    let N := ringedToposPullbackCochainComparison R R' p
    ∀ (hb : (ringedInverseImage p.geometric).map v ≫ p.structureMap = χ.inv.app B ≫ v')
      {z : X.X₃ ⟶ cotangentCochainComplexOfSheafMap v}
      {z' : Y.X₃ ⟶ cotangentCochainComplexOfSheafMap v'},
      IsCotangentTowerComparison u v z → IsCotangentTowerComparison u' v' z' →
      ∃ m : X.map (F.mapHomologicalComplex cochain) ⟶ Y,
        (T.map ζ ≫ N.app X.X₁ ≫ DerivedCategory.Q.map m.τ₁ =
          (totalPullbackCompositionComparison d p).inv.app M ≫
            (totalPullbackTwoMorphismComparison e).inv.app M ≫ ζ') ∧
        N.app X.X₃ ≫ DerivedCategory.Q.map m.τ₃ ≫ DerivedCategory.Q.map z' =
          T.map (DerivedCategory.Q.map z) ≫ ringedToposCotangentMap v v' p (χ.inv.app B) hb := by
  intro u u' v v' χ X Y M T F N hb z z' hz hz'
  have ha : (ringedInverseImage p.geometric).map u ≫ χ.inv.app B = χ.inv.app A ≫ u' :=
    χ.inv.naturality t
  obtain ⟨ℓ,ℓ',a₁,a₂,a₃,b₁,b₂,b₃,ψ,n₁,e₁,c₁,ψ',n₂,e₂,c₂,r,hr,gen,sub,sq⟩ :=
    bigJFixed_tower_points u v u' v' p (χ.inv.app A) (χ.inv.app B) ha hb
  obtain ⟨k,l,h,hk,hl⟩ :=
    bigJFixed_tower_differentials u v u' v' p (χ.inv.app A) (χ.inv.app B) ha hb r hr sq
  obtain ⟨m,hm,hm'⟩ := bigJFixed_tower_ses u v u' v' p k l h
  refine ⟨m,?_,?_⟩
  · rw [hm]
    refine bigJFixed_tower_first_natural t d p f e hd hf k ℓ ℓ' a₁ a₂ a₃ b₁ b₂ b₃ ?_
    intro n V U pt x G α β y i Q Q'
    have hg := gen ⟨V,U,pt⟩ n x
    have he := hk i V U pt ((ℓ i).app (op V) x)
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R').obj)).unit
    exact he.trans (congrArg (fun z => ((η.app (augmentedModule Q')).app (op U))
      (generator Q' (op U) z)) hg)
  · obtain ⟨w,w',s,s',hs,hs',hw,hw',he⟩ :=
      bigJFixed_third_square u v u' v' p (χ.inv.app B) hb ψ ψ' n₁ e₁ c₁ n₂ e₂ c₂ l
        (fun n V U pt x => ((r ⟨V,U,pt⟩).app n).right.right x)
        hl (fun n V U pt x => sub ⟨V,U,pt⟩ n x)
    let k' := (ringedToposCotangentSimplicialMap_exists v v' p (χ.inv.app B) hb).choose
    have hh := bigJFixed_third_chain u v u' v' p l k' w w' s s' hw hw' he m hm'
    exact bigJFixed_third_derived u v u' v' p (χ.inv.app B) hb hs hs' hz hz' m.τ₃ hh

end HodgeAtoms.Stack
