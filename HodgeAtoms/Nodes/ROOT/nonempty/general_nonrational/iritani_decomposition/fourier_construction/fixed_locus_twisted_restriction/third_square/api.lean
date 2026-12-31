module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.generator_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.third_lift.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.ringedToposCotangentSimplicialMap_exists
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicTopology PresheafCotangent PresheafPolynomial
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "aug(" B "," P ")" =>
  (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
    (PresheafCotangent.augmentedModule P)
local notation "gen(" B "," P "," V "," x ")" =>
  ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit.app
    (PresheafCotangent.augmentedModule P)).app (op V)
      (PresheafCotangent.generator P (op V) x)

/-- The right projection gives a square with the ordinary cotangent
transfer already on simplicial modules, before deriving pullback. -/
theorem bigJFixed_third_square {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A P R : Sheaf J CommRingCat.{w}} {B Q S : Sheaf K CommRingCat.{w}}
    (u : A ⟶ P) (v : P ⟶ R) (u' : B ⟶ Q) (v' : Q ⟶ S)
    (g : RingedToposMorphism R S)
    (b : (ringedInverseImage g.geometric).obj P ⟶ Q)
    (hb : (ringedInverseImage g.geometric).map v ≫ g.structureMap = b ≫ v') :
    let E := fun V => (presheafToSheaf J (Type w)).obj (yoneda.obj V)
    let Y := towerStages u.hom v.hom
    let Y' := towerStages u'.hom v'.hom
    let Z := presheafCotangentAugmentedStages v.hom
    let Z' := presheafCotangentAugmentedStages v'.hom
    let N := Y ⋙ towerRightAug u.hom v.hom
    let N' := Y' ⋙ towerRightAug u'.hom v'.hom
    let H := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)
    let H' := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf S).obj)
    let V := (N ⋙ augmentedDifferentials (u.hom ≫ v.hom)) ⋙ H
    let V' := (N' ⋙ augmentedDifferentials (u'.hom ≫ v'.hom)) ⋙ H'
    let F := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    let k := (ringedToposCotangentSimplicialMap_exists v v' g b hb).choose
    ∀ (ψ : ∀ n, (Y.obj n).left.right.right ⟶ (Z.obj n).left.right)
      (ψ' : ∀ n, (Y'.obj n).left.right.right ⟶ (Z'.obj n).left.right),
      (∀ {n m} (θ : n ⟶ m), (Y.map θ).left.right.right ≫ ψ m = ψ n ≫ (Z.map θ).left.right) →
      (∀ n, ψ n ≫ (Z.obj n).hom.right = (Y.obj n).hom.right.right) →
      (∀ n, (Y.obj n).left.hom.right ≫ ψ n = (Y.obj n).hom.left.right ≫ (Z.obj n).left.hom) →
      (∀ {n m} (θ : n ⟶ m), (Y'.map θ).left.right.right ≫ ψ' m = ψ' n ≫ (Z'.map θ).left.right) →
      (∀ n, ψ' n ≫ (Z'.obj n).hom.right = (Y'.obj n).hom.right.right) →
      (∀ n, (Y'.obj n).left.hom.right ≫ ψ' n = (Y'.obj n).hom.left.right ≫ (Z'.obj n).left.hom) →
    ∀ (l : V ⟶ V' ⋙ moduleDirectImage g)
      (t : ∀ n (W : C) (U : D), (g.geometric.L.obj (E W)).obj.obj (op U) →
        (N.obj n).left.right.obj (op W) → (N'.obj n).left.right.obj (op U)),
      (∀ n W U p x, evaluateDirectImageSection (F := F.obj aug(S,N'.obj n)) g.geometric p
          ((l.app n).val.app (op W) (gen(R,N.obj n,W,x))) = gen(S,N'.obj n,U,t n W U p x)) →
      (∀ n W U p x, let i := op (SimplexCategory.mk n)
        (ψ' i).app (op U) (t i W U p x) =
          (stageEquiv v'.hom (op U) (n+1)).symm
            (TauCeti.PolynomialResolution.map
              (cotangentPulledBackRingSections g.geometric b p)
              (cotangentPulledBackRingSections g.geometric g.structureMap p) (n+1)
              (stageEquiv v.hom (op W) (n+1) ((ψ i).app (op W) x)))) →
      ∃ (w₁ : V ⟶ cotangentSimplicialModuleOfSheafMap v)
        (w₂ : V' ⟶ cotangentSimplicialModuleOfSheafMap v')
        (r : (cotangentTowerRow u v).X₃ ⟶ cotangentCochainComplexOfSheafMap v)
        (s : (cotangentTowerRow u' v').X₃ ⟶ cotangentCochainComplexOfSheafMap v'),
        IsCotangentTowerComparison u v r ∧ IsCotangentTowerComparison u' v' s ∧
        (cotangentTowerRow u v).g ≫ r = (ComplexShape.embeddingDownNat.extendFunctor _).map
          ((alternatingFaceMapComplex _).map w₁) ∧
        (cotangentTowerRow u' v').g ≫ s = (ComplexShape.embeddingDownNat.extendFunctor _).map
          ((alternatingFaceMapComplex _).map w₂) ∧
        ∀ i, w₁.app i ≫ k.app i = l.app i ≫ (moduleDirectImage g).map (w₂.app i) := by
  intro E Y Y' Z Z' N N' H H' V V' F k ψ ψ' hn he hc hn' he' hc' l t hl ht
  obtain ⟨w₁,r,h₁,hr,er⟩ := bigJFixed_third_lift u v ψ hn he hc
  obtain ⟨w₂,s,h₂,hs,es⟩ := bigJFixed_third_lift u' v' ψ' hn' he' hc'
  refine ⟨Functor.whiskerRight w₁ H,Functor.whiskerRight w₂ H',r,s,hr,hs,er,es,?_⟩
  rintro ⟨⟨n⟩⟩
  let i := op (SimplexCategory.mk n)
  refine bigJFixed_generator_square (u ≫ v) (u' ≫ v') g v v'
    (P := N.obj i) (Q := Z.obj i) (P' := N'.obj i) (Q' := Z'.obj i)
    (ψ i) (ψ' i) (w₁.app i) (w₂.app i) (h₁ i) (h₂ i)
    (l.app i) (k.app i) (t i) (hl i) ?_
  intro W U p x
  have h := ht n W U p x
  have e := (ringedToposCotangentSimplicialMap_exists v v' g b hb).choose_spec.1 n W U p
    ((ψ i).app (op W) x)
  exact e.trans (congrArg (fun y => gen(S,Z'.obj i,U,y)) h.symm)

end HodgeAtoms.Stack
