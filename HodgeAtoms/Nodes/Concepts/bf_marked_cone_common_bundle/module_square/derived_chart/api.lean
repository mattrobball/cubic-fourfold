module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_descent
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_cell
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.endpoint_square
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.conormal_ext.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.endpoint_sections.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.etale_projection.api
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.etale_projection.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_final.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_single.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public section

section
open CategoryTheory CategoryTheory.Sheaf Limits DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

attribute [local irreducible] modulePullback
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
local notation "D[" F "]" => Functor.mapDerivedCategory F
local notation "QF[" F "]" => Functor.mapDerivedCategoryFactors F
local notation "C[" F "]" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

variable {C D B : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory B]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
  (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
  (l k : RingedToposMorphism R T)
  (a : RingedToposMorphism.Iso k l) (b : RingedToposMorphism.Iso k (f.comp g))
  {C' D' : Type w} [SmallCategory C'] [SmallCategory D']
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]
  (p : RingedToposMorphism R R') (q : RingedToposMorphism S S')
  (h : RingedToposMorphism R' S')
  (i : RingedToposMorphism.Iso (f.comp q) (p.comp h))
  (F : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf R'))
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (P : SheafOfModules.{w} (ringCatSheaf R') ⥤ SheafOfModules.{w} (ringCatSheaf S'))
  [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (G : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (L : SheafOfModules.{w} (ringCatSheaf S) ⥤ SheafOfModules.{w} (ringCatSheaf S'))
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (M : SheafOfModules.{w} (ringCatSheaf R') ⥤ SheafOfModules.{w} (ringCatSheaf T))
  [M.Additive] [PreservesFiniteLimits M] [PreservesFiniteColimits M]
  (N : SheafOfModules.{w} (ringCatSheaf S') ⥤ SheafOfModules.{w} (ringCatSheaf T))
  [N.Additive] [PreservesFiniteLimits N] [PreservesFiniteColimits N]
  (ρ : (modulePullback.{w} R R' p) ≅ F) (β : (modulePullback.{w} R' S' h) ≅ P) (γ : (modulePullback.{w} R S f) ≅ G) (ρ' : (modulePullback.{w} S S' q) ≅ L)
  (E : (ringedToposTotalLeftPullback.{w} R R' p) ≅ D[F]) (δ : (ringedToposTotalLeftPullback.{w} R' S' h) ≅ D[P]) (Δ : (ringedToposTotalLeftPullback.{w} R S f) ≅ D[G]) (E' : (ringedToposTotalLeftPullback.{w} S S' q) ≅ D[L])

  [((modulePullback.{w} R S f)).Additive]
  [((modulePullback.{w} S T g)).Additive]
  [((modulePullback.{w} R T l)).Additive]
  [((modulePullback.{w} R T k)).Additive]
  [((modulePullback.{w} R T (f.comp g))).Additive]
  [(((modulePullback.{w} R S f)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
  [(((modulePullback.{w} S T g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
  [(((modulePullback.{w} R T l)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
  [(((modulePullback.{w} R T k)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
  [(((modulePullback.{w} R T (f.comp g))).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
  [((modulePullback.{w} R R' p)).Additive]
  [((modulePullback.{w} S S' q)).Additive]
  [((modulePullback.{w} R' S' h)).Additive]

/-- A chart change commuting with the ordinary comparison and restriction square
also commutes with the derived two-cell and composition comparisons. -/
theorem markedRingedChartRestriction :
    (∀ X, E.hom.app (Q.obj X) = ((ringedToposPullbackCochainComparison.{w} R R' p)).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex ρ.hom (.up ℤ)).app X) ≫ (QF[F]).inv.app X) →
    (∀ X, δ.hom.app (Q.obj X) = ((ringedToposPullbackCochainComparison.{w} R' S' h)).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex β.hom (.up ℤ)).app X) ≫ (QF[P]).inv.app X) →
    (∀ X, Δ.hom.app (Q.obj X) = ((ringedToposPullbackCochainComparison.{w} R S f)).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex γ.hom (.up ℤ)).app X) ≫ (QF[G]).inv.app X) →
    (∀ X, E'.hom.app (Q.obj X) = ((ringedToposPullbackCochainComparison.{w} S S' q)).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex ρ'.hom (.up ℤ)).app X) ≫ (QF[L]).inv.app X) →
    ∀ (j : F ⋙ P ≅ G ⋙ L),
    (∀ X, ((modulePullbackCompIso p h).inv ≫ (modulePullbackTwoIso i).inv ≫
      (modulePullbackCompIso f q).hom).app X ≫ ρ'.hom.app (((modulePullback.{w} R S f)).obj X) ≫ L.map (γ.hom.app X) =
      β.hom.app (((modulePullback.{w} R R' p)).obj X) ≫ P.map (ρ.hom.app X) ≫ j.hom.app X) →
    ∀ (d : M ≅ P ⋙ N) (b₀ : (modulePullback.{w} R T l) ≅ F ⋙ M) (b₁ : (modulePullback.{w} S T g) ≅ L ⋙ N)
      (c : (ringedToposTotalLeftPullback.{w} R T l) ≅ D[F] ⋙ D[M]) (c' : (ringedToposTotalLeftPullback.{w} S T g) ≅ D[L] ⋙ D[N]),
    (∀ X, c.hom.app (Q.obj X) ≫ (D[M]).map ((QF[F]).hom.app X) ≫
      (QF[M]).hom.app ((C[F]).obj X) =
      ((ringedToposPullbackCochainComparison.{w} R T l)).app X ≫ Q.map ((NatTrans.mapHomologicalComplex b₀.hom (.up ℤ)).app X)) →
    (∀ X, c'.hom.app (Q.obj X) ≫ (D[N]).map ((QF[L]).hom.app X) ≫
      (QF[N]).hom.app ((C[L]).obj X) =
      ((ringedToposPullbackCochainComparison.{w} S T g)).app X ≫ Q.map ((NatTrans.mapHomologicalComplex b₁.hom (.up ℤ)).app X)) →
    (∀ X, b₀.hom.app X ≫ d.hom.app (F.obj X) ≫ N.map (j.hom.app X) =
      (modulePullbackTwoIso.{w} (R := R) (S := T) (f := k) (f' := l) a).inv.app X ≫ (modulePullbackTwoIso.{w} (R := R) (S := T) (f := k) (f' := f.comp g) b).hom.app X ≫
      (modulePullbackCompIso f g).hom.app X ≫ ((modulePullback.{w} S T g)).map (γ.hom.app X) ≫ b₁.hom.app (G.obj X)) →
    ∃ t : D[M] ≅ D[P] ⋙ D[N],
      (∀ X, t.hom.app (Q.obj X) ≫ (D[N]).map ((QF[P]).hom.app X) ≫
        (QF[N]).hom.app ((C[P]).obj X) =
        (QF[M]).hom.app X ≫ Q.map ((Functor.mapHomologicalComplexCompIso d.symm
          (ComplexShape.up ℤ)).inv.app X)) ∧
      ∀ X, c.hom.app X ≫ t.hom.app ((D[F]).obj X) ≫
        (D[N]).map (δ.inv.app _ ≫ ((ringedToposTotalLeftPullback.{w} R' S' h)).map (E.inv.app X) ≫
          (ringedToposDerivedPullbackSquareIso f h p q i).hom.app X ≫
          E'.hom.app (((ringedToposTotalLeftPullback.{w} R S f)).obj X)) =
        (totalPullbackTwoMorphismComparison.{w} (R := R) (S := T) (f := k) (f' := l) a).inv.app X ≫
        ((totalPullbackTwoMorphismComparison.{w} (R := R) (S := T) (f := k) (f' := f.comp g) b).hom.app X ≫
        (totalPullbackCompositionComparison.{w} f g).hom.app X) ≫ c'.hom.app (((ringedToposTotalLeftPullback.{w} R S f)).obj X) := by

  intro hE hδ hΔ hE' j hj d b₀ b₁ c c' hc hc' hz
  obtain ⟨t,ht,he⟩ := markedRingedChartTriangle f g l k a b p q h i F P G L M N ρ β γ ρ'
    E δ Δ E' hE hδ hΔ hE' j hj d b₀ b₁ c c' hc hc' hz
  refine ⟨t,ht,fun X => ?_⟩
  rw [he]
  erw [Category.assoc ((totalPullbackTwoMorphismComparison b).hom.app X)]

end HodgeAtoms.Stack
end
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

open CategoryTheory.Sheaf DerivedCategory
open TauCeti.AlgebraicGeometry.Spaces
attribute [local irreducible] modulePullback ringedToposTotalLeftPullback
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in

/-- A normalized ordinary chart triangle induces the derived chart triangle
on the pullback of each object, compatibly with single complexes. -/
theorem markedDerivedChartRestriction {U : Scheme.{0}} {Y Z : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (r : St Z ⟶ St Y)
    (l : St (schemeStack U) ⟶ St Y) (l' : St (schemeStack U) ⟶ St Z)
    (hl : IsRepresentableWith (HoldsViaSome @Etale) l)
    (hl' : IsRepresentableWith (HoldsViaSome @Etale) l') (η : l' ≫ r ≅ l) :
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let R := structureSheafCommRing (St Y)
    let S := structureSheafCommRing (St Z)
    let V : AlgebraicSpaceEtaleObject (St Y) := ⟨AlgSpace.ofScheme.obj U,l,hl⟩
    let W : AlgebraicSpaceEtaleObject (St Z) := ⟨AlgSpace.ofScheme.obj U,l',hl'⟩
    let A₀ := SheafOfModules.{1} (ringCatSheaf (R.over V))
    let B₀ := SheafOfModules.{1} (ringCatSheaf (S.over W))
    let C₀ := SheafOfModules.{1} (ringCatSheaf (EtaleRing U))
    let F := SheafOfModules.overFunctor.{1} (ringCatSheaf R) V
    let G := SheafOfModules.overFunctor.{1} (ringCatSheaf S) W
    let L : A₀ ⥤ C₀ := normalChartSliceModules hY V
    let N : B₀ ⥤ C₀ := normalChartSliceModules hZ W
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) V).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) V).1.2
    letI : F.Additive := ⟨by intros; rfl⟩
    letI := (sliceModuleRestriction_exact (ringCatSheaf S) W).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf S) W).1.2
    letI : G.Additive := ⟨by intros; rfl⟩
    let D := F.mapDerivedCategory (C₁ := SheafOfModules.{1} (ringCatSheaf R)) (C₂ := A₀)
    let D' := G.mapDerivedCategory (C₁ := SheafOfModules.{1} (ringCatSheaf S)) (C₂ := B₀)

    let H := dmStackDerivedPullback r hY hZ
    let v := inducedEtaleRingedToposMorphism r hY hZ
    let k := inducedEtaleRingedToposMorphism l hY hU
    let g := inducedEtaleRingedToposMorphism l' hZ hU
    let _o := inducedEtaleRingedToposMorphism (l' ≫ r) hY hU
    let a := etaleRingedToposTwoCellIso hY hU (f := l' ≫ r) (g := l) η
    let a' := etaleRingedToposCompositionIso r l' hY hZ hU
    ∀ (p : RingedToposMorphism R (R.over V)) (q : RingedToposMorphism S (S.over W))
      (f : RingedToposMorphism (R.over V) (S.over W))
      (i : RingedToposMorphism.Iso (v.comp q) (p.comp f))
      (P₀ : A₀ ⥤ B₀) (G₀ : SheafOfModules.{1} (ringCatSheaf R) ⥤ SheafOfModules.{1} (ringCatSheaf S))
      [P₀.Additive] [PreservesFiniteLimits P₀] [PreservesFiniteColimits P₀]
      [G₀.Additive] [PreservesFiniteLimits G₀] [PreservesFiniteColimits G₀]
      [(modulePullback.{1} R (R.over V) p).Additive] [(modulePullback.{1} S (S.over W) q).Additive]
      [(modulePullback.{1} (R.over V) (S.over W) f).Additive] [(modulePullback.{1} R S v).Additive]
      (ρ : modulePullback.{1} R (R.over V) p ≅ F) (ρ' : modulePullback.{1} S (S.over W) q ≅ G)
      (β : modulePullback.{1} (R.over V) (S.over W) f ≅ P₀) (γ : modulePullback.{1} R S v ≅ G₀)
      (E : ringedToposTotalLeftPullback.{1} R (R.over V) p ≅ D) (E' : ringedToposTotalLeftPullback.{1} S (S.over W) q ≅ D')
      (δ : ringedToposTotalLeftPullback.{1} (R.over V) (S.over W) f ≅ P₀.mapDerivedCategory)
      (Δ : ringedToposTotalLeftPullback.{1} R S v ≅ G₀.mapDerivedCategory)
      (d : L ≅ P₀ ⋙ N) (j₀ : F ⋙ P₀ ≅ G₀ ⋙ G),
    (∀ X, E.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison.{1} R (R.over V) p).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex ρ.hom (.up ℤ)).app X) ≫
        (Functor.mapDerivedCategoryFactors (C₂ := A₀) F).inv.app X) →
    (∀ X, E'.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison.{1} S (S.over W) q).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex ρ'.hom (.up ℤ)).app X) ≫
        (Functor.mapDerivedCategoryFactors (C₂ := B₀) G).inv.app X) →
    (∀ X, δ.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison.{1} (R.over V) (S.over W) f).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex β.hom (.up ℤ)).app X) ≫
        (Functor.mapDerivedCategoryFactors P₀).inv.app X) →
    (∀ X, Δ.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison.{1} R S v).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex γ.hom (.up ℤ)).app X) ≫
        (Functor.mapDerivedCategoryFactors G₀).inv.app X) →

    (∀ X, ((modulePullbackCompIso p f).inv ≫ (modulePullbackTwoIso i).inv ≫
      (modulePullbackCompIso v q).hom).app X ≫ ρ'.hom.app ((modulePullback.{1} R S v).obj X) ≫ G.map (γ.hom.app X) =
      β.hom.app ((modulePullback.{1} R (R.over V) p).obj X) ≫ P₀.map (ρ.hom.app X) ≫ j₀.hom.app X) →
    (∀ (b₀ : modulePullback.{1} R (EtaleRing U) k ≅ F ⋙ L) (b₁ : modulePullback.{1} S (EtaleRing U) g ≅ G ⋙ N),
      normalChartModulePullbackComparison hY V b₀ → normalChartModulePullbackComparison hZ W b₁ →
      ∀ X, b₀.hom.app X ≫ d.hom.app (F.obj X) ≫ N.map (j₀.hom.app X) =
        (modulePullbackTwoIso a).inv.app X ≫ (modulePullbackTwoIso a').hom.app X ≫
        (modulePullbackCompIso v g).hom.app X ≫ (modulePullback.{1} S (EtaleRing U) g).map (γ.hom.app X) ≫ b₁.hom.app (G₀.obj X)) →
    ∀ T : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R)),
    let b := (ringedToposTotalLeftPullback.{1} (R.over V) (S.over W) f).map (E.inv.app T) ≫
      (ringedToposDerivedPullbackSquareIso v f p q i).hom.app T ≫ E'.hom.app (H.obj T)
    (∀ [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
      [N.Additive] [PreservesFiniteLimits N] [PreservesFiniteColimits N]
      (j : dmStackDerivedPullback l hY hU ≅ D ⋙ L.mapDerivedCategory)
      (j' : dmStackDerivedPullback l' hZ hU ≅ D' ⋙ N.mapDerivedCategory),
      normalChartDerivedPullbackComparison hY V j →
      normalChartDerivedPullbackComparison hZ W j' →
      ∃ t : L.mapDerivedCategory ≅ P₀.mapDerivedCategory ⋙ N.mapDerivedCategory,
        (∀ X, t.hom.app (Q.obj X) ≫ N.mapDerivedCategory.map (P₀.mapDerivedCategoryFactors.hom.app X) ≫
          N.mapDerivedCategoryFactors.hom.app ((P₀.mapHomologicalComplex (.up ℤ)).obj X) =
          L.mapDerivedCategoryFactors.hom.app X ≫ Q.map ((Functor.mapHomologicalComplexCompIso d.symm
            (ComplexShape.up ℤ)).inv.app X)) ∧
        j.hom.app T ≫ t.hom.app (D.obj T) ≫ N.mapDerivedCategory.map (δ.inv.app _ ≫ b) =
          (dmEtaleDerivedTwoMorphism hY hU η).inv.app T ≫
            (dmDerivedPullbackCompIso r l' hY hZ hU).hom.app T ≫ j'.hom.app (H.obj T)) := by

  intro hU R S V W A₀ B₀ C₀ F G L N D D' H v k g o a a' p q f i P₀ G₀ _ _ _ _ _ _ _ _ _ _
    ρ ρ' β γ E E' δ Δ d j₀ hE hE' hδ hΔ hj₀ htri T b _ _ _ _ _ _ j j' hj hj'
  let := (sliceModuleRestriction_exact (ringCatSheaf R) V).1.1
  let := (sliceModuleRestriction_exact (ringCatSheaf R) V).1.2
  let : F.Additive := ⟨by intros; rfl⟩
  let := (sliceModuleRestriction_exact (ringCatSheaf S) W).1.1
  let := (sliceModuleRestriction_exact (ringCatSheaf S) W).1.2
  let : G.Additive := ⟨by intros; rfl⟩
  unfold normalChartDerivedPullbackComparison at hj hj'
  obtain ⟨b₀,hb₀,hc⟩ := hj
  obtain ⟨b₁,hb₁,hc'⟩ := hj'
  have hv := ringedToposTotalLeftPullback_coherence.{1}.2.1 v
  let := hv.choose
  let := hv.choose_spec
  have hg := ringedToposTotalLeftPullback_coherence.{1}.2.1 g
  let := hg.choose
  let := hg.choose_spec
  have hk := ringedToposTotalLeftPullback_coherence.{1}.2.1 k
  let := hk.choose
  let := hk.choose_spec
  have ho := ringedToposTotalLeftPullback_coherence.{1}.2.1 o
  let := ho.choose
  let := ho.choose_spec
  have hvg := ringedToposTotalLeftPullback_coherence.{1}.2.1 (v.comp g)
  let := hvg.choose
  let := hvg.choose_spec

  have step := markedRingedChartRestriction v g k o a a' p q f i F P₀ G₀ G L N ρ β γ ρ' E δ Δ E'
    hE hδ hΔ hE' j₀ hj₀ d b₀ b₁ j j' hc hc' (htri b₀ b₁ hb₀ hb₁)
  obtain ⟨t,ht,he⟩ := step
  refine ⟨t,ht,?_⟩
  with_unfolding_all exact he T

end HodgeAtoms.Stack
