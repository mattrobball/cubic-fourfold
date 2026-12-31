module
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.SectionsIsoOpenNaturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.globalInclusion.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.mappedGood
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.cancelUpper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.repSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1

public noncomputable section
open CategoryTheory Limits
namespace HodgeAtoms.Stack.CotangentLocal
universe w

universe t u v
/-- For exact functors the comparison square on the original derived object
induces the square on good truncations of a chosen representative. -/
theorem goodTruncation_composite
    {A : Type*} {B E : Type u} [Category* A] [Category.{v} B] [Category.{v} E]
    [Abelian A] [Abelian B] [Abelian E]
    [HasDerivedCategory.{t} A] [HasDerivedCategory.{t} B] [HasDerivedCategory.{t} E]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (W : B ⥤ E) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    (H : A ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (h : H = F ⋙ W) (K : CochainComplex A ℤ)
    (M : DerivedCategory.{t} A) (ρ : DerivedCategory.Q.obj K ≅ M)
    (c : F.mapDerivedCategory ⋙ W.mapDerivedCategory ≅ H.mapDerivedCategory)
    (m : F ⋙ W ≅ H) (hm : m = eqToIso h.symm)
    (hc : c.hom.app (DerivedCategory.Q.obj K) ≫ H.mapDerivedCategoryFactors.hom.app K =
      W.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
      W.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso m (ComplexShape.up ℤ)).hom.app K))
    (a : Arrow B) (b : Arrow E) (s : b ⟶ W.mapArrow.obj a) :
    let d := (goodTruncationArrow A).obj K
    let Fc := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let Hc := H.mapHomologicalComplex (ComplexShape.up ℤ)
    let G := cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q
    let D := cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q
    let T := DerivedCategory.TStructure.t (C := B)
    let S := DerivedCategory.TStructure.t (C := E)
    let e := (eqToIso (congrArg Functor.mapArrow h)).app d
    let u := D.map s ≫ (derivedTwoTermRestrictionIso W 0 (a := a) (Iso.refl _)).hom
    let X := F.mapDerivedCategory.obj M
    let Y := H.mapDerivedCategory.obj M
    let r := (F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso ρ
    let r' := (H.mapDerivedCategoryFactors.app K).symm ≪≫ H.mapDerivedCategory.mapIso ρ
    ∀ (φ : G.obj a ⟶ G.obj (F.mapArrow.obj d)) (ψ : D.obj b ⟶ D.obj (H.mapArrow.obj d))
      (θ : G.obj a ⟶ X) (η : D.obj b ⟶ Y)
      (ν : G.obj (F.mapArrow.obj d) ≅ (T.truncLE 1).obj ((T.truncGE 0).obj X))
      (μ : D.obj (H.mapArrow.obj d) ≅ (S.truncLE 1).obj ((S.truncGE 0).obj Y)),
    isGoodTruncationComparison (Fc.obj K) X r _ (goodTruncationArrowMapIso F K) ν →
    isGoodTruncationComparison (Hc.obj K) Y r' _ (goodTruncationArrowMapIso H K) μ →
    φ ≫ ν.hom ≫ (T.truncLEι 1).app ((T.truncGE 0).obj X) = θ ≫ (T.truncGEπ 0).app X →
    ψ ≫ μ.hom ≫ (S.truncLEι 1).app ((S.truncGE 0).obj Y) = η ≫ (S.truncGEπ 0).app Y →
    u ≫ W.mapDerivedCategory.map θ ≫ c.hom.app M = η →
    D.map s ≫ (derivedTwoTermRestrictionIso W 0 (a := a) (Iso.refl _)).hom ≫
      W.mapDerivedCategory.map φ ≫ (derivedTwoTermRestrictionIso W 0 (a := F.mapArrow.obj d) e).inv = ψ := by
  subst h
  subst m
  intro d Fc Hc G D T S e u X Y r r' φ ψ θ η ν μ hν hμ hφ hψ hu
  refine goodTruncation_mappedLower F W (F ⋙ W) rfl K a b s X Y r r' φ ψ θ η ν μ hν hμ hφ hψ ?_
  let k : Hc.obj K ≅ (W.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Fc.obj K) := Iso.refl _
  refine goodTruncation_repSquare W.mapDerivedCategory c ρ (F.mapDerivedCategoryFactors.app K)
    ((F ⋙ W).mapDerivedCategoryFactors.app K) (W.mapDerivedCategoryFactors.app (Fc.obj K))
    (DerivedCategory.Q.mapIso k) ?_ u θ η hu
  have hk : (Functor.mapHomologicalComplexCompIso
      (F := F) (G := W) (Iso.refl (F ⋙ W)) (ComplexShape.up ℤ)).hom.app K = k.inv := by
    apply HomologicalComplex.hom_ext
    intro n
    rfl
  change _ = _ ≫ _ ≫ DerivedCategory.Q.map k.inv
  rw [← hk]
  exact hc

/-- The canonical composite restriction isomorphism is the transport
along the equality of restriction functors. -/
theorem overFunctorMap_eqToIso
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (O : Sheaf J RingCat.{w}) {U V : C} (j : V ⟶ U) :
    SheafOfModules.overFunctorMap.{w} O j =
      eqToIso (Stacks.SheafOfModules.overFunctor_eq_comp_overMap (R := O) j).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext N
  ext Z z
  rfl

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- On two slices the comparison of the two good truncations is determined
by the square of the unrestricted maps into the common derived object. -/
theorem goodTruncation_restricted
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (O : Sheaf J RingCat.{w}) {U V : C} (j : V ⟶ U)
    [i₀ : HasDerivedCategory.{w} (SheafOfModules.{w} O)]
    [i₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (O.over U))]
    [i₂ : HasDerivedCategory.{w} (SheafOfModules.{w} (O.over V))]
    (K : CochainComplex (SheafOfModules.{w} O) ℤ)
    (M : DerivedCategory.{w} (SheafOfModules.{w} O)) (ρ : DerivedCategory.Q.obj K ≅ M) :
    let A := SheafOfModules.{w} O
    let B := SheafOfModules.{w} (O.over U)
    let E := SheafOfModules.{w} (O.over V)
    let F := SheafOfModules.overFunctor.{w} O U
    let H := SheafOfModules.overFunctor.{w} O V
    let W := SheafOfModules.overMap.{w} O j
    let _ := (sliceModuleRestriction_exact O U).1.1
    let _ := (sliceModuleRestriction_exact O U).1.2
    let _ := (sliceModuleRestriction_exact O V).1.1
    let _ := (sliceModuleRestriction_exact O V).1.2
    let _ := (sliceModuleRestriction_exact O U).2 j |>.1
    let _ := (sliceModuleRestriction_exact O U).2 j |>.2
    let _ : F.Additive := { map_add := by intros; rfl }
    let _ : H.Additive := { map_add := by intros; rfl }
    let _ : W.Additive := { map_add := by intros; rfl }
    ∀ (a : Arrow B) (b : Arrow E) (s : b ⟶ W.mapArrow.obj a),
    let d := (goodTruncationArrow A).obj K
    let Fc := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let Hc := H.mapHomologicalComplex (ComplexShape.up ℤ)
    let G := cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q
    let D := cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q
    let T := DerivedCategory.TStructure.t (C := B)
    let S := DerivedCategory.TStructure.t (C := E)
    let e := (eqToIso (congrArg Functor.mapArrow (Stacks.SheafOfModules.overFunctor_eq_comp_overMap (R := O) j))).app d
    let u := D.map s ≫ (derivedTwoTermRestrictionIso W 0 (a := a) (Iso.refl _)).hom
    let X := F.mapDerivedCategory.obj M
    let Y := H.mapDerivedCategory.obj M
    let r := (F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso ρ
    let r' := (H.mapDerivedCategoryFactors.app K).symm ≪≫ H.mapDerivedCategory.mapIso ρ
    ∀ (φ : G.obj a ⟶ G.obj (F.mapArrow.obj d)) (ψ : D.obj b ⟶ D.obj (H.mapArrow.obj d))
      (θ : G.obj a ⟶ X) (η : D.obj b ⟶ Y)
      (ν : G.obj (F.mapArrow.obj d) ≅ (T.truncLE 1).obj ((T.truncGE 0).obj X))
      (μ : D.obj (H.mapArrow.obj d) ≅ (S.truncLE 1).obj ((S.truncGE 0).obj Y)),
    isGoodTruncationComparison (Fc.obj K) X r _ (goodTruncationArrowMapIso F K) ν →
    isGoodTruncationComparison (Hc.obj K) Y r' _ (goodTruncationArrowMapIso H K) μ →
    φ ≫ ν.hom ≫ (T.truncLEι 1).app ((T.truncGE 0).obj X) = θ ≫ (T.truncGEπ 0).app X →
    ψ ≫ μ.hom ≫ (S.truncLEι 1).app ((S.truncGE 0).obj Y) = η ≫ (S.truncGEπ 0).app Y →
    u ≫ W.mapDerivedCategory.map θ ≫ (derivedSliceModuleRestrictionComp O j).hom.app M = η →
    D.map s ≫ (derivedTwoTermRestrictionIso W 0 (a := a) (Iso.refl _)).hom ≫
      W.mapDerivedCategory.map φ ≫ (derivedTwoTermRestrictionIso W 0 (a := F.mapArrow.obj d) e).inv = ψ := by
  intro A B E F H W hf cf hh ch hw cw af ah aw a b s
  exact goodTruncation_composite F W H (Stacks.SheafOfModules.overFunctor_eq_comp_overMap (R := O) j)
    K M ρ (derivedSliceModuleRestrictionComp O j)
    (SheafOfModules.overFunctorMap O j) (overFunctorMap_eqToIso O j)
    (derivedSliceModuleRestrictionComp_hc O j i₀ i₁ i₂ K) a b s

end HodgeAtoms.Stack.CotangentLocal
