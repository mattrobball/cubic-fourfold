module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.globalInclusion.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.doubleLower_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.cancelUpper
public noncomputable section
open CategoryTheory Limits
namespace HodgeAtoms.Stack.CotangentLocal
universe t u v

/-- An untruncated square on a common representative descends to the two
good truncations obtained by exact restriction. -/
theorem goodTruncation_mappedLower
    {A : Type*} {B E : Type u} [Category* A] [Category.{v} B] [Category.{v} E]
    [Abelian A] [Abelian B] [Abelian E]
    [HasDerivedCategory.{t} A] [HasDerivedCategory.{t} B] [HasDerivedCategory.{t} E]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (W : B ⥤ E) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    (H : A ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (h : H = F ⋙ W) (K : CochainComplex A ℤ)
    (a : Arrow B) (b : Arrow E) (s : b ⟶ W.mapArrow.obj a) :
    let d := (goodTruncationArrow A).obj K
    let Fc := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let Hc := H.mapHomologicalComplex (ComplexShape.up ℤ)
    let G := cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q
    let D := cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q
    let T := DerivedCategory.TStructure.t (C := B)
    let S := DerivedCategory.TStructure.t (C := E)
    let e := (eqToIso (congrArg Functor.mapArrow h)).app d
    let k : Hc.obj K ≅ (W.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Fc.obj K) :=
      eqToIso (by subst H; rfl)
    let u := D.map s ≫ (derivedTwoTermRestrictionIso W 0 (a := a) (Iso.refl _)).hom
    ∀ (X : DerivedCategory.{t} B) (Y : DerivedCategory.{t} E)
      (r : DerivedCategory.Q.obj (Fc.obj K) ≅ X) (r' : DerivedCategory.Q.obj (Hc.obj K) ≅ Y)
      (φ : G.obj a ⟶ G.obj (F.mapArrow.obj d)) (ψ : D.obj b ⟶ D.obj (H.mapArrow.obj d))
      (θ : G.obj a ⟶ X) (η : D.obj b ⟶ Y)
      (ν : G.obj (F.mapArrow.obj d) ≅ (T.truncLE 1).obj ((T.truncGE 0).obj X))
      (μ : D.obj (H.mapArrow.obj d) ≅ (S.truncLE 1).obj ((S.truncGE 0).obj Y)),
    isGoodTruncationComparison (Fc.obj K) X r _ (goodTruncationArrowMapIso F K) ν →
    isGoodTruncationComparison (Hc.obj K) Y r' _ (goodTruncationArrowMapIso H K) μ →
    φ ≫ ν.hom ≫ (T.truncLEι 1).app ((T.truncGE 0).obj X) = θ ≫ (T.truncGEπ 0).app X →
    ψ ≫ μ.hom ≫ (S.truncLEι 1).app ((S.truncGE 0).obj Y) = η ≫ (S.truncGEπ 0).app Y →
    u ≫ W.mapDerivedCategory.map (θ ≫ r.inv) ≫ W.mapDerivedCategoryFactors.hom.app (Fc.obj K) =
      (η ≫ r'.inv) ≫ DerivedCategory.Q.map k.hom →
    D.map s ≫ (derivedTwoTermRestrictionIso W 0 (a := a) (Iso.refl _)).hom ≫
      W.mapDerivedCategory.map φ ≫ (derivedTwoTermRestrictionIso W 0 e).inv = ψ := by
  intro d Fc Hc G D T S e k u X Y r r' φ ψ θ η ν μ hν hμ hφ hψ hu
  obtain ⟨i, hi⟩ := goodTruncation_globalInclusion K
  obtain ⟨m, hm, jm⟩ := hi F X r ν hν
  obtain ⟨n, hn, jn⟩ := hi H Y r' μ hμ
  refine doubleLower_change F W H h d (K.πTruncGE 0) i a b s φ ψ (θ ≫ r.inv) (η ≫ r'.inv)
    ?_ ?_ ?_ hu
  · apply (cancel_mono m.hom).mp
    rw [Category.assoc, jm, hφ, Category.assoc, hm, Category.assoc, Iso.inv_hom_id_assoc]
  · apply (cancel_mono n.hom).mp
    rw [Category.assoc, jn, hψ, Category.assoc, hn, Category.assoc, Iso.inv_hom_id_assoc]
  · intro y z hy
    have hb : (D.obj b).IsLE 1 := by
      apply (DerivedCategory.isLE_Q_obj_iff ((cochainDoubleFunctor E 0).obj b) 1).mpr
      have : ((cochainDoubleFunctor E 0).obj b).IsStrictlyLE 1 := by
        apply (CochainComplex.isStrictlyLE_iff _ _).mpr
        intro j hj
        exact HomologicalComplex.isZero_double_X b.hom
          (show (ComplexShape.up ℤ).Rel 0 1 from rfl) j (by omega) (by omega)
      infer_instance
    apply (cancel_mono (W.mapDerivedCategory.map ν.hom)).mp
    apply cancel_mapDerivedCategory_truncLE W 1
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← jm, Functor.map_comp,
      ← Category.assoc, ← Category.assoc, hy]

end HodgeAtoms.Stack.CotangentLocal
