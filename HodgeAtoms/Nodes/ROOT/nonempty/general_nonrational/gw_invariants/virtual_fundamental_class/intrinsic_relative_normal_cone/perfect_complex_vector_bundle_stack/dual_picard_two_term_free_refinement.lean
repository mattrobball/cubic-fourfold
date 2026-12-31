module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.IteratedSlice
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.KInjectiveRestrictionAlongOverMap
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free

public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u v₁ v₂ v₃ u₁ u₂ u₃ w₁ w₂ w₃

section generic
variable {A : Type u₁} {B : Type u₂} {D : Type u₃} [Category.{v₁} A] [Category.{v₂} B]
  [Category.{v₃} D] [Abelian A] [Abelian B] [Abelian D]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₃} D]

theorem derived_comp_representative (F : A ⥤ B) (G : B ⥤ D) (H : A ⥤ D) (α : F ⋙ G ≅ H)
    [F.Additive] [G.Additive] [H.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (X : DerivedCategory A) (K : CochainComplex B ℤ)
    (e : F.mapDerivedCategory.obj X ≅ DerivedCategory.Q.obj K) :
    Nonempty (H.mapDerivedCategory.obj X ≅
      DerivedCategory.Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := by
  let L := DerivedCategory.Q.objPreimage X
  let hL : DerivedCategory.Q.obj L ≅ X := DerivedCategory.Q.objObjPreimageIso X
  let t : (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ≅
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) :=
    HomologicalComplex.Hom.isoOfComponents (fun i => (α.app (L.X i)).symm)
      (fun i j _ => (α.inv.naturality (L.d i j)).symm)
  exact ⟨H.mapDerivedCategory.mapIso hL.symm ≪≫ H.mapDerivedCategoryFactors.app L ≪≫
    DerivedCategory.Q.mapIso t ≪≫ (G.mapDerivedCategoryFactors.app _).symm ≪≫
    G.mapDerivedCategory.mapIso ((F.mapDerivedCategoryFactors.app L).symm ≪≫
      F.mapDerivedCategory.mapIso hL ≪≫ e) ≪≫ G.mapDerivedCategoryFactors.app K⟩

end generic

section slice
variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}

theorem derived_overMap_representative (O : Sheaf J RingCat.{u}) {Z Y : C} (g : Z ⟶ Y)
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{u} (SheafOfModules.{u} O)]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (O.over Y))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (O.over Z))]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} O Y)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} O Y)]
    [(SheafOfModules.overFunctor.{u} O Y).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} O Z)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} O Z)]
    [(SheafOfModules.overFunctor.{u} O Z).Additive]
    [(SheafOfModules.overMap.{u} O g).Additive]
    (X : DerivedCategory (SheafOfModules.{u} O))
    (K : CochainComplex (SheafOfModules.{u} (O.over Y)) ℤ)
    (e : (SheafOfModules.overFunctor.{u} O Y).mapDerivedCategory.obj X ≅
      DerivedCategory.Q.obj K) :
    Nonempty ((SheafOfModules.overFunctor.{u} O Z).mapDerivedCategory.obj X ≅
      DerivedCategory.Q.obj
        (((SheafOfModules.overMap.{u} O g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := by
  have h := (HodgeAtoms.Stack.sliceModuleRestriction_exact O Y).2 g
  have := h.1
  have := h.2
  exact derived_comp_representative _ _ _ (SheafOfModules.overFunctorMap O g) X K e

/-- Two finite locally free modules are free of finite rank on the members of one covering sieve. -/
theorem finiteLocallyFree_pair_covering [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasPullbacks C]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (M N : SheafOfModules.{u} (ringCatSheaf R))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M)
    (hN : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) N) (Y : C) :
    ∃ T ∈ J Y, ∀ (Z : C) (g : Z ⟶ Y), T g →
      (∃ n : ℕ, Nonempty (M.over Z ≅ SheafOfModules.free (ULift.{u} (Fin n)))) ∧
      (∃ n : ℕ, Nonempty (N.over Z ≅ SheafOfModules.free (ULift.{u} (Fin n)))) := by
  have key : ∀ (M : SheafOfModules.{u} (ringCatSheaf R)),
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M →
      ∃ T ∈ J Y, ∀ (Z : C) (g : Z ⟶ Y), T g →
        ∃ n : ℕ, Nonempty (M.over Z ≅ SheafOfModules.free (ULift.{u} (Fin n))) := by
    intro M hM
    obtain ⟨q, hq, hq'⟩ :=
      (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType M).mp hM
    refine ⟨_, q.coversTop Y, ?_⟩
    rintro Z g ⟨i, ⟨a⟩⟩
    have h1 : IsIso (q.generators i).π := hq.isIso i
    have h2 : Finite (q.generators i).I := (hq'.isFiniteType i).finite
    obtain ⟨n, ⟨en⟩⟩ := Finite.exists_equiv_fin (q.generators i).I
    have : (SheafOfModules.overMap.{u} (ringCatSheaf R) a).Additive := ⟨rfl⟩
    have h := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) (q.X i)).2 a
    let e1 : M.over (q.X i) ≅ SheafOfModules.free (ULift.{u} (Fin n)) :=
      (asIso (q.generators i).π).symm ≪≫ SheafOfModules.freeCongr (en.trans Equiv.ulift.symm)
    exact ⟨n, ⟨((SheafOfModules.overFunctorMap (ringCatSheaf R) a).app M).symm ≪≫
      (SheafOfModules.overMap (ringCatSheaf R) a).mapIso e1 ≪≫
      (SheafOfModules.mapFreeIso (SheafOfModules.overMap (ringCatSheaf R) a) _
        (SheafOfModules.overMapUnitIso a).symm).symm⟩⟩
  obtain ⟨T1, h1, k1⟩ := key M hM
  obtain ⟨T2, h2, k2⟩ := key N hN
  exact ⟨T1 ⊓ T2, J.intersection_covering h1 h2, fun Z g hg => ⟨k1 Z g hg.1, k2 Z g hg.2⟩⟩

/-- Two finite locally free modules on the slice over `Y` become free of finite rank after
restriction along every member of one covering sieve of `Y`. -/
theorem finiteLocallyFree_pair_covering_slice
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] [HasPullbacks C]
    (Y : C) [(J.over Y).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : Over Y, HasSheafify ((J.over Y).over X) AddCommGrpCat.{u}]
    [∀ X : Over Y, ((J.over Y).over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (M N : SheafOfModules.{u} (ringCatSheaf (R.over Y)))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (R.over Y)) M)
    (hN : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (R.over Y)) N) :
    ∃ T ∈ J Y, ∀ (Z : C) (g : Z ⟶ Y), T g →
      (∃ n : ℕ, Nonempty ((SheafOfModules.overMap (ringCatSheaf R) g).obj M ≅
        SheafOfModules.free (ULift.{u} (Fin n)))) ∧
      (∃ n : ℕ, Nonempty ((SheafOfModules.overMap (ringCatSheaf R) g).obj N ≅
        SheafOfModules.free (ULift.{u} (Fin n)))) := by
  obtain ⟨T, hT, h⟩ := finiteLocallyFree_pair_covering (R.over Y) M N hM hN (Over.mk (𝟙 Y))
  refine ⟨Sieve.overEquiv _ T, hT, fun Z g hg => ?_⟩
  have hg' : T (Over.homMk g (by simp) : Over.mk g ⟶ Over.mk (𝟙 Y)) := by
    let k : Over.mk g ⟶ Over.mk (g ≫ (Over.mk (𝟙 Y)).hom) :=
      Over.homMk (U := Over.mk g) (V := Over.mk (g ≫ (Over.mk (𝟙 Y)).hom)) (𝟙 Z) (by simp)
    have h0 := T.downward_closed ((Sieve.overEquiv_iff T g).mp hg) k
    convert h0 using 1
    ext
    simp [k]
  have conv : ∀ (M : SheafOfModules.{u} (ringCatSheaf (R.over Y))) (n : ℕ),
      Nonempty (M.over (Over.mk g) ≅ SheafOfModules.free (ULift.{u} (Fin n))) →
      Nonempty ((SheafOfModules.overMap (ringCatSheaf R) g).obj M ≅
        SheafOfModules.free (ULift.{u} (Fin n))) := by
    rintro M n ⟨e⟩
    have h1 := (Stacks.SheafOfModules.sliceBackwardIso (ringCatSheaf R) g).app M
    have hu : SheafOfModules.unit ((ringCatSheaf R).over Z) ≅
        (Stacks.SheafOfModules.sliceBackward (ringCatSheaf R) g).obj
          (SheafOfModules.unit (((ringCatSheaf R).over Y).over (Over.mk g))) := Iso.refl _
    have hp : PreservesColimitsOfSize.{u, u}
        (Stacks.SheafOfModules.sliceBackward (ringCatSheaf R) g) := by
      rw [← Stacks.Cohomology.Localization.iteratedSliceModulesEquivalence_inverse J (ringCatSheaf R) g]
      infer_instance
    exact ⟨h1.symm ≪≫ (Stacks.SheafOfModules.sliceBackward (ringCatSheaf R) g).mapIso e ≪≫
      (SheafOfModules.mapFreeIso (Stacks.SheafOfModules.sliceBackward (ringCatSheaf R) g) _ hu).symm⟩
  obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := h _ _ hg'
  exact ⟨⟨n, conv M n hn⟩, ⟨m, conv N m hm⟩⟩
/-- The whole refinement step on an abstract site: a two-term representative with finite locally
free terms on the slice over `Y` becomes, along every member of one covering sieve of `Y`, a
two-term representative with finite free terms. -/
theorem twoTerm_free_refinement
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] [HasPullbacks C]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (Y : C) [(J.over Y).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : Over Y, HasSheafify ((J.over Y).over X) AddCommGrpCat.{u}]
    [∀ X : Over Y, ((J.over Y).over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [∀ Z, HasDerivedCategory.{u} (SheafOfModules.{u} ((ringCatSheaf R).over Z))]
    [∀ Z, PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (ringCatSheaf R) Z)]
    [∀ Z, PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (ringCatSheaf R) Z)]
    [∀ Z, (SheafOfModules.overFunctor.{u} (ringCatSheaf R) Z).Additive]
    (X : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))
    (K : CochainComplex (SheafOfModules.{u} ((ringCatSheaf R).over Y)) ℤ)
    (hz : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → IsZero (K.X n))
    (h0 : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (R.over Y)) (K.X 0))
    (h1 : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (R.over Y)) (K.X 1))
    (e : (SheafOfModules.overFunctor.{u} (ringCatSheaf R) Y).mapDerivedCategory.obj X ≅
      DerivedCategory.Q.obj K) :
    ∃ T ∈ J Y, ∀ (Z : C) (g : Z ⟶ Y), T g →
      ∃ L : CochainComplex (SheafOfModules.{u} ((ringCatSheaf R).over Z)) ℤ,
        (∀ n : ℤ, n ≠ 0 → n ≠ 1 → IsZero (L.X n)) ∧
        (∀ n : ℤ, n = 0 ∨ n = 1 →
          ∃ k : ℕ, Nonempty (L.X n ≅ SheafOfModules.free (ULift.{u} (Fin k)))) ∧
        Nonempty ((SheafOfModules.overFunctor.{u} (ringCatSheaf R) Z).mapDerivedCategory.obj X ≅
          DerivedCategory.Q.obj L) := by
  obtain ⟨T, hT, h⟩ := finiteLocallyFree_pair_covering_slice Y R (K.X 0) (K.X 1) h0 h1
  refine ⟨T, hT, fun Z g hg => ?_⟩
  have : (SheafOfModules.overMap.{u} (ringCatSheaf R) g).Additive := ⟨rfl⟩
  refine ⟨((SheafOfModules.overMap.{u} (ringCatSheaf R) g).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K, fun n a b =>
      Functor.map_isZero (SheafOfModules.overMap.{u} (ringCatSheaf R) g) (hz n a b), ?_,
    derived_overMap_representative (ringCatSheaf R) g X K e⟩
  rintro n (rfl | rfl)
  · exact (h Z g hg).1
  · exact (h Z g hg).2
end slice
end HodgeAtoms
