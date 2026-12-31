module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_injective.chart_cover_factorisation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_injective.chart_spec_eq
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open MonoidalCategory HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- It is enough to test the degree-one chart characterization on affine test schemes. -/
@[blueprint "normal_cone_degree_one_injective_affine"]
theorem normalConeDegreeOneInjectiveAffine
    {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i] :
    let C := (Over.mk i.normalConeToBase)
    let D := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    let B := LinearForms i.conormal.obj (UnitModule U)
    ∀ (j : yoneda.obj C ⟶ B),
      (∀ (T : Over U) (c : T ⟶ C) (W : P.affineOpens)
        (χ : T.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded)),
        c.left ≫ (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
            pullback.fst D.toBase i = χ ≫ D.cover.f W →
        ∀ x : ↥(i.ker.ideal W ^ 1),
          let g := T.hom
          let m : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) :=
            j.app (op T) c
          let m' := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
            (m ≫ (Scheme.Modules.pullbackObjUnitIso g).hom)
          let m'' := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
            (i.conormalObjIsoPullbackKer.inv ≫ m')
          let xI := i.ker.sectionMk (x : Γ(P, W.1))
            (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property)
          m''.app W.1 xI =
            T.left.presheaf.map (g ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
              (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)))) →
      ∀ T : Over U, IsAffine T.left → Function.Injective (j.app (op T)) := by
  intro C D B j hj T hT a b hab
  have hCover := HodgeAtoms.Stack.chartCoverFactorisation i (a : T ⟶ (Over.mk i.normalConeToBase))
    (b : T ⟶ (Over.mk i.normalConeToBase))
  obtain ⟨𝒰, hAff, hFactor⟩ := hCover
  have hD : (a : T ⟶ (Over.mk i.normalConeToBase)).left ≫
      (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
      pullback.fst (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i =
      (b : T ⟶ (Over.mk i.normalConeToBase)).left ≫
      (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
      pullback.fst (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i := by
    apply Scheme.Cover.hom_ext 𝒰
    intro jj
    obtain ⟨W, χ₁, χ₂, hcomp₁, hcomp₂⟩ := hFactor jj
    have hχ : χ₁ = χ₂ := by
      let V' : Over U := Over.mk (𝒰.f jj ≫ T.hom)
      let f : V' ⟶ T := Over.homMk (𝒰.f jj) rfl
      have hJr : j.app (op V') ((yoneda.obj C).map f.op a) =
          j.app (op V') ((yoneda.obj C).map f.op b) := by
        rw [j.naturality_apply f.op a, j.naturality_apply f.op b, hab]
      have hjEq : j.app (op V') (f ≫ (a : T ⟶ C)) = j.app (op V') (f ≫ (b : T ⟶ C)) := by
        simpa using hJr
      have hf_left : CategoryTheory.Over.Hom.left f = 𝒰.f jj := rfl
      have hcomp₁' : (f ≫ (a : T ⟶ C)).left ≫
          (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
          pullback.fst (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i =
          χ₁ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W := by
        simpa [Category.assoc, hf_left] using hcomp₁
      have hcomp₂' : (f ≫ (b : T ⟶ C)).left ≫
          (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
          pullback.fst (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i =
          χ₂ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W := by
        simpa [Category.assoc, hf_left] using hcomp₂
      have hRestr : ∀ x : ↥(i.ker.ideal W ^ 1),
          V'.left.presheaf.map (V'.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
            (χ₁.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))) =
          V'.left.presheaf.map (V'.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
            (χ₂.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))) := by
        intro x
        have e₁ := hj V' (f ≫ (a : T ⟶ C)) W χ₁ hcomp₁' x
        have e₂ := hj V' (f ≫ (b : T ⟶ C)) W χ₂ hcomp₂' x
        rw [← e₁, ← e₂, hjEq]
      have hBase : (𝒰.f jj ≫ ((a : T ⟶ C).left ≫
            (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
            pullback.fst D.toBase i)) ≫ D.toBase = V'.hom ≫ i := by
        have hc : (a : T ⟶ C).left ≫ C.hom = T.hom := by
          simpa using (a : T ⟶ C).w
        have hiso : (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
            pullback.snd D.toBase i = C.hom := by
          show (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
            pullback.snd (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i =
            Scheme.Hom.normalConeToBase i
          simpa using (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.w
        have hpb : pullback.fst D.toBase i ≫ D.toBase = pullback.snd D.toBase i ≫ i :=
          pullback.condition
        have hiso3 : (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
            pullback.snd D.toBase i ≫ i = C.hom ≫ i := by
          rw [← Category.assoc, hiso]
        have ha3 : (a : T ⟶ C).left ≫ C.hom ≫ i = T.hom ≫ i := by
          rw [← Category.assoc, hc]
        have hMiddle : (a : T ⟶ C).left ≫ (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
            pullback.snd D.toBase i ≫ i = T.hom ≫ i := by
          rw [hiso3, ha3]
        calc (𝒰.f jj ≫ ((a : T ⟶ C).left ≫
              (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
              pullback.fst D.toBase i)) ≫ D.toBase
            = 𝒰.f jj ≫ ((a : T ⟶ C).left ≫ (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
              pullback.snd D.toBase i ≫ i) := by
              simp [Category.assoc, hpb]
          _ = 𝒰.f jj ≫ (T.hom ≫ i) := by
              rw [hMiddle]
          _ = V'.hom ≫ i := by
              show 𝒰.f jj ≫ T.hom ≫ i = (𝒰.f jj ≫ T.hom) ≫ i
              rw [Category.assoc]
      have hFactorEq : V'.hom ≫ i =
          (χ₁ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).natTrans.app W) ≫
            W.1.ι := by
        calc V'.hom ≫ i
            = (𝒰.f jj ≫ ((a : T ⟶ C).left ≫
              (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
              pullback.fst D.toBase i)) ≫ D.toBase := hBase.symm
          _ = (χ₁ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W) ≫
              (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase := by
              rw [hcomp₁]
          _ = χ₁ ≫ ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W ≫
              (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase) := by
              exact Category.assoc _ _ _
          _ = χ₁ ≫ ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).natTrans.app W ≫
              W.1.ι) := by
              have hInner : (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W ≫
                  (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase =
                  (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).natTrans.app W ≫ W.1.ι := by
                erw [Scheme.Cover.RelativeGluingData.cover_f, Scheme.Cover.RelativeGluingData.ι_toBase]
              exact congrArg (fun φ => χ₁ ≫ φ) hInner
          _ = (χ₁ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).natTrans.app W) ≫
              W.1.ι := by
              exact (Category.assoc _ _ _).symm
      have hPre : (V'.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)) = ⊤ := by
        ext x
        simp
        show (V'.hom ≫ i) x ∈ W.1
        rw [show (V'.hom ≫ i) x =
            W.1.ι ((χ₁ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).natTrans.app W) x) from by
          rw [hFactorEq]
          erw [Scheme.Hom.comp_apply]]
        have hMem : W.1.ι ((χ₁ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).natTrans.app W) x) ∈
            Scheme.Hom.opensRange W.1.ι :=
          Scheme.Hom.mem_opensRange.mpr ⟨_, rfl⟩
        rwa [Scheme.Opens.opensRange_ι] at hMem
      have hDeg1 : ∀ x : ↥(i.ker.ideal W ^ 1),
          (χ₁.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))) =
          (χ₂.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))) := by
        intro x
        have h := hRestr x
        rw [hPre] at h
        have hid : (TopologicalSpace.Opens.leTop (⊤ : V'.left.Opens)).op =
            CategoryTheory.CategoryStruct.id _ := rfl
        rw [hid] at h
        simp at h
        exact h
      have hBase₂ : (𝒰.f jj ≫ ((b : T ⟶ C).left ≫
            (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
            pullback.fst D.toBase i)) ≫ D.toBase = V'.hom ≫ i := by
        have hb : (b : T ⟶ C).left ≫ C.hom = T.hom := by
          simpa using (b : T ⟶ C).w
        have hiso₂ : (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
            pullback.snd D.toBase i = C.hom := by
          show (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
            pullback.snd (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i =
            Scheme.Hom.normalConeToBase i
          simpa using (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.w
        have hpb₂ : pullback.fst D.toBase i ≫ D.toBase = pullback.snd D.toBase i ≫ i :=
          pullback.condition
        have hiso3₂ : (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
            pullback.snd D.toBase i ≫ i = C.hom ≫ i := by
          rw [← Category.assoc, hiso₂]
        have hb3 : (b : T ⟶ C).left ≫ C.hom ≫ i = T.hom ≫ i := by
          rw [← Category.assoc, hb]
        have hMiddle₂ : (b : T ⟶ C).left ≫ (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
            pullback.snd D.toBase i ≫ i = T.hom ≫ i := by
          rw [hiso3₂, hb3]
        calc (𝒰.f jj ≫ ((b : T ⟶ C).left ≫
              (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
              pullback.fst D.toBase i)) ≫ D.toBase
            = 𝒰.f jj ≫ ((b : T ⟶ C).left ≫ (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
              pullback.snd D.toBase i ≫ i) := by
              simp [Category.assoc, hpb₂]
          _ = 𝒰.f jj ≫ (T.hom ≫ i) := by
              rw [hMiddle₂]
          _ = V'.hom ≫ i := by
              show 𝒰.f jj ≫ T.hom ≫ i = (𝒰.f jj ≫ T.hom) ≫ i
              rw [Category.assoc]
      have hFactorEq₂ : V'.hom ≫ i =
          (χ₂ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).natTrans.app W) ≫
            W.1.ι := by
        calc V'.hom ≫ i
            = (𝒰.f jj ≫ ((b : T ⟶ C).left ≫
              (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
              pullback.fst D.toBase i)) ≫ D.toBase := hBase₂.symm
          _ = (χ₂ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W) ≫
              (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase := by
              rw [hcomp₂]
          _ = χ₂ ≫ ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W ≫
              (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase) := by
              exact Category.assoc _ _ _
          _ = χ₂ ≫ ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).natTrans.app W ≫
              W.1.ι) := by
              have hInner₂ : (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W ≫
                  (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase =
                  (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).natTrans.app W ≫ W.1.ι := by
                erw [Scheme.Cover.RelativeGluingData.cover_f, Scheme.Cover.RelativeGluingData.ι_toBase]
              exact congrArg (fun φ => χ₂ ≫ φ) hInner₂
          _ = (χ₂ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).natTrans.app W) ≫
              W.1.ι := by
              exact (Category.assoc _ _ _).symm
      have hBaseEq : (χ₁ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).natTrans.app W) ≫ W.1.ι =
          (χ₂ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).natTrans.app W) ≫ W.1.ι :=
        hFactorEq.symm.trans hFactorEq₂
      exact HodgeAtoms.Stack.chartSpecEq i W χ₁ χ₂ hBaseEq hDeg1
    have e1 : 𝒰.f jj ≫ ((a : T ⟶ (Over.mk i.normalConeToBase)).left ≫
        (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
        pullback.fst (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i) =
        χ₁ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W := by
      simpa [Category.assoc] using hcomp₁
    have e2 : 𝒰.f jj ≫ ((b : T ⟶ (Over.mk i.normalConeToBase)).left ≫
        (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
        pullback.fst (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i) =
        χ₂ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W := by
      simpa [Category.assoc] using hcomp₂
    rw [e1, e2, hχ]
  have hMono : Mono ((Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
      pullback.fst (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i) :=
    inferInstance
  have hleft : (a : T ⟶ (Over.mk i.normalConeToBase)).left =
      (b : T ⟶ (Over.mk i.normalConeToBase)).left := by
    exact (cancel_mono _).mp hD
  have habEq : (a : T ⟶ (Over.mk i.normalConeToBase)) =
      (b : T ⟶ (Over.mk i.normalConeToBase)) :=
    Over.OverMorphism.ext hleft
  exact habEq

/-- Injectivity of a natural transformation out of a scheme functor can be tested on affine
test schemes, since every scheme is covered by affine opens. -/
@[blueprint "normal_cone_injective_of_affine_tests"]
theorem normalConeInjectiveOfAffineTests
    {U : Scheme.{u}} {C : Over U} {B : (Over U)ᵒᵖ ⥤ Type u}
    (j : yoneda.obj C ⟶ B)
    (h : ∀ T : Over U, IsAffine T.left → Function.Injective (j.app (op T))) :
    ∀ T : Over U, Function.Injective (j.app (op T)) := by
  intro T a b hab
  have hleft : ∀ i : T.left.affineCover.I₀,
      T.left.affineCover.f i ≫ (a : T ⟶ C).left = T.left.affineCover.f i ≫ (b : T ⟶ C).left := by
    intro i
    let W : Over U := Over.mk (T.left.affineCover.f i ≫ T.hom)
    let f : W ⟶ T := Over.homMk (T.left.affineCover.f i) rfl
    have hAff : IsAffine W.left := by
      change IsAffine (T.left.affineCover.X i)
      infer_instance
    have hj' : j.app (op W) ((yoneda.obj C).map f.op a) =
        j.app (op W) ((yoneda.obj C).map f.op b) := by
      rw [j.naturality_apply f.op a, j.naturality_apply f.op b, hab]
    have hEqOver : (yoneda.obj C).map f.op a = (yoneda.obj C).map f.op b := h W hAff hj'
    have hEq : f ≫ (a : T ⟶ C) = f ≫ (b : T ⟶ C) := by
      simpa using hEqOver
    have hLeft := congrArg CategoryTheory.Over.Hom.left hEq
    have hf_left : CategoryTheory.Over.Hom.left f = T.left.affineCover.f i := rfl
    simp [hf_left] at hLeft
    exact hLeft
  have hEqLeft : (a : T ⟶ C).left = (b : T ⟶ C).left :=
    Scheme.Cover.hom_ext T.left.affineCover _ _ hleft
  have hEq : (a : T ⟶ C) = (b : T ⟶ C) :=
    CategoryTheory.Over.OverMorphism.ext hEqLeft
  exact hEq

end HodgeAtoms.Stack
