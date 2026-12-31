module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.atlas_point_extension
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.SmoothnessOverNoetherianBase
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.HopkinsLevitzki

/-! # Smoothness of a stack from lifting objects over small extensions -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The residue field of a local algebra of finite type over an algebraically closed field is
algebraically closed. -/
theorem isAlgClosed_residueField_of_locallyOfFiniteType (K : Type u) [Field K]
    [IsAlgClosed K] {B : CommRingCat.{u}} [IsLocalRing B] (b : Spec B ⟶ Spec (CommRingCat.of K))
    (hb : LocallyOfFiniteType b) : IsAlgClosed (IsLocalRing.ResidueField B) := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective b
  have h : ψ.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hb
  let θ : K →+* IsLocalRing.ResidueField B := (IsLocalRing.residue B).comp ψ.hom
  have hθ : θ.FiniteType :=
    (RingHom.FiniteType.of_surjective _ IsLocalRing.residue_surjective).comp h
  let : Algebra K (IsLocalRing.ResidueField B) := θ.toAlgebra
  have : Algebra.FiniteType K (IsLocalRing.ResidueField B) := hθ
  have : Module.Finite K (IsLocalRing.ResidueField B) :=
    finite_of_finite_type_of_isJacobsonRing K _
  exact IsAlgClosed.of_ringEquiv K _
    (RingEquiv.ofBijective (algebraMap K (IsLocalRing.ResidueField B))
      IsAlgClosed.algebraMap_bijective_of_isIntegral)

set_option backward.isDefEq.respectTransparency false in
/-- The value of an atlas at a point is the restriction, along that point, of an object of the
slice pseudofunctor over the atlas scheme. -/
theorem exists_atlas_object {S : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (A : SmoothAtlas (StackOver.ofSlice F hG hS).X.toSchPseudofunctor) :
    ∃ y : F.obj ⟨op (Over.mk ((StackOver.ofSlice F hG hS).atlasStr A))⟩,
      ∀ {T : Over S} (v : T ⟶ Over.mk ((StackOver.ofSlice F hG hS).atlasStr A)),
        Nonempty ((A.map.app ⟨op T.left⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T.left ⟶ A.U)) from ⟨⟨v.left⟩⟩) ≅
          (inclFibre (F := F) T.left T.hom).obj ((F.map v.op.toLoc).toFunctor.obj y)) := by
  let b : (totalProj F).Fiber A.U := (A.map.app ⟨op A.U⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
  obtain ⟨y, hy⟩ : ∃ y : F.obj ⟨op (Over.mk ((StackOver.ofSlice F hG hS).atlasStr A))⟩,
      (inclFibre (F := F) A.U ((StackOver.ofSlice F hG hS).atlasStr A)).obj y = b :=
    ⟨_, SliceExtension.mk_eta b⟩
  refine ⟨y, fun {T} v => ⟨?_⟩⟩
  have e1 : (A.map.app ⟨op T.left⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T.left ⟶ A.U)) from ⟨⟨v.left ≫ 𝟙 A.U⟩⟩) ≅
      ((sliceExtension F).map v.left.op.toLoc).toFunctor.obj b :=
    (Cat.Hom.toNatIso (A.map.naturality v.left.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
  exact eqToIso (congrArg (fun w : T.left ⟶ A.U => (A.map.app ⟨op T.left⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T.left ⟶ A.U)) from ⟨⟨w⟩⟩)) (Category.comp_id v.left).symm) ≪≫
    e1 ≪≫ eqToIso ((congrArg ((sliceExtension F).map v.left.op.toLoc).toFunctor.obj hy).symm.trans
      (pullObj_mk (F := F) v y).symm)


/-- A stack over an algebraically closed field with a smooth atlas locally of finite type is
smooth as soon as its objects lift along every small extension of Artinian local algebras of
finite type over the field. -/
theorem isSmoothOver_ofSlice_of_smallExtension_lifts (K : Type u) [Field K] [IsAlgClosed K]
    (F : LocallyDiscrete (Over (Spec (CommRingCat.of K)))ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ U : (Over (Spec (CommRingCat.of K)))ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over (Spec (CommRingCat.of K))))
    (A : SmoothAtlas (StackOver.ofSlice F hG hS).X.toSchPseudofunctor)
    (hA : LocallyOfFiniteType ((StackOver.ofSlice F hG hS).atlasStr A))
    (hlift : ∀ ⦃B' B : CommRingCat.{u}⦄ (φ : B' ⟶ B),
      Stacks.InfinitesimalLifting.IsSmallExtension φ →
      ∀ (b : Spec B' ⟶ Spec (CommRingCat.of K)), LocallyOfFiniteType b →
      ∀ x : F.obj ⟨op (Over.mk (Spec.map φ ≫ b))⟩,
        ∃ y : F.obj ⟨op (Over.mk b)⟩,
          Nonempty ((F.map (Over.homMk (Spec.map φ) :
            Over.mk (Spec.map φ ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj y ≅ x)) :
    IsSmoothOver (StackOver.ofSlice F hG hS) := by
  obtain ⟨y₀, hy₀⟩ := exists_atlas_object F hG hS A
  refine ⟨A, (Stacks.AlgebraicGeometry.smooth_iff_lifts_finiteType_smallExtensions
    ((StackOver.ofSlice F hG hS).atlasStr A)).mpr ?_⟩
  intro B' B φ hφ α β hβ hcomm
  have hB' : IsLocalRing B' := hφ.1
  have hB : IsLocalRing B := hφ.2.1
  have hAB' : IsArtinianRing B' := hφ.2.2.1
  have hAB : IsArtinianRing B := hφ.2.2.2.1
  have hs : Function.Surjective φ.hom := hφ.2.2.2.2.1
  have hfin : LocallyOfFiniteType β := hβ.1
  have hcl : IsClosedImmersion (Spec.map φ) := IsClosedImmersion.spec_of_surjective φ hs
  have hκ : IsAlgClosed (IsLocalRing.ResidueField B) :=
    isAlgClosed_residueField_of_locallyOfFiniteType K (Spec.map φ ≫ β) inferInstance
  have hnφ : IsNilpotent (RingHom.ker φ.hom) := by
    obtain ⟨k, hk⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal B').mp inferInstance
    exact ⟨k, eq_bot_iff.mpr ((Ideal.pow_right_mono
      (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ.hom)) k).trans hk.le)⟩
  have hnρ : IsNilpotent (RingHom.ker (IsLocalRing.residue B)) := by
    rw [IsLocalRing.ker_residue]
    exact (isArtinianRing_iff_isNilpotent_maximalIdeal B).mp inferInstance
  let a : Over.mk (Spec.map φ ≫ β) ⟶ Over.mk ((StackOver.ofSlice F hG hS).atlasStr A) :=
    Over.homMk α hcomm
  let j : Over.mk (Spec.map φ ≫ β) ⟶ Over.mk β := Over.homMk (Spec.map φ)
  obtain ⟨y, ⟨e⟩⟩ := hlift φ hφ β hfin ((F.map a.op.toLoc).toFunctor.obj y₀)
  obtain ⟨i₁⟩ := hy₀ a
  have i₂ := i₁ ≪≫ (inclFibre (F := F) _ _).mapIso e.symm ≪≫ eqToIso (pullObj_mk (F := F) j y)
  obtain ⟨γ, hγ, ⟨i₃⟩⟩ := exists_atlasPoint_extension A.map A.isSmooth
    (IsLocalRing.ResidueField B) φ hs hnφ (CommRingCat.ofHom (IsLocalRing.residue B))
    IsLocalRing.residue_surjective hnρ ((inclFibre (F := F) (Spec B') β).obj y) α i₂
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨i₄⟩ := hy₀ (Over.homMk γ rfl :
    Over.mk (γ ≫ (StackOver.ofSlice F hG hS).atlasStr A) ⟶
      Over.mk ((StackOver.ofSlice F hG hS).atlasStr A))
  exact eq_of_inclFibre_iso (i₄.symm ≪≫ i₃)

end HodgeAtoms.Stack
