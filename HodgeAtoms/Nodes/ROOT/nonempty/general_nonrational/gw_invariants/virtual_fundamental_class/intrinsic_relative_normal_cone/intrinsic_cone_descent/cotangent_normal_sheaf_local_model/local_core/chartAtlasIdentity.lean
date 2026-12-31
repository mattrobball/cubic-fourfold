module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- A marked quotient point is a torsor with a section on the given test itself. -/
theorem chartAtlasSectionPoint {U : Scheme.{0}} {G C T : Over U}
    [GrpObj G] [ModObj G C] (t : T ⟶ C)
    (a : (totalProj (quotientSlice G C)).Fiber T.left)
    (s : T ⟶ a.1.fiber.E)
    (hp : (s.left ≫ a.1.fiber.π.left) ≫ eqToHom a.2 = 𝟙 T.left)
    (he : s.left ≫ a.1.fiber.eps.left = t.left) :
    ∃ (x : QuotientStackObj G C T) (u : T ⟶ x.E), u ≫ x.π = 𝟙 T ∧ u ≫ x.eps = t ∧
      a = SliceExtension.mk (F := quotientSlice G C) T.hom x := by
  have hg : SliceExtension.g a = T.hom := by
    have h : SliceExtension.g a = eqToHom a.2.symm ≫ a.1.base.hom := by
      clear hp he s
      generalize T.left = R at a ⊢
      rcases a with ⟨b,hb⟩
      subst R
      exact (Category.id_comp _).symm
    rw [h]
    have hw := Over.w (s ≫ a.1.fiber.π)
    exact (congrArg (· ≫ a.1.base.hom)
      (show eqToHom a.2.symm = (s ≫ a.1.fiber.π).left by
        apply (cancel_mono (eqToHom a.2)).mp
        rw [eqToHom_trans, eqToHom_refl]
        exact hp.symm)).trans hw
  obtain ⟨x,rfl⟩ : ∃ x : QuotientStackObj G C T,
      SliceExtension.mk (F := quotientSlice G C) T.hom x = a :=
    ⟨_, SliceExtension.mk_eta' a hg⟩
  refine ⟨x, s, Over.OverMorphism.ext ?_, Over.OverMorphism.ext he, rfl⟩
  exact (Category.comp_id (s.left ≫ x.π.left)).symm.trans hp

set_option backward.isDefEq.respectTransparency false in
/-- The chosen marked atlas is trivialized along the identity of the quotient. -/
theorem chartAtlasAlongIdentity {U : Scheme.{0}} {E H : QuasicoherentSheaf U}
    (d : E ⟶ H) (hH : Scheme.Modules.isFiniteLocallyFree U H.obj) :
    isConormalQuotientAtlasAlong d (conormalTranslationQuotient d)
      (conormalTranslationQuotient_chartAtlas d hH).choose
      (𝟙 (StackOver.toOver (conormalTranslationQuotient d))) := by
  let cone := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X
  let G := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X
  letI : GrpObj G := conormalTranslationGrpObjAdapter H
  letI : ModObj G cone := conormalTranslationAction d
  haveI : IsAffineHom G.hom := ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  haveI : Smooth G.hom := (conormalGroup_smooth H hH).1
  let b := conormalTranslationQuotient_chartAtlas d hH
  let atlas := b.choose
  have hpoint : ∀ (T : Over U) (t : T ⟶ cone),
      ∃ (x : QuotientStackObj G cone T) (s : T ⟶ x.E), s ≫ x.π = 𝟙 T ∧ s ≫ x.eps = t ∧
        ((atlas.app ⟨op T.left⟩).toFunctor.obj (ULift.up (Discrete.mk t.left))) =
          SliceExtension.mk (F := quotientSlice G cone) T.hom x := by
    intro T t
    have ht := b.choose_spec.choose_spec.2.2.2.2 T t
    exact chartAtlasSectionPoint (G := G) t
      ((atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨t.left⟩⟩) (b.choose_spec.choose T t) ht.1 ht.2
  constructor
  · exact TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id _
  · obtain ⟨x, s, -, -, h3⟩ := hpoint (Over.mk cone.hom) (Over.homMk (𝟙 cone.left) (Category.id_comp _))
    refine ⟨(TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv cone.left
      (schemeStack U)).fullyFaithfulFunctor.preimageIso (eqToIso ?_)⟩
    change ((conormalTranslationQuotient d).toBase.app ⟨op cone.left⟩).toFunctor.obj
        (((atlas).app ⟨op cone.left⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 cone.left)))) =
      ((schemeStackMap cone.hom).app ⟨op cone.left⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 cone.left)))
    change (atlas.app ⟨op cone.left⟩).toFunctor.obj ⟨⟨𝟙 cone.left⟩⟩ = _ at h3
    rw [h3]
    rfl
  · intro _ _ _ T t point
    obtain ⟨x, s, h1, h2, h3⟩ := hpoint T t
    letI : ModObj G x.E := x.act
    haveI := x.isTorsor
    haveI : IsModHom G x.eps := x.isEquivariant
    letI : ModObj G (G ⊗ T) := TauCeti.freeModObj G T
    haveI : IsModHom G (fppfTorsorSectionTrivializationIso (G := G) x.π s h1).hom :=
      fppfTorsorSectionTrivializationIso_isModHom (G := G) x.π s h1
    let i := fppfTorsorSectionTrivializationIso (G := G) x.π s h1
    have hm : (α_ G G T).inv ≫ (μ[G] ▷ T) ≫ i.hom = (G ◁ i.hom) ≫ γ[G, x.E] := by
      have h : γ[G, G ⊗ T] ≫ i.hom = (G ◁ i.hom) ≫ γ[G, x.E] := IsModHom.smul_hom
      rw [TauCeti.freeMod_smul] at h
      simpa only [Category.assoc] using h
    refine ⟨x, i.symm, ?_, ?_, ?_, ⟨eqToIso h3⟩⟩
    · rw [Iso.symm_hom, Iso.eq_inv_comp]
      exact fppfTorsorSectionTrivializationIso_hom_over (G := G) x.π s h1
    · have key : (G ◁ i.inv) ≫ (α_ G G T).inv ≫ (μ[G] ▷ T) ≫ i.hom = γ[G, x.E] := by
        rw [hm, ← MonoidalCategory.whiskerLeft_comp_assoc, i.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
      rw [Iso.symm_hom, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
        Iso.comp_inv_eq]
      simp only [Category.assoc]
      exact key.symm
    · have hi : i.hom = (G ◁ s) ≫ γ[G, x.E] := fppfTorsorSectionTrivializationIso_hom (G := G) x.π s h1
      have hε : γ[G, x.E] ≫ x.eps = (G ◁ x.eps) ≫ γ[G, cone] := IsModHom.smul_hom
      rw [Iso.symm_hom, Iso.eq_inv_comp, MonoidalCategory.id_tensorHom, hi, Category.assoc, hε,
        ← MonoidalCategory.whiskerLeft_comp_assoc, h2]

end HodgeAtoms.Stack.CotangentLocal
