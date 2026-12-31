module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTotal
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.FinitePresentation
import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme
import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_trivialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.total_space_helpers

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

/-- The additive group of a finite locally free module is smooth and locally of finite type. -/
@[blueprint "HodgeAtoms.Stack.conormalGroup_smooth"]
theorem conormalGroup_smooth {U : Scheme.{0}} (H : QuasicoherentSheaf U)
    (hH : Scheme.Modules.isFiniteLocallyFree U H.obj) :
    Smooth ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom ∧
      LocallyOfFiniteType ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom := by
  let tangent := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X
  have hLoc0 : IsZariskiLocalAtTarget @Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Smooth.{0}
  have : MorphismProperty.RespectsIso @Smooth.{0} := hLoc0.toRespects
  let EG : FiniteLocallyFreeSheaf U := ⟨H.obj, hH⟩
  let ED := FiniteLocallyFreeSheaf.dual EG
  have hsmTot : Smooth ((totalSpaceScheme U).obj ED).hom :=
    SmoothAmbientConeQuotient.smooth_totalSpaceScheme ED
  let qcIso : H ≅ (FiniteLocallyFreeSheaf.toQuasicoherent U).obj ED.dual :=
    (FiniteLocallyFreeSheaf.toQuasicoherent U).mapIso (FiniteLocallyFreeSheaf.evalIso EG)
  let specIso : (relativeSpec U).obj (op ((symmetricAlgebra U).obj H)) ≅
      (totalSpaceScheme U).obj ED :=
    ((relativeSpec U).mapIso (((symmetricAlgebra U).mapIso qcIso).op)).symm
  let isoO : tangent ≅ (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj ED) :=
    (MorphismProperty.Over.forget _ _ U).mapIso specIso
  have hsm : Smooth tangent.hom := by
    have hw : isoO.hom.left ≫ ((totalSpaceScheme U).obj ED).hom = tangent.hom := Over.w isoO.hom
    have hiso : IsIso isoO.hom.left := ((Over.forget U).mapIso isoO).isIso_hom
    rw [← hw]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth.{0})
      isoO.hom.left _).mpr hsmTot
  haveI : H.obj.IsFinitePresentation := inferInstanceAs EG.obj.IsFinitePresentation
  have hfp : LocallyOfFinitePresentation
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).hom :=
    locallyOfFinitePresentation_relativeSpecSymmetricAlgebra H
  exact ⟨hsm, inferInstanceAs (LocallyOfFiniteType
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).hom)⟩

/-- For a map `d : E ⟶ H` of quasicoherent modules with `H` finite locally free, the translation
quotient of the cone of `E` by the additive group of `H` is algebraic and has a smooth surjective
atlas from the cone which sends each point to the trivial torsor, with its unit section. -/
@[blueprint "HodgeAtoms.Stack.conormalTranslationQuotient_chartAtlas"]
theorem conormalTranslationQuotient_chartAtlas {U : Scheme.{0}} {E H : QuasicoherentSheaf U}
    (d : E ⟶ H) (hH : Scheme.Modules.isFiniteLocallyFree U H.obj) :
    let cone := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X
    ∃ (atlas : (schemeStack cone.left).toSchPseudofunctor ⟶
          (conormalTranslationQuotient d).X.toSchPseudofunctor)
      (atlasSection : ∀ (T : Over U) (c : T ⟶ cone),
        letI := conormalTranslationGrpObjAdapter H
        letI := conormalTranslationAction d
        let atlasT := (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c.left⟩⟩
        T ⟶ ((conormalQuotientTotal d).obj ⟨T.left, atlasT⟩).fiber.E),
      isConormalQuotientAtlas d (conormalTranslationQuotient d) atlas ∧
      IsAlgebraicStack (conormalTranslationQuotient d).X ∧
      IsRepresentableWith (HoldsViaSome @Smooth) atlas ∧
      IsRepresentableWith (HoldsViaSome @Surjective) atlas ∧
      ∀ (T : Over U) (c : T ⟶ cone),
        letI := conormalTranslationGrpObjAdapter H
        letI := conormalTranslationAction d
        let atlasT := (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c.left⟩⟩
        let x := ((conormalQuotientTotal d).obj ⟨T.left, atlasT⟩).fiber
        ((atlasSection T c).left ≫ x.π.left) ≫ eqToHom atlasT.2 = 𝟙 T.left ∧
          (atlasSection T c).left ≫ x.eps.left = c.left := by
  intro cone
  let G := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X
  letI : GrpObj G := conormalTranslationGrpObjAdapter H
  letI : ModObj G cone := conormalTranslationAction d
  haveI : IsAffineHom G.hom := ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  haveI : Smooth G.hom := (conormalGroup_smooth H hH).1
  haveI : LocallyOfFiniteType G.hom := (conormalGroup_smooth H hH).2
  have hpoint : ∀ (T : Over U) (t : T ⟶ cone),
      ∃ (x : QuotientStackObj G cone T) (s : T ⟶ x.E), s ≫ x.π = 𝟙 T ∧ s ≫ x.eps = t ∧
        ((quotientAtlasMap G cone).app ⟨op T.left⟩).toFunctor.obj (ULift.up (Discrete.mk t.left)) =
          SliceExtension.mk (F := quotientSlice G cone) T.hom x := by
    intro T t
    obtain ⟨Tl, Th, rfl⟩ : ∃ (Tl : Scheme.{0}) (h : Tl ⟶ U), T = Over.mk h :=
      ⟨T.left, T.hom, rfl⟩
    obtain ⟨f, hf, rfl⟩ : ∃ (f : Tl ⟶ cone.left) (hf : f ≫ cone.hom = Th), t = Over.homMk f hf :=
      ⟨t.left, Over.w t, Over.OverMorphism.ext rfl⟩
    subst hf
    obtain ⟨x, s, h1, h2, h3⟩ := quotientAtlasMap_point G cone f
    exact ⟨x, s, h1, h2, h3⟩
  have hsec : ∀ (T : Over U) (c : T ⟶ cone),
      let atlasT := ((quotientAtlasMap G cone).app ⟨op T.left⟩).toFunctor.obj
        (ULift.up (Discrete.mk c.left))
      ∃ σ : T ⟶ atlasT.1.fiber.E,
        (σ.left ≫ atlasT.1.fiber.π.left) ≫ eqToHom atlasT.2 = 𝟙 T.left ∧
          σ.left ≫ atlasT.1.fiber.eps.left = c.left := by
    intro T c atlasT
    obtain ⟨x, s, h1, h2, h3⟩ := hpoint T c
    have key : ∀ a : (totalProj (quotientSlice G cone)).Fiber T.left,
        a = SliceExtension.mk (F := quotientSlice G cone) T.hom x →
        ∃ σ : T ⟶ a.1.fiber.E,
          (σ.left ≫ a.1.fiber.π.left) ≫ eqToHom a.2 = 𝟙 T.left ∧
            σ.left ≫ a.1.fiber.eps.left = c.left := by
      rintro a rfl
      exact ⟨s, (Category.comp_id _).trans (congrArg CommaMorphism.left h1),
        congrArg CommaMorphism.left h2⟩
    exact key atlasT h3
  have hrepr := quotientAtlasMap_isRepresentable G cone
  have halg : IsAlgebraicStack (conormalTranslationQuotient d).X :=
    quotientStackByGroupScheme_isArtin G cone
  refine ⟨quotientAtlasMap G cone, fun T c => (hsec T c).choose, ?_, halg, hrepr.1, hrepr.2,
    fun T c => (hsec T c).choose_spec⟩
  refine isConormalQuotientAtlas_intro d _ _
    (𝟙 (StackOver.toOver (conormalTranslationQuotient d))) ⟨?_, ?_, ?_⟩
  · exact TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id _
  · obtain ⟨x, s, -, -, h3⟩ := quotientAtlasMap_point G cone (𝟙 cone.left)
    refine ⟨(TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv cone.left
      (schemeStack U)).fullyFaithfulFunctor.preimageIso (eqToIso ?_)⟩
    change ((conormalTranslationQuotient d).toBase.app ⟨op cone.left⟩).toFunctor.obj
        (((quotientAtlasMap G cone).app ⟨op cone.left⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 cone.left)))) =
      ((schemeStackMap cone.hom).app ⟨op cone.left⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 cone.left)))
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

end HodgeAtoms.Stack
