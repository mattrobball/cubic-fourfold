module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas.elim.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_trivialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.chart_action_of_lift.presents_chart.strong_trans_id_comp
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

universe uC uD

/-- Casting along an index equality is heterogeneously equal to the original term. -/
theorem heq_cast_index {idx : Type uC} {β : idx → Type uD} {i i' : idx} (h : i = i')
    (a : β i) : HEq (h ▸ a) a := by
  cases h
  exact HEq.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The total space of a quotient stack object transported along a base equality. -/
theorem quotientStackObj_cast_E {S : Scheme.{0}} {G Cc T' T : Over S} [GrpObj G]
    [ModObj G Cc] (h : T' = T) (q : QuotientStackObj G Cc T') : (h ▸ q).E = q.E := by
  cases h
  rfl

/-- The projection of a quotient stack object transported along a base equality. -/
theorem quotientStackObj_cast_π {S : Scheme.{0}} {G Cc T' T : Over S} [GrpObj G]
    [ModObj G Cc] (h : T' = T) (q : QuotientStackObj G Cc T') :
    (h ▸ q).π = eqToHom (quotientStackObj_cast_E h q) ≫ q.π ≫ eqToHom h := by
  cases h
  simp

/-- The equivariant map of a quotient stack object transported along a base equality. -/
theorem quotientStackObj_cast_eps {S : Scheme.{0}} {G Cc T' T : Over S} [GrpObj G]
    [ModObj G Cc] (h : T' = T) (q : QuotientStackObj G Cc T') :
    (h ▸ q).eps = eqToHom (quotientStackObj_cast_E h q) ≫ q.eps := by
  cases h
  simp

/-- Composing an eqToHom on the left is heterogeneously equal to the original map. -/
theorem heq_eqToHom_comp {X Y Z : Scheme.{0}} (h : X = Y) (f : Y ⟶ Z) :
    HEq (eqToHom h ≫ f) f := by
  cases h
  exact heq_of_eq (by simp)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical chart atlas of a translation quotient is the atlas along the
identity, by its section properties. -/
theorem conormalTranslationQuotient_chartAtlas_along_id {U : Scheme.{0}}
    {I V : QuasicoherentSheaf U} (d : I ⟶ V)
    (hV : Scheme.Modules.isFiniteLocallyFree U V.obj) :
    isConormalQuotientAtlasAlong d (conormalTranslationQuotient d)
      (conormalTranslationQuotient_chartAtlas d hV).choose
      (𝟙 (StackOver.toOver (conormalTranslationQuotient d))) := by
  set atlas := (conormalTranslationQuotient_chartAtlas d hV).choose with hatlas
  obtain ⟨φ₀, hφ₀⟩ := isConormalQuotientAtlas_exists d (conormalTranslationQuotient d)
    (conormalTranslationQuotient_chartAtlas d hV).choose
    (conormalTranslationQuotient_chartAtlas d hV).choose_spec.choose_spec.1
  have hsec := (conormalTranslationQuotient_chartAtlas d hV).choose_spec.choose_spec.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · exact TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id _
  · refine ⟨eqToIso ?_ ≪≫ hφ₀.overBase.some⟩
    have hw : Over.Hom.left φ₀ ≫ (conormalTranslationQuotient d).toBase =
        (conormalTranslationQuotient d).toBase := Over.Hom.w φ₀
    have hid : (𝟙 (conormalTranslationQuotient d).X.toSchPseudofunctor) ≫
        (conormalTranslationQuotient d).toBase = (conormalTranslationQuotient d).toBase :=
      catStrongTrans_id_comp _
    calc ((atlas ≫ 𝟙 (conormalTranslationQuotient d).X.toSchPseudofunctor) ≫
          (conormalTranslationQuotient d).toBase)
        = atlas ≫ (conormalTranslationQuotient d).toBase :=
          (strongTrans_vcomp_assoc atlas _ _).trans
            (congrArg (fun g : (conormalTranslationQuotient d).X.toSchPseudofunctor ⟶
              (schemeStack U).toSchPseudofunctor => atlas ≫ g) hid)
      _ = ((atlas ≫ Over.Hom.left φ₀) ≫ (conormalTranslationQuotient d).toBase) :=
          (congrArg (fun g : (conormalTranslationQuotient d).X.toSchPseudofunctor ⟶
            (schemeStack U).toSchPseudofunctor => atlas ≫ g) hw).symm.trans
            (strongTrans_vcomp_assoc atlas _ _).symm
  · refine fun T x => ?_
    letI := conormalTranslationGrpObjAdapter V
    letI := conormalTranslationAction d
    let atlasT := ((conormalTranslationQuotient_chartAtlas d hV).choose.app
      ⟨op T.left⟩).toFunctor.obj ⟨⟨x.left⟩⟩
    let fiber := ((conormalQuotientTotal d).obj ⟨T.left, atlasT⟩).fiber
    let σ := (conormalTranslationQuotient_chartAtlas d hV).choose_spec.choose T x
    obtain ⟨h1p, h2p⟩ := hsec T x
    have hTT : ((conormalQuotientTotal d).obj ⟨T.left, atlasT⟩).base = T := by
      obtain ⟨Tl, Th, rfl⟩ : ∃ (Tl : Scheme.{0}) (h : Tl ⟶ U), T = Over.mk h :=
        ⟨T.left, T.hom, rfl⟩
      have hleft : ((conormalQuotientTotal d).obj ⟨Tl, atlasT⟩).base.left = Tl :=
        atlasT.2
      have hσπ : σ.left ≫ fiber.π.left = eqToHom atlasT.2.symm := by
        have h := congrArg (· ≫ eqToHom atlasT.2.symm) h1p
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
          Category.id_comp] at h
        exact h
      have hw1 : σ.left ≫ fiber.E.hom = Th := Over.w σ
      have hw2 : fiber.π.left ≫ ((conormalQuotientTotal d).obj ⟨Tl, atlasT⟩).base.hom =
          fiber.E.hom := Over.w fiber.π
      have hTh : Th = eqToHom atlasT.2.symm ≫
          ((conormalQuotientTotal d).obj ⟨Tl, atlasT⟩).base.hom := by
        rw [← hw1, ← hw2, ← Category.assoc, hσπ]
      have hhom : ((conormalQuotientTotal d).obj ⟨Tl, atlasT⟩).base.hom =
          eqToHom atlasT.2 ≫ Th := by
        rw [hTh, ← Category.assoc]
        simp
      show Over.mk ((conormalQuotientTotal d).obj ⟨Tl, atlasT⟩).base.hom = Over.mk Th
      congr
      refine (heq_of_eq hhom).trans ?_
      exact heq_eqToHom_comp atlasT.2 Th
    let trivial := hTT ▸ fiber
    have hE : trivial.E = fiber.E := quotientStackObj_cast_E hTT fiber
    have hπtriv : trivial.π = eqToHom hE ≫ fiber.π ≫ eqToHom hTT :=
      quotientStackObj_cast_π hTT fiber
    have hεtriv : trivial.eps = eqToHom hE ≫ fiber.eps :=
      quotientStackObj_cast_eps hTT fiber
    have hσπ : σ.left ≫ fiber.π.left = eqToHom atlasT.2.symm := by
      have h := congrArg (· ≫ eqToHom atlasT.2.symm) h1p
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        Category.id_comp] at h
      exact h
    have hσπOver : σ ≫ fiber.π = eqToHom hTT.symm := by
      apply Over.OverMorphism.ext
      simpa using hσπ
    have h2 : σ ≫ fiber.eps = x := Over.OverMorphism.ext h2p
    let σ' : T ⟶ trivial.E := σ ≫ eqToHom hE.symm
    have h1 : σ' ≫ trivial.π = 𝟙 T := by
      calc σ' ≫ trivial.π = σ ≫ (eqToHom hE.symm ≫ eqToHom hE) ≫ fiber.π ≫ eqToHom hTT := by
            rw [hπtriv]
            show (σ ≫ eqToHom hE.symm) ≫ (eqToHom hE ≫ fiber.π ≫ eqToHom hTT) = _
            simp only [Category.assoc]
        _ = σ ≫ fiber.π ≫ eqToHom hTT := by simp [eqToHom_trans]
        _ = 𝟙 T := by
            rw [← Category.assoc, hσπOver]
            simp [eqToHom_trans]
    have h2' : σ' ≫ trivial.eps = x := by
      calc σ' ≫ trivial.eps = σ ≫ (eqToHom hE.symm ≫ eqToHom hE) ≫ fiber.eps := by
            rw [hεtriv]
            show (σ ≫ eqToHom hE.symm) ≫ (eqToHom hE ≫ fiber.eps) = _
            simp only [Category.assoc]
        _ = σ ≫ fiber.eps := by simp [eqToHom_trans]
        _ = x := h2
    letI : ModObj ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X trivial.E := trivial.act
    haveI := trivial.isTorsor
    haveI : IsModHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X trivial.eps := trivial.isEquivariant
    letI : ModObj ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X (((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X ⊗ T) := TauCeti.freeModObj ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X T
    haveI : IsModHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X (fppfTorsorSectionTrivializationIso (G := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X) trivial.π σ' h1).hom :=
      fppfTorsorSectionTrivializationIso_isModHom (G := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X) trivial.π σ' h1
    let i := fppfTorsorSectionTrivializationIso (G := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X) trivial.π σ' h1
    have hm : (α_ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X T).inv ≫ (μ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X] ▷ T) ≫ i.hom = (((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X ◁ i.hom) ≫ γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X, trivial.E] := by
      have h : γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X, ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X ⊗ T] ≫ i.hom = (((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X ◁ i.hom) ≫ γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X, trivial.E] := IsModHom.smul_hom
      rw [TauCeti.freeMod_smul] at h
      simpa only [Category.assoc] using h
    refine ⟨trivial, i.symm, ?_, ?_, ?_, ?_⟩
    · rw [Iso.symm_hom, Iso.eq_inv_comp]
      exact fppfTorsorSectionTrivializationIso_hom_over (G := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X) trivial.π σ' h1
    · have key : (((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X ◁ i.inv) ≫ (α_ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X T).inv ≫ (μ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X] ▷ T) ≫ i.hom =
          γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X, trivial.E] := by
        rw [hm, ← MonoidalCategory.whiskerLeft_comp_assoc, i.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
      rw [Iso.symm_hom, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
        Iso.comp_inv_eq]
      simp only [Category.assoc]
      exact key.symm
    · have hi : i.hom = (((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X ◁ σ') ≫ γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X, trivial.E] :=
        fppfTorsorSectionTrivializationIso_hom (G := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X) trivial.π σ' h1
      have hε : γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X, trivial.E] ≫ trivial.eps = (((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X ◁ trivial.eps) ≫ γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X, ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X] :=
        IsModHom.smul_hom
      rw [Iso.symm_hom, Iso.eq_inv_comp, MonoidalCategory.id_tensorHom, hi, Category.assoc, hε,
        ← MonoidalCategory.whiskerLeft_comp_assoc, h2']

    · refine ⟨eqToIso ?_⟩
      show atlasT = SliceExtension.mk T.hom trivial
      apply Subtype.ext
      show (⟨atlasT.1.base, atlasT.1.fiber⟩ :
          (quotientSlice ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X
            ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X).CoGrothendieck) = ⟨T, trivial⟩
      congr
      exact (heq_cast_index (β := fun X : Over U =>
        ↥((quotientSlice ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X
          ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X).obj ⟨op X⟩)) hTT fiber).symm

end HodgeAtoms.Stack.CotangentLocal
