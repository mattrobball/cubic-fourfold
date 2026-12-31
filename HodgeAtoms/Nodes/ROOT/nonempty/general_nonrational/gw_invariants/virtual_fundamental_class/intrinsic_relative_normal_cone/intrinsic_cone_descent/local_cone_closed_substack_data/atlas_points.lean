module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas.elim.api
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.pullback_functor
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.slice
import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_trivialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.conormal_atlas_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.schemeStackObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

set_option autoImplicit false
set_option linter.style.haveILetI false
attribute [local instance] CategoryTheory.uliftCategory

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans
open MonoidalCategory
open scoped MonObj CartesianMonoidalCategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

namespace HodgeAtoms.Stack

variable {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
  {pX : StackInGroupoids.Hom X (schemeStack Base)} {model : CotangentNormalSheafCharts p pX}

/-- Atlas points in the local cone. -/
theorem RelativeConeLocalInclusions.exists_atlas_mem_iff (incl : RelativeConeLocalInclusions model)
    (c : RelativeConeEmbeddingChart p) :
    letI := c.isClosedImmersion
    let I : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, model.conormalQC c⟩
    let N : Over c.U := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op I)).X
    let C : Over c.U := Over.mk c.i.normalConeToBase
    ∃ iCone : C ⟶ N, AlgebraicGeometry.IsClosedImmersion iCone.left ∧
      (∀ (T : Over c.U) (z : T ⟶ C),
        let z' : T ⟶ (MorphismProperty.Over.forget _ _ c.U).obj c.i.normalConeOver := z
        relativeSpecSymmetricAlgebraPullbackHomEquiv I T (z ≫ iCone) =
          ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv
            (Scheme.Hom.conormal c.i).obj (𝟙_ T.left.Modules)).symm
              (relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T
                (z' ≫ (MorphismProperty.Over.forget _ _ c.U).map c.i.normalConeToNormalSheafOver))) ∧
      ∀ (T : Scheme.{0}) (t : T ⟶ N.left),
        (saturatedImage (incl.j c).φ).prop ⟨op T⟩
            (((model.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
              (((model.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))) ↔
          ∃ z : T ⟶ C.left, z ≫ iCone.left = t := by
  letI := c.isClosedImmersion
  dsimp only
  let I : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, model.conormalQC c⟩
  let N : Over c.U := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op I)).X
  let C : Over c.U := Over.mk c.i.normalConeToBase
  have hdata := (chartClosedImmersionData_iff model c (incl.chartQ c) (incl.Q c)
    (incl.eQ c) (incl.inclusion c)).mp (incl.chartClosedImmersion c)
  dsimp only at hdata
  rcases hdata with
    ⟨hA, hB, hQ, eG, iCone, hbaseQ, hbaseG, hmapQ, hmapG, hClosed, hEquivClause,
      ⟨incIso, hincLift⟩, hιClosed, aC, hAtlas, hChart, square, cart, top, left, hpasting⟩
  have hEquivApp : ∀ Xloc : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ((model.equivalence c).hom.app Xloc).toFunctor.IsEquivalence := by
    intro Xloc
    let e := model.equivalence c
    have hη : (𝟭 ((model.quotient c).X.toSchPseudofunctor.obj Xloc)) ≅
        ((e.hom.app Xloc).toFunctor ⋙ (e.inv.app Xloc).toFunctor) :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e.unit Xloc)
    have hε : ((e.inv.app Xloc).toFunctor ⋙ (e.hom.app Xloc).toFunctor) ≅
        (𝟭 ((twoFibreProductStack model.projection c.toSource).toSchPseudofunctor.obj Xloc)) :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e.counit Xloc)
    exact Functor.IsEquivalence.mk' (e.inv.app Xloc).toFunctor hη hε
  have smap_app (T : Scheme.{0}) (z : T ⟶ C.left) :
      ((schemeStackMap iCone.left).app ⟨op T⟩).toFunctor.obj
          (ULift.up (Discrete.mk z)) =
        ULift.up (Discrete.mk (z ≫ iCone.left)) := by
    rw [HodgeAtoms.schemeStackMap_def]
    refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj N.left) (op T)).injective ?_
    rfl
  refine ⟨iCone, hClosed, ?_, ?_⟩
  · intro T z
    exact hEquivClause T z
  · intro T t
    let Xloc : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op T⟩
    let t_obj : (schemeStack N.left).toSchPseudofunctor.obj Xloc :=
      ULift.up (Discrete.mk t)
    let yQ : (model.quotient c).X.toSchPseudofunctor.obj Xloc :=
      ((model.atlas c).app Xloc).toFunctor.obj t_obj
    have hj : (incl.j c).φ = incl.inclusion c ≫ (model.equivalence c).hom := by
      calc
        (incl.j c).φ = (incl.equivariantInclusion c).φ ≫ (model.equivariant c).φ :=
          incl.jMap c
        _ = incl.inclusion c ≫ (model.equivariant c).φ := by
          rw [incl.equivariantInclusionMap c]
        _ = incl.inclusion c ≫ (model.equivalence c).hom := by
          rw [model.equivariantEquivalence c]
    have hsat_iff :
        (saturatedImage ((incl.inclusion c) ≫ (model.equivalence c).hom)).prop Xloc
            (((model.equivalence c).hom.app Xloc).toFunctor.obj yQ) ↔
          (saturatedImage (incl.inclusion c)).prop Xloc yQ := by
      rw [saturatedImage_prop_iff, saturatedImage_prop_iff]
      constructor
      · rintro ⟨a, ⟨eiso⟩⟩
        haveI : ((model.equivalence c).hom.app Xloc).toFunctor.IsEquivalence :=
          hEquivApp Xloc
        have hFF : ((model.equivalence c).hom.app Xloc).toFunctor.FullyFaithful :=
          Functor.FullyFaithful.ofFullyFaithful _
        change ((model.equivalence c).hom.app Xloc).toFunctor.obj
            (((incl.inclusion c).app Xloc).toFunctor.obj a) ≅
          ((model.equivalence c).hom.app Xloc).toFunctor.obj yQ at eiso
        exact ⟨a, ⟨hFF.preimageIso eiso⟩⟩
      · rintro ⟨a, ⟨eiso⟩⟩
        refine ⟨a, ⟨?_⟩⟩
        change ((model.equivalence c).hom.app Xloc).toFunctor.obj
            (((incl.inclusion c).app Xloc).toFunctor.obj a) ≅
          ((model.equivalence c).hom.app Xloc).toFunctor.obj yQ
        exact ((model.equivalence c).hom.app Xloc).toFunctor.mapIso eiso
    have hgoal1 : (saturatedImage (incl.inclusion c)).prop Xloc yQ ↔
        (saturatedImage (incl.j c).φ).prop Xloc
          (((model.equivariant c).φ.app Xloc).toFunctor.obj yQ) := by
      rw [hj, model.equivariantEquivalence c]
      exact hsat_iff.symm
    rw [← hgoal1]
    rw [saturatedImage_prop_iff]
    constructor
    · intro hS
      rw [Functor.essImage] at hS
      rcases hS with ⟨x, ⟨iso_x⟩⟩
      let aN := model.atlas c
      let iota := incl.inclusion c
      let x_two : (TauCeti.Stack.twoFiberProduct.{1, 0} aN iota).obj Xloc :=
        ⟨t_obj, x, iso_x.symm⟩
      let y_inv : (schemeStack C.left).toSchPseudofunctor.obj Xloc :=
        (cart.inv.app Xloc).toFunctor.obj x_two
      let z : T ⟶ C.left := y_inv.down.as
      have hyinv : y_inv =
          (ULift.up (Discrete.mk z) : (schemeStack C.left).toSchPseudofunctor.obj Xloc) := rfl
      let fstT := TauCeti.Stack.twoFiberProduct.fst.{1, 0} aN iota
      have hec : ((cart.inv ≫ cart.hom).app Xloc).toFunctor.obj x_two ≅ x_two :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cart.counit Xloc)).app x_two
      change (cart.hom.app Xloc).toFunctor.obj y_inv ≅ x_two at hec
      have hfstIso :
          (fstT.app Xloc).toFunctor.obj ((cart.hom.app Xloc).toFunctor.obj y_inv) ≅
            (fstT.app Xloc).toFunctor.obj x_two :=
        (fstT.app Xloc).toFunctor.mapIso hec
      have hfstx : (fstT.app Xloc).toFunctor.obj x_two = t_obj := rfl
      have htopIso :
          ((cart.hom ≫ fstT).app Xloc).toFunctor.obj y_inv ≅
            ((schemeStackMap iCone.left).app Xloc).toFunctor.obj y_inv :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp top Xloc)).app y_inv
      change (fstT.app Xloc).toFunctor.obj
          ((cart.hom.app Xloc).toFunctor.obj y_inv) ≅
        ((schemeStackMap iCone.left).app Xloc).toFunctor.obj y_inv at htopIso
      have htopiso : ((schemeStackMap iCone.left).app Xloc).toFunctor.obj y_inv ≅ t_obj := by
        refine htopIso.symm ≪≫ ?_
        rw [hfstx] at hfstIso
        exact hfstIso
      have hObjEq : HodgeAtoms.Stack.schemeStackObj (W := N.left) (V := Xloc)
            (((schemeStackMap iCone.left).app Xloc).toFunctor.obj y_inv) =
          HodgeAtoms.Stack.schemeStackObj (W := N.left) (V := Xloc) t_obj := by
        haveI : IsDiscrete ((schemeStack N.left).toSchPseudofunctor.obj Xloc) := by
          dsimp only [HodgeAtoms.Stack.schemeStack]
          exact TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ Xloc
        exact congrArg (HodgeAtoms.Stack.schemeStackObj (W := N.left) (V := Xloc))
          (IsDiscrete.eq_of_hom htopiso.hom)
      rw [hyinv, smap_app T z] at hObjEq
      change z ≫ iCone.left = t at hObjEq
      exact ⟨z, hObjEq⟩
    · rintro ⟨z, hz⟩
      let y0 : (schemeStack C.left).toSchPseudofunctor.obj Xloc :=
        ULift.up (Discrete.mk z)
      have htop0 : ((schemeStackMap iCone.left).app Xloc).toFunctor.obj y0 = t_obj := by
        change ((schemeStackMap iCone.left).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk z)) = ULift.up (Discrete.mk t)
        rw [smap_app T z, hz]
      let xsol : (incl.Q c).X.toSchPseudofunctor.obj Xloc :=
        ((aC.app Xloc).toFunctor.obj y0)
      have hsq := (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp square Xloc)).app y0
      have hsq' : yQ ≅ ((incl.inclusion c).app Xloc).toFunctor.obj xsol := by
        simpa only [yQ, xsol, htop0, Pseudofunctor.StrongTrans.comp_app,
          Cat.Hom.comp_toFunctor, Functor.comp_obj] using hsq
      exact ⟨xsol, ⟨hsq'.symm⟩⟩

/-- Every point of the chart comes locally from the atlas. -/
theorem CotangentNormalSheafCharts.exists_atlas_lift (model : CotangentNormalSheafCharts p pX)
    (c : RelativeConeEmbeddingChart p) (T : Scheme.{0})
    (r : (twoFibreProductStack model.projection c.toSource).toSchPseudofunctor.obj ⟨op T⟩) :
    let I : QuasicoherentSheaf c.U :=
      ⟨(@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj,
        model.conormalQC c⟩
    ∃ R ∈ Scheme.fppfTopology T, ∀ ⦃T' : Scheme.{0}⦄ (f : T' ⟶ T), R f →
      ∃ t : T' ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op I)).X.left,
        Nonempty (((model.equivariant c).φ.app ⟨op T'⟩).toFunctor.obj
            (((model.atlas c).app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk t))) ≅
          ((twoFibreProductStack model.projection c.toSource).toSchPseudofunctor.map
            f.op.toLoc).toFunctor.obj r) := by
  dsimp only
  let I : QuasicoherentSheaf c.U :=
    ⟨(@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj,
      model.conormalQC c⟩
  change ∃ R ∈ Scheme.fppfTopology T, ∀ ⦃T' : Scheme.{0}⦄ (f : T' ⟶ T), R f →
    ∃ t : T' ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op I)).X.left,
      Nonempty (((model.equivariant c).φ.app ⟨op T'⟩).toFunctor.obj
          (((model.atlas c).app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk t))) ≅
        ((twoFibreProductStack model.projection c.toSource).toSchPseudofunctor.map
          f.op.toLoc).toFunctor.obj r)
  let V := model.cotangent c
  let d : I ⟶ V := ⟨model.differential c⟩
  let G : Over c.U := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op V)).X
  let ConeObj : Over c.U := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op I)).X
  letI : GrpObj G := conormalTranslationGrpObjAdapter V
  letI : ModObj G ConeObj := conormalTranslationAction d
  letI : IsAffineHom G.hom :=
    ((relativeSpec c.U).obj (op ((symmetricAlgebra c.U).obj V))).prop
  have hatlas : isConormalQuotientAtlas d (model.quotient c) (model.atlas c) :=
    model.atlasModel c
  obtain ⟨φ, hφ⟩ := isConormalQuotientAtlas_exists d (model.quotient c)
    (model.atlas c) hatlas
  let Xloc : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op T⟩
  let eEq := model.equivalence c
  let y : (model.quotient c).X.toSchPseudofunctor.obj Xloc :=
    (eEq.inv.app Xloc).toFunctor.obj r
  have hy : Nonempty (((model.equivariant c).φ.app Xloc).toFunctor.obj y ≅ r) := by
    refine ⟨?_⟩
    have hc' : (eEq.hom.app Xloc).toFunctor.obj y ≅ r := by
      have hc := (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp eEq.counit Xloc)).app r
      change (eEq.hom.app Xloc).toFunctor.obj
          ((eEq.inv.app Xloc).toFunctor.obj r) ≅ r at hc
      exact hc
    simpa only [model.equivariantEquivalence c] using hc'
  obtain ⟨hyIso⟩ := hy
  let w0 : (conormalTranslationQuotient d).X.toSchPseudofunctor.obj Xloc :=
    (φ.left.app Xloc).toFunctor.obj y
  let w : (sliceExtension (quotientSlice G ConeObj)).obj Xloc := w0
  let g : T ⟶ c.U := SliceExtension.g w
  let z : QuotientStackObj G ConeObj (Over.mk g) :=
    (SliceExtension.base_eq w).symm ▸ w.1.fiber
  have hw : SliceExtension.mk (F := quotientSlice G ConeObj) g z = w :=
    SliceExtension.mk_eta w
  let p : z.E.left ⟶ T := z.π.left
  haveI : Flat p := z.isTorsor.isFlat
  haveI : Surjective p := z.isTorsor.isSurjective
  haveI : LocallyOfFinitePresentation p := z.isTorsor.locallyOfFinitePresentation
  have hRmem : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology T :=
    CategoryTheory.Precoverage.generate_mem_toGrothendieck
      (AlgebraicGeometry.Scheme.Hom.singleton_mem_fppfPrecoverage (X := z.E.left) (Y := T) p)
  refine ⟨Sieve.generate (Presieve.singleton p), hRmem, ?_⟩
  intro T' f hf
  have hf' := hf
  rw [Sieve.generate_apply] at hf'
  rcases hf' with ⟨Y, h, g', hg', hcomp⟩
  cases hg'
  let tOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
  let s : Over.mk (f ≫ g) ⟶ z.E :=
    Over.homMk h (by
      have hzE : p ≫ g = z.E.hom := by
        simpa [p] using Over.w z.π
      calc h ≫ z.E.hom = h ≫ (p ≫ g) := by rw [hzE]
        _ = (h ≫ p) ≫ g := by rw [Category.assoc]
        _ = f ≫ g := by rw [hcomp])
  have hsπ : s ≫ z.π = tOver := by
    apply Over.OverMorphism.ext
    change h ≫ p = f
    exact hcomp
  let q₁ : QuotientStackObj G ConeObj (Over.mk (f ≫ g)) :=
    QuotientStack.pullbackObj tOver z
  let s' : Over.mk (f ≫ g) ⟶ q₁.E :=
    pullback.lift s (𝟙 (Over.mk (f ≫ g))) (by rw [Category.id_comp]; exact hsπ)
  have hs'π : s' ≫ q₁.π = 𝟙 (Over.mk (f ≫ g)) := by
    change pullback.lift s (𝟙 (Over.mk (f ≫ g))) _ ≫ pullback.snd z.π tOver = 𝟙 _
    exact pullback.lift_snd _ _ _
  have hs'ε : s' ≫ q₁.eps = s ≫ z.eps := by
    change pullback.lift s (𝟙 (Over.mk (f ≫ g))) _
        ≫ (pullback.fst z.π tOver ≫ z.eps) = s ≫ z.eps
    rw [← Category.assoc, pullback.lift_fst]
  let x : Over.mk (f ≫ g) ⟶ ConeObj := s ≫ z.eps
  obtain ⟨trivial, e₂, hπ₂, hγ₂, hε₂, ⟨itriv⟩⟩ :=
    hφ.trivialTorsor (Over.mk (f ≫ g)) x
  letI : ModObj G q₁.E := q₁.act
  letI : ModObj G (G ⊗ Over.mk (f ≫ g)) := TauCeti.freeModObj G (Over.mk (f ≫ g))
  haveI : IsFppfGTorsor q₁.π := q₁.isTorsor
  let iso1 : G ⊗ Over.mk (f ≫ g) ≅ q₁.E :=
    fppfTorsorSectionTrivializationIso (G := G) q₁.π s' hs'π
  let e₁ : q₁.E ≅ G ⊗ Over.mk (f ≫ g) := iso1.symm
  have hm : IsModHom G iso1.hom :=
    fppfTorsorSectionTrivializationIso_isModHom (G := G) q₁.π s' hs'π
  have hπ₁ : q₁.π = e₁.hom ≫
      CartesianMonoidalCategory.snd G (Over.mk (f ≫ g)) := by
    rw [show e₁.hom = iso1.inv from rfl, Iso.eq_inv_comp]
    exact fppfTorsorSectionTrivializationIso_hom_over (G := G) q₁.π s' hs'π
  have hm' : (α_ G G (Over.mk (f ≫ g))).inv ≫
      (μ[G] ▷ Over.mk (f ≫ g)) ≫ iso1.hom =
      (G ◁ iso1.hom) ≫ γ[G, q₁.E] := by
    have h := hm.smul_hom
    rw [TauCeti.freeMod_smul] at h
    simpa only [MonoidalCategory.selfLeftAction_actionObj,
      MonoidalCategory.selfLeftAction_actionHomRight, Category.assoc] using h
  have hγ₁ : γ[G, q₁.E] ≫ e₁.hom =
      MonoidalCategory.tensorHom (𝟙 G) e₁.hom ≫
        (α_ G G (Over.mk (f ≫ g))).inv ≫
          MonoidalCategory.tensorHom μ[G] (𝟙 (Over.mk (f ≫ g))) := by
    have key : (G ◁ iso1.inv) ≫ (α_ G G (Over.mk (f ≫ g))).inv ≫
        (μ[G] ▷ Over.mk (f ≫ g)) ≫ iso1.hom = γ[G, q₁.E] := by
      rw [hm', ← MonoidalCategory.whiskerLeft_comp_assoc, iso1.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [show e₁.hom = iso1.inv from rfl, MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_id, Iso.comp_inv_eq]
    simp only [Category.assoc]
    exact key.symm
  have hmε : IsModHom G q₁.eps := q₁.isEquivariant
  have hε₁ : q₁.eps = e₁.hom ≫
      MonoidalCategory.tensorHom (𝟙 G) x ≫ γ[G, ConeObj] := by
    have hi : iso1.hom = (G ◁ s') ≫ γ[G, q₁.E] :=
      fppfTorsorSectionTrivializationIso_hom (G := G) q₁.π s' hs'π
    have hε : γ[G, q₁.E] ≫ q₁.eps = (G ◁ q₁.eps) ≫ γ[G, ConeObj] := hmε.smul_hom
    rw [show e₁.hom = iso1.inv from rfl, Iso.eq_inv_comp, MonoidalCategory.id_tensorHom,
      hi, Category.assoc, hε, ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [show s' ≫ q₁.eps = x from hs'ε]
  have i_z : SliceExtension.mk (F := quotientSlice G ConeObj) (Over.mk (f ≫ g)).hom q₁ ≅
      SliceExtension.mk (F := quotientSlice G ConeObj) (Over.mk (f ≫ g)).hom trivial :=
    quotientStack_sliceExtension_mk_iso_of_trivializations (G := G) (C := ConeObj)
      (Over.mk (f ≫ g)) x q₁ trivial e₁ e₂ hπ₁ hπ₂ hγ₁ hγ₂ hε₁ hε₂
  let t_final : T' ⟶ ConeObj.left := x.left
  let X1 : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op T'⟩
  let aNt : (model.quotient c).X.toSchPseudofunctor.obj X1 :=
    ((model.atlas c).app X1).toFunctor.obj (ULift.up (Discrete.mk t_final))
  let yT' : (model.quotient c).X.toSchPseudofunctor.obj X1 :=
    ((model.quotient c).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y
  have i_atlas : (φ.left.app X1).toFunctor.obj aNt ≅
      SliceExtension.mk (F := quotientSlice G ConeObj) (Over.mk (f ≫ g)).hom trivial := by
    exact itriv
  have hmapw : SliceExtension.mk (F := quotientSlice G ConeObj) (Over.mk (f ≫ g)).hom q₁ =
      ((conormalTranslationQuotient d).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w := by
    rw [← hw]
    change SliceExtension.mk (F := quotientSlice G ConeObj) (Over.mk (f ≫ g)).hom q₁ =
      ((sliceExtension (quotientSlice G ConeObj)).map f.op.toLoc).toFunctor.obj
        (SliceExtension.mk (F := quotientSlice G ConeObj) g z)
    rw [sliceExtension_map_obj]
    exact pullObj_mk (F := quotientSlice G ConeObj) tOver z
  have i_nat : (φ.left.app X1).toFunctor.obj yT' ≅
      SliceExtension.mk (F := quotientSlice G ConeObj) (Over.mk (f ≫ g)).hom q₁ := by
    have hnat := Pseudofunctor.StrongTrans.naturalityObjIso φ.left f.op.toLoc y
    exact hnat ≪≫ (eqToIso hmapw).symm
  have isoφ : (φ.left.app X1).toFunctor.obj aNt ≅
      (φ.left.app X1).toFunctor.obj yT' :=
    i_atlas ≪≫ i_z.symm ≪≫ i_nat.symm
  haveI hφT' : (φ.left.app X1).toFunctor.IsEquivalence := by
    have hfw := (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff
      φ.left).mp hφ.fiberwiseEquiv T'
    simpa [X1] using hfw
  let hFF : (φ.left.app X1).toFunctor.FullyFaithful :=
    Functor.FullyFaithful.ofFullyFaithful (φ.left.app X1).toFunctor
  have isoQ : aNt ≅ yT' := hFF.preimageIso isoφ
  let e := (model.equivariant c).φ
  let target := (twoFibreProductStack model.projection c.toSource).toSchPseudofunctor
  have iso_eQ : (e.app X1).toFunctor.obj aNt ≅ (e.app X1).toFunctor.obj yT' :=
    (e.app X1).toFunctor.mapIso isoQ
  have iso_nat_e : (e.app X1).toFunctor.obj yT' ≅
      (target.map f.op.toLoc).toFunctor.obj ((e.app Xloc).toFunctor.obj y) :=
    Pseudofunctor.StrongTrans.naturalityObjIso e f.op.toLoc y
  have iso_r : (target.map f.op.toLoc).toFunctor.obj ((e.app Xloc).toFunctor.obj y) ≅
      (target.map f.op.toLoc).toFunctor.obj r :=
    (target.map f.op.toLoc).toFunctor.mapIso hyIso
  refine ⟨t_final, ⟨?_⟩⟩
  simpa only [e, target, aNt, yT', X1, t_final] using iso_eQ ≪≫ iso_nat_e ≪≫ iso_r

end HodgeAtoms.Stack
