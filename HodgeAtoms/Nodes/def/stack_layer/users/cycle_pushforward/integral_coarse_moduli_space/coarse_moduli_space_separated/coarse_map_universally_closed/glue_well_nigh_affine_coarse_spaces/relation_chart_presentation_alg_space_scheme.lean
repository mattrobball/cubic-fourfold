module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_separated
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiFiniteSeparatedRepresentable
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleMorphisms
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedTfae
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleCharts
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartFppfDescent
import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.AffineClosedSubspaceExtension
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A separated étale algebraic space over a scheme is representable by a scheme, étale and
separated over the base (Stacks Project, Tag 03XX). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_presentation_alg_space_scheme"]
theorem glue_wellNighAffine_coarseSpaces_relationChartPresentation_algSpaceScheme
    (V : Scheme.{u}) (F : SchemePresheaf.{u}) (hF : IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj V)
    (hq_et : HoldsViaSome @Etale q) (hq_sep : IsSeparatedHom q) :
    ∃ (S : Scheme.{u}) (e : yoneda.obj S ≅ F) (q' : S ⟶ V),
      e.hom ≫ q = yoneda.map q' ∧ Etale q' ∧ IsSeparated q' := by
  classical
  obtain ⟨π, hπet'⟩ : ∃ π : EtalePresentation F,
      Etale (yoneda.preimage (π.a ≫ q)) := hq_et
  have hpre : yoneda.preimage (π.a ≫ q) = yonedaEquiv (π.a ≫ q) := by
    rw [← yonedaEquiv_yoneda_map (yoneda.preimage (π.a ≫ q)), Functor.map_preimage]
  have hEt : Etale (yonedaEquiv (π.a ≫ q)) := hpre ▸ hπet'
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing
    ({V, π.U} : Set Scheme.{u})
  have hV : B.Contains V := hB V (by simp)
  have hπU : B.Contains π.U := hB π.U (by simp)
  have hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B V hV
      (StacksBridge.spaceRestriction B V hV F q).toFunctor :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B V hV F hF q π hπU
  have hT : Stacks.AlgebraicGeometry.IsAlgebraicSpace B V hV
      (yoneda.obj (Over.mk (𝟙 (B.obj hV)))) :=
    Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B V hV _
  have hTrep : (yoneda.obj (Over.mk (𝟙 (B.obj hV)))).IsRepresentable := inferInstance
  have hTerm : Limits.IsTerminal (yoneda.obj (Over.mk (𝟙 (B.obj hV)) : Stacks.AlgebraicGeometry.BigFppfOver B V hV)) :=
    (Over.mkIdTerminal (X := B.obj hV)).isTerminalObj yoneda _
  obtain ⟨Vc, x, e, he, key⟩ :=
    StacksBridge.exists_chart_spaceRestriction B V hV F q π hπU
  let α : Vc ⟶ Over.mk (𝟙 (B.obj hV)) := Over.homMk Vc.hom (by simp)
  have hαEt : Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B V hV).map α) := by
    show Etale (B.inclusion.map Vc.hom)
    rw [← he]
    have := hEt
    infer_instance
  have hfEt : Stacks.AlgebraicGeometry.Space.IsEtale B V hV
      (Stacks.AlgebraicGeometry.Space.toYonedaId B V hV (StacksBridge.spaceRestriction B V hV F q).toFunctor) := by
    refine (Stacks.AlgebraicGeometry.Space.isEtale_iff_exists_etale_chart_square B V hV hG hT _).2
      ⟨Vc, Over.mk (𝟙 (B.obj hV)), yonedaEquiv.symm x, yoneda.map (𝟙 _), α, ?_, ?_, ?_, ?_,
        hαEt⟩
    · exact hTerm.hom_ext _ _
    · exact key _ π.isEtaleAtlas.surjective
    · exact key _ π.isEtaleAtlas.etale
    · exact Stacks.AlgebraicGeometry.Space.presheaf_yoneda_map_id_etale B V hV _
  have hfLQF : Stacks.AlgebraicGeometry.Space.IsLocallyQuasiFinite B V hV
      (Stacks.AlgebraicGeometry.Space.toYonedaId B V hV (StacksBridge.spaceRestriction B V hV F q).toFunctor) :=
    Stacks.AlgebraicGeometry.Space.isLocallyQuasiFinite_of_isEtale' B V hV hfEt
  have hsepAlg : Stacks.AlgebraicGeometry.Space.IsSeparated B V hV
      (Stacks.AlgebraicGeometry.algebraicSpaceMap B V hV (Over.mk (𝟙 (B.obj hV)))
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B (Over.mk (𝟙 (B.obj hV))).left.obj V
          (Over.mk (𝟙 (B.obj hV))).left.property hV
          (Over.mk (𝟙 (B.obj hV))).hom).obj ⟨_, hG⟩)).hom :=
    (StacksBridge.isSeparatedHom_iff_isSeparated_spaceRestriction B V hV
      (Over.mk (𝟙 (B.obj hV))) F hF q π hπU hG).1 hq_sep
  have hsep : Stacks.AlgebraicGeometry.Space.IsSeparated B V hV
      (Stacks.AlgebraicGeometry.Space.toYonedaId B V hV (StacksBridge.spaceRestriction B V hV F q).toFunctor) := by
    have heq := Stacks.AlgebraicGeometry.Space.relocalizeToYoneda_eq B (Over.mk (𝟙 (B.obj hV))).left.obj V
      (Over.mk (𝟙 (B.obj hV))).left.property hV (Over.mk (𝟙 (B.obj hV))).hom ⟨_, hG⟩
    have hcomp := (Stacks.AlgebraicGeometry.Space.isSeparated_isIso_comp_iff B V hV
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso B (Over.mk (𝟙 (B.obj hV))).left.obj V
        (Over.mk (𝟙 (B.obj hV))).left.property hV
        (Over.mk (𝟙 (B.obj hV))).hom).inv.app ⟨_, hG⟩)
      (((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B (Over.mk (𝟙 (B.obj hV))).left.obj V
        (Over.mk (𝟙 (B.obj hV))).left.property hV
        (Over.mk (𝟙 (B.obj hV))).hom).obj ⟨_, hG⟩).obj.hom)).symm
    rw [heq] at hcomp
    exact (hcomp.trans (Stacks.AlgebraicGeometry.Space.isSeparated_relocalizeToYoneda_iff B
      (Over.mk (𝟙 (B.obj hV))).left.obj V (Over.mk (𝟙 (B.obj hV))).left.property hV
      (Over.mk (𝟙 (B.obj hV))).hom _ hG)).1 hsepAlg
  have hrepG : (StacksBridge.spaceRestriction B V hV F q).toFunctor.IsRepresentable :=
    Stacks.AlgebraicGeometry.Space.isRepresentable_of_locallyQuasiFinite_separated B V hV _ _ hG hT
      (Stacks.AlgebraicGeometry.Space.toYonedaId B V hV (StacksBridge.spaceRestriction B V hV F q).toFunctor)
      hTrep hfLQF hsep
  obtain ⟨SB, ⟨hSB⟩⟩ := hrepG.has_representation
  obtain ⟨eB⟩ : Nonempty (yoneda.obj SB ≅
      (StacksBridge.spaceRestriction B V hV F q).toFunctor) := ⟨hSB.toIso⟩
  have hrS : ∃ e : (StacksBridge.spaceRestriction B V hV (yoneda.obj SB.left.obj)
        (yoneda.map (B.inclusion.map SB.hom))).toFunctor ≅ yoneda.obj SB,
      ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B V hV)ᵒᵖ) (f : X.unop ⟶ SB),
        (e.inv.app X f).1 = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B V hV).map f := by
    let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B V hV
    let hmor : ∀ (X : Stacks.AlgebraicGeometry.BigFppfOver B V hV)
        (x : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B V hV).obj X ⟶ SB.left.obj),
        x ≫ B.inclusion.map SB.hom = B.inclusion.map X.hom → (X ⟶ SB) :=
      fun X x hx => Over.homMk (ObjectProperty.homMk x) (by
        apply B.inclusion.map_injective
        rw [Functor.map_comp]
        exact hx)
    have hmor_map : ∀ (X : Stacks.AlgebraicGeometry.BigFppfOver B V hV)
        (x : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B V hV).obj X ⟶ SB.left.obj)
        (hx : x ≫ B.inclusion.map SB.hom = B.inclusion.map X.hom),
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B V hV).map (hmor X x hx) = x := by
      intro X x hx
      show B.inclusion.map (hmor X x hx).left = x
      have hleft : (hmor X x hx).left = ObjectProperty.homMk x := rfl
      rw [hleft]
      simp
    refine ⟨NatIso.ofComponents (fun X => {
      hom := ↾fun x => hmor X.unop x.1 (by exact
        (StacksBridge.mem_spaceRestriction_iff B V hV (yoneda.obj SB.left.obj)
          (yoneda.map (B.inclusion.map SB.hom)) X x.1).1 x.2)
      inv := ↾fun f => ⟨ι.map f, (StacksBridge.mem_spaceRestriction_iff B V hV _ _ X _).2 (by
        show (yoneda.map (B.inclusion.map SB.hom)).app _ (ι.map f) =
          B.inclusion.map X.unop.hom
        change ι.map f ≫ B.inclusion.map SB.hom = B.inclusion.map X.unop.hom
        have hmap : (ι.map f : ι.obj X.unop ⟶ SB.left.obj) = B.inclusion.map f.left := rfl
        rw [hmap, ← B.inclusion.map_comp, Over.w f])⟩
      hom_inv_id := by
        ext x
        apply Subtype.ext
        exact hmor_map X.unop x.1 (by exact
          (StacksBridge.mem_spaceRestriction_iff B V hV (yoneda.obj SB.left.obj)
            (yoneda.map (B.inclusion.map SB.hom)) X x.1).1 x.2)
      inv_hom_id := by
        ext f
        apply ι.map_injective
        have hfmem : ι.map f ≫ B.inclusion.map SB.hom = B.inclusion.map X.unop.hom := by
          have hmap : (ι.map f : ι.obj X.unop ⟶ SB.left.obj) = B.inclusion.map f.left := rfl
          rw [hmap, ← B.inclusion.map_comp, Over.w f]
        exact hmor_map X.unop (ι.map f) hfmem }) ?_, ?_⟩
    · intro X Y f
      ext x
      apply ι.map_injective
      set a := (StacksBridge.spaceRestriction B V hV (yoneda.obj SB.left.obj)
        (yoneda.map (B.inclusion.map SB.hom))).toFunctor.map f x with ha
      show ι.map (hmor Y.unop a.1 (by exact (StacksBridge.mem_spaceRestriction_iff B V hV
          (yoneda.obj SB.left.obj) (yoneda.map (B.inclusion.map SB.hom)) Y a.1).1 a.2)) =
        ι.map (f.unop ≫ hmor X.unop x.1 (by exact
          (StacksBridge.mem_spaceRestriction_iff B V hV (yoneda.obj SB.left.obj)
            (yoneda.map (B.inclusion.map SB.hom)) X x.1).1 x.2))
      rw [hmor_map Y.unop a.1 (by exact (StacksBridge.mem_spaceRestriction_iff B V hV
          (yoneda.obj SB.left.obj) (yoneda.map (B.inclusion.map SB.hom)) Y a.1).1 a.2),
        Functor.map_comp,
        hmor_map X.unop x.1 (by exact (StacksBridge.mem_spaceRestriction_iff B V hV
          (yoneda.obj SB.left.obj) (yoneda.map (B.inclusion.map SB.hom)) X x.1).1 x.2)]
      rfl
    · intro X f
      rfl
  obtain ⟨rS, -⟩ := hrS
  have hatlasS : Spaces.EtaleAtlas (𝟙 (yoneda.obj SB.left.obj)) :=
    Spaces.EtaleAtlas.of_isIso _
  have hsheafS : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj SB.left.obj) :=
    (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  obtain ⟨fwd, ⟨hfwdq, hfwdagree⟩, -⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction
    B V hV hsheafS hF.isSheaf (yoneda.map (B.inclusion.map SB.hom)) q
    ⟨SB.left.obj, 𝟙 _, hatlasS⟩ SB.left.property (rS.hom ≫ eB.hom)
  obtain ⟨bwd, ⟨hbwdq, hbwdagree⟩, -⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction
    B V hV hF.isSheaf hsheafS q (yoneda.map (B.inclusion.map SB.hom)) π hπU
    (eB.inv ≫ rS.inv)
  have hcomp1 : fwd ≫ bwd = 𝟙 (yoneda.obj SB.left.obj) := by
    obtain ⟨f0, -, hf0uniq⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction
      B V hV hsheafS hsheafS (yoneda.map (B.inclusion.map SB.hom))
      (yoneda.map (B.inclusion.map SB.hom)) ⟨SB.left.obj, 𝟙 _, hatlasS⟩ SB.left.property
      (𝟙 ((StacksBridge.spaceRestriction B V hV (yoneda.obj SB.left.obj)
        (yoneda.map (B.inclusion.map SB.hom))).toFunctor))
    refine (hf0uniq _ ⟨?_, ?_⟩).trans (hf0uniq _ ⟨?_, ?_⟩).symm
    · rw [Category.assoc, hbwdq, hfwdq]
    · intro X x
      have h1 := hfwdagree X x
      have h2 := hbwdagree X ((rS.hom ≫ eB.hom).app X x)
      have hL : (eB.inv ≫ rS.inv).app X ((rS.hom ≫ eB.hom).app X x) = x := by simp
      rw [hL] at h2
      exact h2.trans (congrArg _ h1)
    · exact Category.id_comp _
    · intro X x
      rfl
  have hcomp2 : bwd ≫ fwd = 𝟙 F := by
    obtain ⟨f0, -, hf0uniq⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction
      B V hV hF.isSheaf hF.isSheaf q q π hπU
      (𝟙 ((StacksBridge.spaceRestriction B V hV F q).toFunctor))
    refine (hf0uniq _ ⟨?_, ?_⟩).trans (hf0uniq _ ⟨?_, ?_⟩).symm
    · rw [Category.assoc, hfwdq, hbwdq]
    · intro X x
      have h1 := hbwdagree X x
      have h2 := hfwdagree X ((eB.inv ≫ rS.inv).app X x)
      have hL : (rS.hom ≫ eB.hom).app X ((eB.inv ≫ rS.inv).app X x) = x := by simp
      rw [hL] at h2
      exact h2.trans (congrArg _ h1)
    · exact Category.id_comp _
    · intro X x
      rfl
  refine ⟨SB.left.obj, ⟨fwd, bwd, hcomp1, hcomp2⟩, B.inclusion.map SB.hom, hfwdq, ?_, ?_⟩
  · have hφeq : yoneda.map (Over.homMk SB.hom (by simp) :
        SB ⟶ Over.mk (𝟙 (B.obj hV))) =
        eB.hom ≫ Stacks.AlgebraicGeometry.Space.toYonedaId B V hV
          (StacksBridge.spaceRestriction B V hV F q).toFunctor :=
      hTerm.hom_ext _ _
    have hp0 : (MorphismProperty.inverseImage (@Etale.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B V hV)).presheaf eB.hom :=
      Stacks.AlgebraicGeometry.Space.inverseImage_presheaf_of_isIso B V hV (@Etale.{u}) (fun X => inferInstance) eB.hom
    have hcompEt := hfEt SB eB.hom hp0
    rw [← hφeq] at hcompEt
    exact (Stacks.AlgebraicGeometry.Space.presheaf_yoneda_map_etale_iff B V hV _).1 hcompEt
  · have hφeq : yoneda.map (Over.homMk SB.hom (by simp) :
        SB ⟶ Over.mk (𝟙 (B.obj hV))) =
        eB.hom ≫ Stacks.AlgebraicGeometry.Space.toYonedaId B V hV
          (StacksBridge.spaceRestriction B V hV F q).toFunctor :=
      hTerm.hom_ext _ _
    have hsepφ : Stacks.AlgebraicGeometry.Space.IsSeparated B V hV (yoneda.map (Over.homMk SB.hom (by simp) :
        SB ⟶ Over.mk (𝟙 (B.obj hV)))) := by
      rw [hφeq]
      exact (Stacks.AlgebraicGeometry.Space.isSeparated_isIso_comp_iff B V hV eB.hom _).2 hsep
    exact (Stacks.AlgebraicGeometry.Space.isSeparated_yoneda_map_iff B V hV _).1 hsepφ

end HodgeAtoms.Stack
