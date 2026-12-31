module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.family_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.first_projection_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pol_hilbert_polynomial
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "Pt₀" => (⟨schemeStack ℂₛ, 𝟙 (schemeStack ℂₛ).toSchPseudofunctor⟩ : StackOver ℂₛ)

/-- Two representations of one 2-fibre product are isomorphic over the test scheme, compatibly
with their maps to the 2-fibre product. -/
@[blueprint "HodgeAtoms.Stack.exists_spaceRep_iso_bicategoricalEquivalence"]
theorem exists_spaceRep_iso_bicategoricalEquivalence {F G : SchPseudofunctor.{0}}
    {f : F.StrongTrans G} {T : Scheme.{0}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R R' : SpaceRep f t) :
    ∃ tau : R.space ≅ R'.space, tau.hom ≫ R'.toBase = R.toBase ∧
      Nonempty (R.bicategoricalEquivalence.hom ≅
        HodgeAtoms.Stack.ofPresheafHom tau.hom ≫ R'.bicategoricalEquivalence.hom) := by
  let E := R.bicategoricalEquivalence
  let E' := R'.bicategoricalEquivalence
  let ψ := E.hom ≫ E'.inv
  let ψ' := E'.hom ≫ E.inv
  have h1 : ψ ≫ ψ' ≅ 𝟙 _ :=
    Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso E.hom ((Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso E'.counit E.inv ≪≫ Bicategory.leftUnitor _) ≪≫ E.unit.symm
  have h2 : ψ' ≫ ψ ≅ 𝟙 _ :=
    Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso E'.hom ((Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso E.counit E'.inv ≪≫ Bicategory.leftUnitor _) ≪≫ E'.unit.symm
  let tau : R.space ≅ R'.space :=
    { hom := homOfStrongTrans ψ
      inv := homOfStrongTrans ψ'
      hom_inv_id := by
        rw [← (homOfStrongTrans_functorial (C := Scheme.{0})).2.1]
        exact ((homOfStrongTrans_functorial (C := Scheme.{0})).2.2 h1).trans
          ((homOfStrongTrans_functorial (C := Scheme.{0})).1 _)
      inv_hom_id := by
        rw [← (homOfStrongTrans_functorial (C := Scheme.{0})).2.1]
        exact ((homOfStrongTrans_functorial (C := Scheme.{0})).2.2 h2).trans
          ((homOfStrongTrans_functorial (C := Scheme.{0})).1 _) }
  have hψ : HodgeAtoms.Stack.ofPresheafHom tau.hom = ψ := by
    apply strongTrans_eq_of_pt
    intro T x
    rfl
  have cell : E.hom ≅ HodgeAtoms.Stack.ofPresheafHom tau.hom ≫ E'.hom := by
    rw [hψ]
    exact (Bicategory.rightUnitor _).symm ≪≫
      Bicategory.whiskerLeftIso E.hom E'.counit.symm ≪≫ (Bicategory.associator _ _ _).symm
  refine ⟨tau, ?_, ⟨cell⟩⟩
  ext b x
  obtain ⟨b⟩ := b
  have c := ((cell.hom.as.app ⟨op b⟩).toNatTrans.app ⟨⟨x⟩⟩).snd
  exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) c).symm

/-- The family pulled back to the point is fibre acyclic as soon as the fibre over the point is
represented by a proper scheme on which the module comes from a finite locally free module with
vanishing first cohomology. -/
@[blueprint "HodgeAtoms.Stack.stackFibreAcyclic_pulledFamily_of_point"]
theorem stackFibreAcyclic_pulledFamily_of_point {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hB : IsDeligneMumford (Pt₀).X) (F : ModEt[C.X])
    (p : StackInGroupoids.Hom (Pt₀).X M.X) (R0 : SpaceRep π.left p)
    (D0 : Scheme.{0}) (d0 : D0 ⟶ ℂₛ) [IsProper d0] (e0 : R0.space ≅ yoneda.obj D0)
    (he0 : e0.hom ≫ yoneda.map d0 = R0.toBase)
    (N0 : D0.Modules) (hN0 : Scheme.Modules.isFiniteLocallyFree D0 N0)
    (eN0 : (Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} D0).1
          (RingEt[schemeStack D0]) (etaleZariskiRingedToposMorphism D0)).obj
            ((nativeZariskiModuleLift D0).obj N0) ≅
        (Sheaf.modulePullback (RingEt[C.X]) (RingEt[schemeStack D0])
          (inducedEtaleRingedToposMorphism
            ((HodgeAtoms.Stack.ofPresheafHom e0.symm.hom :
                (schemeStack D0).toSchPseudofunctor ⟶
                  CategoryTheory.Pseudofunctor.ofPresheaf.{1} R0.space) ≫
              R0.bicategoricalEquivalence.hom ≫
              TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left p)
            hC (schemeStack_isDeligneMumford D0))).obj F)
    (hvan : Subsingleton (Scheme.Modules.Cohomology N0 1)) :
    StackFibreAcyclic (pulledFamily (B := Pt₀) π p)
      (dmStackFibreProduct_isDeligneMumford π.left p hC hM hB) hB
      ((Sheaf.modulePullback (RingEt[C.X]) (RingEt[(pulledSource (B := Pt₀) π p).X])
        (inducedEtaleRingedToposMorphism
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left p) hC
          (dmStackFibreProduct_isDeligneMumford π.left p hC hM hB))).obj F) := by
  classical
  refine stackFibreAcyclic_pulledFamily_of_fibres (B := Pt₀) π hC hM hB F p ?_
  intro k _ _ s R D d e he hd hdim _h1
  obtain ⟨gw, rfl⟩ : ∃ gw : Spec (.of k) ⟶ ℂₛ, HodgeAtoms.schemeStackMap gw = s :=
    ⟨_, schemeStackMap_preimage_homOfStrongTrans s⟩
  obtain ⟨Rc, eRc, heRc, hfRc, hnatRc⟩ := spaceRep_comp_schemeStackMap_fst π.left p R0 gw
  obtain ⟨tau, htau, ⟨cTau⟩⟩ := exists_spaceRep_iso_bicategoricalEquivalence R Rc
  let θ : yoneda.obj D ≅ pullback R0.toBase (yoneda.map gw) := e.symm ≪≫ tau ≪≫ eRc
  have hθsnd : θ.hom ≫ pullback.snd R0.toBase (yoneda.map gw) = yoneda.map d := by
    have h2 : e.inv ≫ R.toBase = yoneda.map d := by
      rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    simp only [θ, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [heRc, htau, h2]
  let w : D ⟶ D0 := yoneda.preimage (θ.hom ≫ pullback.fst R0.toBase (yoneda.map gw) ≫ e0.hom)
  have hw : yoneda.map w = θ.hom ≫ pullback.fst R0.toBase (yoneda.map gw) ≫ e0.hom :=
    yoneda.map_preimage _
  have hPBy : IsPullback (yoneda.map w) (yoneda.map d) (yoneda.map d0) (yoneda.map gw) := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback R0.toBase (yoneda.map gw)) θ.symm e0
      (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [hw, Iso.symm_hom, Iso.inv_hom_id_assoc]
    · rw [← hθsnd, Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id]
    · rw [Iso.refl_hom, Category.comp_id, he0]
    · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  have hPB : IsPullback w d d0 gw := IsPullback.of_map yoneda
    (yoneda.map_injective (by rw [yoneda.map_comp, yoneda.map_comp]; exact hPBy.w)) hPBy
  have cell : (HodgeAtoms.schemeStackMap w :
          (schemeStack D).toSchPseudofunctor ⟶ (schemeStack D0).toSchPseudofunctor) ≫
        ((HodgeAtoms.Stack.ofPresheafHom e0.symm.hom :
            (schemeStack D0).toSchPseudofunctor ⟶
              CategoryTheory.Pseudofunctor.ofPresheaf.{1} R0.space) ≫
          R0.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left p) ≅
      ((HodgeAtoms.Stack.ofPresheafHom e.symm.hom :
          (schemeStack D).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{1} R.space) ≫
        R.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left
          ((HodgeAtoms.schemeStackMap gw).vcomp p)) := by
    let eFP := (firstProjection_pullback_iso π.left p R0 gw Rc eRc hfRc hnatRc).some
    have hcomp : yoneda.map w ≫ e0.symm.hom =
        e.symm.hom ≫ tau.hom ≫ eRc.hom ≫ pullback.fst R0.toBase (yoneda.map gw) := by
      rw [hw]
      simp only [θ, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hc : ∀ {P Q S : SchemePresheaf.{0}} (a : P ⟶ Q) (b : Q ⟶ S),
        Nonempty (HodgeAtoms.Stack.ofPresheafHom (a ≫ b) ≅
          HodgeAtoms.Stack.ofPresheafHom a ≫ HodgeAtoms.Stack.ofPresheafHom b) :=
      fun a b => ⟨Pseudofunctor.ofPresheafMapComp a b⟩
    have hsplit : HodgeAtoms.Stack.ofPresheafHom
          (e.symm.hom ≫ tau.hom ≫ eRc.hom ≫ pullback.fst R0.toBase (yoneda.map gw)) ≅
        HodgeAtoms.Stack.ofPresheafHom e.symm.hom ≫ HodgeAtoms.Stack.ofPresheafHom tau.hom ≫
          HodgeAtoms.Stack.ofPresheafHom eRc.hom ≫
          HodgeAtoms.Stack.ofPresheafHom (pullback.fst R0.toBase (yoneda.map gw)) :=
      (hc _ _).some ≪≫ Bicategory.whiskerLeftIso _
        ((hc _ _).some ≪≫ Bicategory.whiskerLeftIso _ (hc _ _).some)
    refine (Bicategory.associator
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map w)) _ _).symm ≪≫
      Bicategory.whiskerRightIso
        ((hc (yoneda.map w) e0.symm.hom).some.symm ≪≫
          eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hcomp) ≪≫ hsplit) _ ≪≫
      ?_
    exact Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _
      (Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _ ≪≫ eFP) ≪≫
        (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso cTau.symm _)
  obtain ⟨e1⟩ := etaleRealization_pullback_rel hC F _ ⟨eN0⟩ w
  have : IsProper d := hd
  refine ⟨(Scheme.Modules.pullback w).obj N0, isFiniteLocallyFree_schemePullback w hN0,
    ⟨e1 ≪≫ (HodgeAtoms.etaleModuleTwoIso cell hC (schemeStack_isDeligneMumford D)).app F⟩, ?_⟩
  intro i hi
  rcases Nat.lt_or_ge i 2 with h2 | h2
  · obtain rfl : i = 1 := by omega
    let : D0.Over ℂₛ := ⟨d0⟩
    let : D.Over (Spec (.of k)) := ⟨d⟩
    let φ : CommRingCat.of ℂ ⟶ CommRingCat.of k := Spec.preimage gw
    let : Algebra ℂ k := φ.hom.toAlgebra
    have hgw : Spec.map (CommRingCat.ofHom (algebraMap ℂ k)) = gw := Spec.map_preimage gw
    have : CompactSpace D0 := (quasiCompact_iff_compactSpace d0).mp inferInstance
    have : QuasiSeparatedSpace D0 := quasiSeparatedSpace_of_quasiSeparated d0
    have : N0.IsQuasicoherent := Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree N0 hN0
    have H : IsPullback w (D ↘ Spec (.of k)) (D0 ↘ Spec (.of ℂ))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ k))) := by
      rw [hgw]
      exact hPB
    exact (subsingleton_cohomology_pullback_iff_of_isPullback H N0 1).mpr hvan
  · let : D.Over (Spec (.of k)) := ⟨d⟩
    have : IsProper (D ↘ Spec (.of k)) := hd
    exact HodgeAtoms.HilbertGraph.subsingleton_cohomology_of_topologicalKrullDim_le_one
      (K := k) hdim _ h2

end HodgeAtoms.Stack
