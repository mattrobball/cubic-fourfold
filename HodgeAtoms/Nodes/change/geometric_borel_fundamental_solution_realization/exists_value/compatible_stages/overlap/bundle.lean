module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_descent
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_eval_comparison
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor_affine
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.pullback_is_fppf_g_torsor
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.pullback_mod
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.pullback_smul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.torsor_hom
import HodgeAtoms.Nodes.def.chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineLocal
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AffineScheme

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) (Over.mk (𝟙 S))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- The product of the torsors of two stable pairs has a quotient by the diagonal torus action. It
is the bundle over the first quotient with fibre the second torsor, and also a torsor square over
the second quotient. -/
theorem exists_overlap_bundle {t : ℕ} {v d : ℤ} (a c : EdidinGrahamStablePair (K := K) t v d) :
    letI := a.pair.torsorObject.act
    letI := c.pair.torsorObject.act
    ∃ (W : Over a.pair.quotient.left)
      (cover : a.pair.torsorObject.E ⊗ c.pair.torsorObject.E ⟶ (Over.map a.pair.quotient.hom).obj W)
      (w : (Over.map a.pair.quotient.hom).obj W ⟶ c.pair.quotient),
      IsAlgebraicAssociatedBundle (ModObj.smul (M := T t) (X := a.pair.torsorObject.E))
        (ModObj.smul (M := T t) (X := c.pair.torsorObject.E)) a.pair.torsorObject.π W cover ∧
      IsPullback cover (snd a.pair.torsorObject.E c.pair.torsorObject.E) w c.pair.torsorObject.π := by
  classical
  letI := a.pair.torsorObject.act
  letI := c.pair.torsorObject.act
  letI := c.pair.action
  let G := T t
  let Ea := a.pair.torsorObject.E
  let Ec := c.pair.torsorObject.E
  let Ba := a.pair.quotient
  let Bc := c.pair.quotient
  let πa : Ea ⟶ Ba := a.pair.torsorObject.π
  let πc : Ec ⟶ Bc := c.pair.torsorObject.π
  let P := Ea ⊗ Ec
  have hGaff : IsAffineHom G.hom := splitTorus_isAffineHom (K := K) t
  haveI : IsAffineHom G.hom := hGaff
  haveI hπaTors : IsFppfGTorsor (G := G) πa := a.pair.torsorObject.isTorsor
  haveI hπcTors : IsFppfGTorsor (G := G) πc := c.pair.torsorObject.isTorsor
  have hXq : Stacks.AlgebraicGeometry.IsQuasiAffineHom Ec.hom := by
    change Stacks.AlgebraicGeometry.IsQuasiAffineHom c.pair.openTorsor.E.hom
    haveI : AlgebraicGeometry.IsAffine S := AlgebraicGeometry.isAffine_Spec (CommRingCat.of K)
    have hcomp : c.pair.openTorsor.E.hom =
        c.pair.openTorsor.eps.left ≫
          (AffineSpace (ULift.{u} (Fin c.pair.dimension)) S ↘ S) :=
      (Over.w c.pair.openTorsor.eps).symm
    rw [hcomp]
    haveI : AlgebraicGeometry.IsOpenImmersion c.pair.openTorsor.eps.left := c.pair.isOpen
    haveI : AlgebraicGeometry.Scheme.IsQuasiAffine
        (Over.mk (AffineSpace (ULift.{u} (Fin c.pair.dimension)) S ↘ S)).left := by
      change AlgebraicGeometry.Scheme.IsQuasiAffine
        (AffineSpace (ULift.{u} (Fin c.pair.dimension)) S)
      infer_instance
    haveI hXc : CompactSpace c.pair.openTorsor.E.left := by
      have hπaff : IsAffineHom (c.pair.openTorsor.π).left :=
        fppfTorsor_isAffineHom (G := G) c.pair.openTorsor.π
      haveI : AlgebraicGeometry.IsAffineHom (c.pair.openTorsor.π).left := hπaff
      have hπqc : QuasiCompact (c.pair.openTorsor.π).left := by infer_instance
      have hBqc : QuasiCompact c.pair.quotient.hom := c.pair.quasiCompact
      have hcompqc : QuasiCompact
          ((c.pair.openTorsor.π).left ≫ c.pair.quotient.hom) := by infer_instance
      have hScompact : CompactSpace S := by infer_instance
      exact @QuasiCompact.compactSpace_of_compactSpace _ _
        ((c.pair.openTorsor.π).left ≫ c.pair.quotient.hom) hcompqc hScompact
    have hXq' : AlgebraicGeometry.Scheme.IsQuasiAffine c.pair.openTorsor.E.left :=
      AlgebraicGeometry.Scheme.IsQuasiAffine.of_isImmersion c.pair.openTorsor.eps.left
    rw [Stacks.AlgebraicGeometry.isQuasiAffineHom_iff_isQuasiAffine]
    exact hXq'
  obtain ⟨W, cover, hW⟩ := exists_associatedBundle_of_isQuasiAffine
    (G := G) (U := Ea) (B := Ba) (X := Ec) (π := πa) hXq
  let W' : Over S := (Over.map Ba.hom).obj W
  let WtoB : W' ⟶ Ba := Over.homMk W.hom rfl
  have hpb : IsPullback cover (fst Ea Ec) WtoB πa := by
    have h := (isAlgebraicAssociatedBundle_iff (ModObj.smul (M := G) (X := Ea))
      (ModObj.smul (M := G) (X := Ec)) πa W cover).mp hW
    exact h.1
  have hInv : lift (G ◁ fst Ea Ec ≫ γ[G, Ea]) (G ◁ snd Ea Ec ≫ γ[G, Ec]) ≫ cover =
      snd G P ≫ cover := by
    have h := (isAlgebraicAssociatedBundle_iff (ModObj.smul (M := G) (X := Ea))
      (ModObj.smul (M := G) (X := Ec)) πa W cover).mp hW
    exact h.2
  let diagAct : G ⊗ P ⟶ P :=
    lift (G ◁ fst Ea Ec ≫ γ[G, Ea]) (G ◁ snd Ea Ec ≫ γ[G, Ec])
  have hdiag_cover : diagAct ≫ cover = snd G P ≫ cover := by
    simpa only [diagAct] using hInv
  have diagAct_fst : diagAct ≫ fst Ea Ec = (G ◁ fst Ea Ec) ≫ γ[G, Ea] := by
    simp only [diagAct, lift_fst]
  have diagAct_snd : diagAct ≫ snd Ea Ec = (G ◁ snd Ea Ec) ≫ γ[G, Ec] := by
    simp only [diagAct, lift_snd]
  have diagAct_assoc_fst : ((G ⊗ G) ◁ fst Ea Ec) ≫ (α_ G G Ea).hom =
      (α_ G G P).hom ≫ (G ◁ (G ◁ fst Ea Ec)) := by
    simpa only [MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_id,
      Category.id_comp] using
      (MonoidalCategory.associator_naturality (C := Over S)
        (f₁ := 𝟙 G) (f₂ := 𝟙 G) (f₃ := fst Ea Ec))
  have diagAct_assoc_snd : ((G ⊗ G) ◁ snd Ea Ec) ≫ (α_ G G Ec).hom =
      (α_ G G P).hom ≫ (G ◁ (G ◁ snd Ea Ec)) := by
    simpa only [MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_id,
      Category.id_comp] using
      (MonoidalCategory.associator_naturality (C := Over S)
        (f₁ := 𝟙 G) (f₂ := 𝟙 G) (f₃ := snd Ea Ec))
  have hone_a : (η[G] ▷ Ea) ≫ γ[G, Ea] = (λ_ Ea).hom := by
    have h := ModObj.one_smul (M := G) Ea
    simp only [MonoidalCategory.selfLeftAction_actionObj,
      MonoidalCategory.selfLeftAction_actionHomLeft,
      MonoidalCategory.selfLeftAction_actionUnitIso] at h
    exact h
  have hone_c : (η[G] ▷ Ec) ≫ γ[G, Ec] = (λ_ Ec).hom := by
    have h := ModObj.one_smul (M := G) Ec
    simp only [MonoidalCategory.selfLeftAction_actionObj,
      MonoidalCategory.selfLeftAction_actionHomLeft,
      MonoidalCategory.selfLeftAction_actionUnitIso] at h
    exact h
  have hmul_a : (μ[G] ▷ Ea) ≫ γ[G, Ea] =
      (α_ G G Ea).hom ≫ (G ◁ γ[G, Ea]) ≫ γ[G, Ea] := by
    have h := ModObj.mul_smul (M := G) Ea
    simp only [MonoidalCategory.selfLeftAction_actionObj,
      MonoidalCategory.selfLeftAction_actionHomLeft,
      MonoidalCategory.selfLeftAction_actionHomRight,
      MonoidalCategory.selfLeftAction_actionAssocIso] at h
    exact h
  have hmul_c : (μ[G] ▷ Ec) ≫ γ[G, Ec] =
      (α_ G G Ec).hom ≫ (G ◁ γ[G, Ec]) ≫ γ[G, Ec] := by
    have h := ModObj.mul_smul (M := G) Ec
    simp only [MonoidalCategory.selfLeftAction_actionObj,
      MonoidalCategory.selfLeftAction_actionHomLeft,
      MonoidalCategory.selfLeftAction_actionHomRight,
      MonoidalCategory.selfLeftAction_actionAssocIso] at h
    exact h
  letI diagMod : ModObj G P :=
    { smul := diagAct
      one_smul := by
        simp only [MonoidalCategory.selfLeftAction_actionObj,
          MonoidalCategory.selfLeftAction_actionUnitIso,
          MonoidalCategory.selfLeftAction_actionHomLeft]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, diagAct_fst, ← whisker_exchange_assoc, hone_a]
          simp
        · rw [Category.assoc, diagAct_snd, ← whisker_exchange_assoc, hone_c]
          simp
      mul_smul := by
        simp only [MonoidalCategory.selfLeftAction_actionObj,
          MonoidalCategory.selfLeftAction_actionAssocIso,
          MonoidalCategory.selfLeftAction_actionHomLeft,
          MonoidalCategory.selfLeftAction_actionHomRight]
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, diagAct_fst]
          rw [← whisker_exchange_assoc, hmul_a]
          rw [← whiskerLeft_comp_assoc, diagAct_fst, whiskerLeft_comp_assoc]
          rw [← Category.assoc, diagAct_assoc_fst]
          simp only [Category.assoc]
        · simp only [Category.assoc, diagAct_snd]
          rw [← whisker_exchange_assoc, hmul_c]
          rw [← whiskerLeft_comp_assoc, diagAct_snd, whiskerLeft_comp_assoc]
          rw [← Category.assoc, diagAct_assoc_snd]
          simp only [Category.assoc] }
  have hdiag_smul : γ[G, P] = diagAct := rfl
  have hdiag_smul_fst : ∀ (Z : Over S) (m : Z ⟶ G) (l : Z ⟶ P),
      (m • l) ≫ fst Ea Ec = m • (l ≫ fst Ea Ec) := by
    intro Z m l
    change lift m l ≫ diagAct ≫ fst Ea Ec =
      lift m (l ≫ fst Ea Ec) ≫ γ[G, Ea]
    rw [diagAct_fst, ← Category.assoc, lift_whiskerLeft]
  have hdiag_smul_snd : ∀ (Z : Over S) (m : Z ⟶ G) (l : Z ⟶ P),
      (m • l) ≫ snd Ea Ec = m • (l ≫ snd Ea Ec) := by
    intro Z m l
    change lift m l ≫ diagAct ≫ snd Ea Ec =
      lift m (l ≫ snd Ea Ec) ≫ γ[G, Ec]
    rw [diagAct_snd, ← Category.assoc, lift_whiskerLeft]
  have hdiag_smul_cover : ∀ (Z : Over S) (m : Z ⟶ G) (l : Z ⟶ P),
      (m • l) ≫ cover = l ≫ cover := by
    intro Z m l
    change (lift m l ≫ diagAct) ≫ cover = l ≫ cover
    rw [Category.assoc, hdiag_cover, ← Category.assoc, lift_snd]
  have hpbScheme : IsPullback cover.left (fst Ea Ec).left WtoB.left πa.left :=
    hpb.map (Over.forget S)
  have hFlatπa : Flat πa.left := IsFppfGTorsor.isFlat (G := G) (π := πa)
  have hSurjπa : Surjective πa.left := IsFppfGTorsor.isSurjective (G := G) (π := πa)
  have hLfpπa : LocallyOfFinitePresentation πa.left :=
    IsFppfGTorsor.locallyOfFinitePresentation (G := G) (π := πa)
  have hFlatCover : Flat cover.left :=
    MorphismProperty.of_isPullback (P := @Flat) hpbScheme.flip hFlatπa
  have hSurjCover : Surjective cover.left :=
    MorphismProperty.of_isPullback (P := @Surjective) hpbScheme.flip hSurjπa
  have hLfpCover : LocallyOfFinitePresentation cover.left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hpbScheme.flip hLfpπa
  let Ebc := pullback πa WtoB
  letI bcMod : ModObj G Ebc :=
    pullbackModObj πa WtoB a.pair.torsorObject.isTorsor.actOver
  have hbc_smul : γ[G, Ebc] =
      pullbackSMul πa WtoB a.pair.torsorObject.isTorsor.actOver := rfl
  have hTorsBcRaw := QuotientStack.pullback_isFppfGTorsor WtoB a.pair.torsorObject
  haveI hTorsBc : IsFppfGTorsor (G := G) (pullback.snd πa WtoB) := hTorsBcRaw.1
  have hπbcAct : γ[G, Ebc] ≫ pullback.snd πa WtoB =
      snd G Ebc ≫ pullback.snd πa WtoB := hTorsBc.actOver
  let e : P ≅ Ebc := hpb.flip.isoPullback
  have he_fst : e.hom ≫ pullback.fst πa WtoB = fst Ea Ec :=
    hpb.flip.isoPullback_hom_fst
  have he_snd : e.hom ≫ pullback.snd πa WtoB = cover :=
    hpb.flip.isoPullback_hom_snd
  have hSMul_fst : pullbackSMul πa WtoB a.pair.torsorObject.isTorsor.actOver ≫
        pullback.fst πa WtoB = (G ◁ pullback.fst πa WtoB) ≫ γ[G, Ea] :=
    pullback.lift_fst _ _ _
  have hSMul_snd : pullbackSMul πa WtoB a.pair.torsorObject.isTorsor.actOver ≫
        pullback.snd πa WtoB = snd G Ebc ≫ pullback.snd πa WtoB :=
    pullback.lift_snd _ _ _
  have he_eq : diagAct ≫ e.hom =
      (G ◁ e.hom) ≫ pullbackSMul πa WtoB a.pair.torsorObject.isTorsor.actOver := by
    apply pullback.hom_ext
    · calc (diagAct ≫ e.hom) ≫ pullback.fst πa WtoB
          = diagAct ≫ (e.hom ≫ pullback.fst πa WtoB) := Category.assoc _ _ _
        _ = diagAct ≫ fst Ea Ec := by rw [he_fst]
        _ = (G ◁ fst Ea Ec) ≫ γ[G, Ea] := diagAct_fst
        _ = (G ◁ (e.hom ≫ pullback.fst πa WtoB)) ≫ γ[G, Ea] := by rw [he_fst]
        _ = ((G ◁ e.hom) ≫ (G ◁ pullback.fst πa WtoB)) ≫ γ[G, Ea] := by
              rw [whiskerLeft_comp]
        _ = (G ◁ e.hom) ≫ ((G ◁ pullback.fst πa WtoB) ≫ γ[G, Ea]) := by
              rw [Category.assoc]
        _ = (G ◁ e.hom) ≫
              (pullbackSMul πa WtoB a.pair.torsorObject.isTorsor.actOver ≫
                pullback.fst πa WtoB) := by rw [← hSMul_fst]
        _ = ((G ◁ e.hom) ≫
              pullbackSMul πa WtoB a.pair.torsorObject.isTorsor.actOver) ≫
              pullback.fst πa WtoB := by rw [← Category.assoc]
    · calc (diagAct ≫ e.hom) ≫ pullback.snd πa WtoB
          = diagAct ≫ (e.hom ≫ pullback.snd πa WtoB) := Category.assoc _ _ _
        _ = diagAct ≫ cover := by rw [he_snd]
        _ = snd G P ≫ cover := hdiag_cover
        _ = snd G P ≫ (e.hom ≫ pullback.snd πa WtoB) := by rw [he_snd]
        _ = (snd G P ≫ e.hom) ≫ pullback.snd πa WtoB := by rw [Category.assoc]
        _ = ((G ◁ e.hom) ≫ snd G Ebc) ≫ pullback.snd πa WtoB := by
              rw [← whiskerLeft_snd G e.hom]
        _ = (G ◁ e.hom) ≫ (snd G Ebc ≫ pullback.snd πa WtoB) := by
              rw [Category.assoc]
        _ = (G ◁ e.hom) ≫
              (pullbackSMul πa WtoB a.pair.torsorObject.isTorsor.actOver ≫
                pullback.snd πa WtoB) := by rw [← hSMul_snd]
        _ = ((G ◁ e.hom) ≫
              pullbackSMul πa WtoB a.pair.torsorObject.isTorsor.actOver) ≫
              pullback.snd πa WtoB := by rw [← Category.assoc]
  have he_mod : ∀ (Z : Over S) (m : Z ⟶ G) (l : Z ⟶ P),
      (m • l) ≫ e.hom = m • (l ≫ e.hom) := by
    intro Z m l
    change (lift m l ≫ diagAct) ≫ e.hom =
      lift m (l ≫ e.hom) ≫
        pullbackSMul πa WtoB a.pair.torsorObject.isTorsor.actOver
    rw [Category.assoc, he_eq, ← Category.assoc, lift_whiskerLeft]
  let φ : (G ⊗ P).left ⟶ pullback cover.left cover.left :=
    fppfTorsorMap cover hdiag_cover
  let τbc : (G ⊗ Ebc).left ⟶
      pullback (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left :=
    fppfTorsorMap (pullback.snd πa WtoB) hTorsBc.actOver
  haveI hτbcIso : IsIso τbc := hTorsBc.isTorsorIso
  have he_snd_left : e.hom.left ≫ (pullback.snd πa WtoB).left = cover.left := by
    rw [← Over.comp_left, he_snd]
  have he_hom_inv_left : e.hom.left ≫ e.inv.left = 𝟙 P.left := by
    have h := congrArg Over.Hom.left e.hom_inv_id
    simpa only [Over.comp_left, Over.id_left] using h
  have he_inv_hom_left : e.inv.left ≫ e.hom.left = 𝟙 Ebc.left := by
    have h := congrArg Over.Hom.left e.inv_hom_id
    simpa only [Over.comp_left, Over.id_left] using h
  have he_inv_cover_left : e.inv.left ≫ cover.left = (pullback.snd πa WtoB).left := by
    calc e.inv.left ≫ cover.left
        = e.inv.left ≫ (e.hom.left ≫ (pullback.snd πa WtoB).left) := by
            rw [← he_snd_left]
      _ = (e.inv.left ≫ e.hom.left) ≫ (pullback.snd πa WtoB).left := by
            rw [← Category.assoc]
      _ = (pullback.snd πa WtoB).left := by rw [he_inv_hom_left, Category.id_comp]
  let Qc := pullback cover.left cover.left
  let Qbc := pullback (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left
  let ψ : Qc ⟶ Qbc :=
    pullback.lift
      (pullback.fst cover.left cover.left ≫ e.hom.left)
      (pullback.snd cover.left cover.left ≫ e.hom.left)
      (by
        calc (pullback.fst cover.left cover.left ≫ e.hom.left) ≫
              (pullback.snd πa WtoB).left
            = pullback.fst cover.left cover.left ≫
                (e.hom.left ≫ (pullback.snd πa WtoB).left) := by
                  rw [Category.assoc]
          _ = pullback.fst cover.left cover.left ≫ cover.left := by rw [he_snd_left]
          _ = pullback.snd cover.left cover.left ≫ cover.left := pullback.condition
          _ = pullback.snd cover.left cover.left ≫
                (e.hom.left ≫ (pullback.snd πa WtoB).left) := by rw [he_snd_left]
          _ = (pullback.snd cover.left cover.left ≫ e.hom.left) ≫
                (pullback.snd πa WtoB).left := by rw [Category.assoc])
  let ψinv : Qbc ⟶ Qc :=
    pullback.lift
      (pullback.fst (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left ≫ e.inv.left)
      (pullback.snd (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left ≫ e.inv.left)
      (by
        calc (pullback.fst (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left ≫
                e.inv.left) ≫ cover.left
            = pullback.fst (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left ≫
                (e.inv.left ≫ cover.left) := by rw [Category.assoc]
          _ = pullback.fst (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left ≫
                (pullback.snd πa WtoB).left := by rw [he_inv_cover_left]
          _ = pullback.snd (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left ≫
                (pullback.snd πa WtoB).left := pullback.condition
          _ = pullback.snd (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left ≫
                (e.inv.left ≫ cover.left) := by rw [he_inv_cover_left]
          _ = (pullback.snd (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left ≫
                e.inv.left) ≫ cover.left := by rw [Category.assoc])
  have hψ_fst : ψ ≫ pullback.fst (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left =
      pullback.fst cover.left cover.left ≫ e.hom.left :=
    pullback.lift_fst _ _ _
  have hψ_snd : ψ ≫ pullback.snd (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left =
      pullback.snd cover.left cover.left ≫ e.hom.left :=
    pullback.lift_snd _ _ _
  have hψinv_fst : ψinv ≫ pullback.fst cover.left cover.left =
      pullback.fst (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left ≫ e.inv.left :=
    pullback.lift_fst _ _ _
  have hψinv_snd : ψinv ≫ pullback.snd cover.left cover.left =
      pullback.snd (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left ≫ e.inv.left :=
    pullback.lift_snd _ _ _
  have hψψinv : ψ ≫ ψinv = 𝟙 Qc := by
    apply pullback.hom_ext
    · calc (ψ ≫ ψinv) ≫ pullback.fst cover.left cover.left
          = ψ ≫ (ψinv ≫ pullback.fst cover.left cover.left) := Category.assoc _ _ _
        _ = ψ ≫ (pullback.fst (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left ≫ e.inv.left) := by rw [hψinv_fst]
        _ = (ψ ≫ pullback.fst (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left) ≫ e.inv.left := by rw [Category.assoc]
        _ = (pullback.fst cover.left cover.left ≫ e.hom.left) ≫ e.inv.left := by
              rw [hψ_fst]
        _ = pullback.fst cover.left cover.left ≫ (e.hom.left ≫ e.inv.left) := by
              rw [Category.assoc]
        _ = pullback.fst cover.left cover.left := by
              rw [he_hom_inv_left, Category.comp_id]
        _ = 𝟙 Qc ≫ pullback.fst cover.left cover.left := by rw [Category.id_comp]
    · calc (ψ ≫ ψinv) ≫ pullback.snd cover.left cover.left
          = ψ ≫ (ψinv ≫ pullback.snd cover.left cover.left) := Category.assoc _ _ _
        _ = ψ ≫ (pullback.snd (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left ≫ e.inv.left) := by rw [hψinv_snd]
        _ = (ψ ≫ pullback.snd (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left) ≫ e.inv.left := by rw [Category.assoc]
        _ = (pullback.snd cover.left cover.left ≫ e.hom.left) ≫ e.inv.left := by
              rw [hψ_snd]
        _ = pullback.snd cover.left cover.left ≫ (e.hom.left ≫ e.inv.left) := by
              rw [Category.assoc]
        _ = pullback.snd cover.left cover.left := by
              rw [he_hom_inv_left, Category.comp_id]
        _ = 𝟙 Qc ≫ pullback.snd cover.left cover.left := by rw [Category.id_comp]
  have hψinvψ : ψinv ≫ ψ = 𝟙 Qbc := by
    apply pullback.hom_ext
    · calc (ψinv ≫ ψ) ≫ pullback.fst (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left
          = ψinv ≫ (ψ ≫ pullback.fst (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left) := Category.assoc _ _ _
        _ = ψinv ≫ (pullback.fst cover.left cover.left ≫ e.hom.left) := by
              rw [hψ_fst]
        _ = (ψinv ≫ pullback.fst cover.left cover.left) ≫ e.hom.left := by
              rw [Category.assoc]
        _ = (pullback.fst (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left ≫ e.inv.left) ≫ e.hom.left := by
              rw [hψinv_fst]
        _ = pullback.fst (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left ≫
              (e.inv.left ≫ e.hom.left) := by rw [Category.assoc]
        _ = pullback.fst (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left := by
              rw [he_inv_hom_left, Category.comp_id]
        _ = 𝟙 Qbc ≫ pullback.fst (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left := by rw [Category.id_comp]
    · calc (ψinv ≫ ψ) ≫ pullback.snd (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left
          = ψinv ≫ (ψ ≫ pullback.snd (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left) := Category.assoc _ _ _
        _ = ψinv ≫ (pullback.snd cover.left cover.left ≫ e.hom.left) := by
              rw [hψ_snd]
        _ = (ψinv ≫ pullback.snd cover.left cover.left) ≫ e.hom.left := by
              rw [Category.assoc]
        _ = (pullback.snd (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left ≫ e.inv.left) ≫ e.hom.left := by
              rw [hψinv_snd]
        _ = pullback.snd (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left ≫
              (e.inv.left ≫ e.hom.left) := by rw [Category.assoc]
        _ = pullback.snd (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left := by
              rw [he_inv_hom_left, Category.comp_id]
        _ = 𝟙 Qbc ≫ pullback.snd (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left := by rw [Category.id_comp]
  let ψIso : Qc ≅ Qbc := ⟨ψ, ψinv, hψψinv, hψinvψ⟩
  have hφψ : φ ≫ ψ = (G ◁ e.hom).left ≫ τbc := by
    apply pullback.hom_ext
    · calc (φ ≫ ψ) ≫ pullback.fst (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left
          = φ ≫ (ψ ≫ pullback.fst (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left) := Category.assoc _ _ _
        _ = φ ≫ (pullback.fst cover.left cover.left ≫ e.hom.left) := by rw [hψ_fst]
        _ = (φ ≫ pullback.fst cover.left cover.left) ≫ e.hom.left := by
              rw [Category.assoc]
        _ = diagAct.left ≫ e.hom.left := by
              rw [fppfTorsorMap_fst cover hdiag_cover, hdiag_smul]
        _ = (diagAct ≫ e.hom).left := by rw [Over.comp_left]
        _ = ((G ◁ e.hom) ≫
              pullbackSMul πa WtoB a.pair.torsorObject.isTorsor.actOver).left := by
              rw [he_eq]
        _ = (G ◁ e.hom).left ≫
              (pullbackSMul πa WtoB a.pair.torsorObject.isTorsor.actOver).left := by
              rw [Over.comp_left]
        _ = (G ◁ e.hom).left ≫ (τbc ≫
              pullback.fst (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left) := by
              rw [fppfTorsorMap_fst (pullback.snd πa WtoB) hTorsBc.actOver, hbc_smul]
        _ = ((G ◁ e.hom).left ≫ τbc) ≫
              pullback.fst (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left := by
              rw [Category.assoc]
    · calc (φ ≫ ψ) ≫ pullback.snd (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left
          = φ ≫ (ψ ≫ pullback.snd (pullback.snd πa WtoB).left
              (pullback.snd πa WtoB).left) := Category.assoc _ _ _
        _ = φ ≫ (pullback.snd cover.left cover.left ≫ e.hom.left) := by rw [hψ_snd]
        _ = (φ ≫ pullback.snd cover.left cover.left) ≫ e.hom.left := by
              rw [Category.assoc]
        _ = (snd G P).left ≫ e.hom.left := by rw [fppfTorsorMap_snd cover hdiag_cover]
        _ = (snd G P ≫ e.hom).left := by rw [Over.comp_left]
        _ = ((G ◁ e.hom) ≫ snd G Ebc).left := by
              rw [← whiskerLeft_snd G e.hom]
        _ = (G ◁ e.hom).left ≫ (snd G Ebc).left := by rw [Over.comp_left]
        _ = (G ◁ e.hom).left ≫ (τbc ≫
              pullback.snd (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left) := by
              rw [fppfTorsorMap_snd (pullback.snd πa WtoB) hTorsBc.actOver]
        _ = ((G ◁ e.hom).left ≫ τbc) ≫
              pullback.snd (pullback.snd πa WtoB).left (pullback.snd πa WtoB).left := by
              rw [Category.assoc]
  have hφψ_eq : φ ≫ ψIso.hom = (G ◁ e.hom).left ≫ τbc := hφψ
  have hφ_eq : φ = ((G ◁ e.hom).left ≫ τbc) ≫ ψIso.inv := by
    calc φ = φ ≫ 𝟙 Qc := (Category.comp_id _).symm
      _ = φ ≫ (ψIso.hom ≫ ψIso.inv) := by rw [ψIso.hom_inv_id]
      _ = (φ ≫ ψIso.hom) ≫ ψIso.inv := by rw [Category.assoc]
      _ = ((G ◁ e.hom).left ≫ τbc) ≫ ψIso.inv := by rw [hφψ_eq]
  let leftIso : (G ⊗ P).left ≅ (G ⊗ Ebc).left :=
    (Over.forget S).mapIso (whiskerLeftIso G e)
  let τiso : (G ⊗ Ebc).left ≅ Qbc := asIso τbc
  let φIso : (G ⊗ P).left ≅ Qc := leftIso ≪≫ τiso ≪≫ ψIso.symm
  haveI hφIso : IsIso φ := by
    rw [hφ_eq]
    change IsIso φIso.hom
    exact Iso.isIso_hom φIso
  have hTorsCover : IsFppfGTorsor (G := G) cover :=
    { actOver := hdiag_cover
      isFlat := hFlatCover
      isSurjective := hSurjCover
      locallyOfFinitePresentation := hLfpCover
      isTorsorIso := hφIso }
  haveI : IsFppfGTorsor (G := G) cover := hTorsCover
  let g : P ⟶ Bc := snd Ea Ec ≫ πc
  have hπcAct : γ[G, Ec] ≫ πc = snd G Ec ≫ πc := hπcTors.actOver
  have hInvG : γ[G, P] ≫ g = snd G P ≫ g := by
    change diagAct ≫ (snd Ea Ec ≫ πc) = snd G P ≫ (snd Ea Ec ≫ πc)
    calc diagAct ≫ (snd Ea Ec ≫ πc)
        = (diagAct ≫ snd Ea Ec) ≫ πc := (Category.assoc _ _ _).symm
      _ = ((G ◁ snd Ea Ec) ≫ γ[G, Ec]) ≫ πc := by rw [diagAct_snd]
      _ = (G ◁ snd Ea Ec) ≫ (γ[G, Ec] ≫ πc) := by rw [Category.assoc]
      _ = (G ◁ snd Ea Ec) ≫ (snd G Ec ≫ πc) := by rw [hπcAct]
      _ = ((G ◁ snd Ea Ec) ≫ snd G Ec) ≫ πc := by rw [Category.assoc]
      _ = (snd G P ≫ snd Ea Ec) ≫ πc := by rw [whiskerLeft_snd]
      _ = snd G P ≫ (snd Ea Ec ≫ πc) := by rw [Category.assoc]
  obtain ⟨w, hw, _⟩ := IsFppfGTorsor.existsUnique_descend (G := G) cover g hInvG
  let Q := pullback πc w
  letI qMod : ModObj G Q := pullbackModObj πc w hπcAct
  have hTorsQRaw := QuotientStack.pullback_isFppfGTorsor w c.pair.torsorObject
  have hπqAct : γ[G, Q] ≫ pullback.snd πc w = snd G Q ≫ pullback.snd πc w :=
    hTorsQRaw.1.actOver
  haveI hTorsQ : IsFppfGTorsor (G := G) (pullback.snd πc w) := hTorsQRaw.1
  have hSMC_fst : pullbackSMul πc w hπcAct ≫ pullback.fst πc w =
      (G ◁ pullback.fst πc w) ≫ γ[G, Ec] :=
    pullback.lift_fst _ _ _
  have hSMC_snd : pullbackSMul πc w hπcAct ≫ pullback.snd πc w =
      snd G Q ≫ pullback.snd πc w :=
    pullback.lift_snd _ _ _
  have hq_smul_fst : ∀ (Z : Over S) (m : Z ⟶ G) (x : Z ⟶ Q),
      (m • x) ≫ pullback.fst πc w = m • (x ≫ pullback.fst πc w) := by
    intro Z m x
    change lift m x ≫ pullbackSMul πc w hπcAct ≫ pullback.fst πc w =
      lift m (x ≫ pullback.fst πc w) ≫ γ[G, Ec]
    rw [hSMC_fst, ← Category.assoc, lift_whiskerLeft]
  have hq_smul_snd : ∀ (Z : Over S) (m : Z ⟶ G) (x : Z ⟶ Q),
      (m • x) ≫ pullback.snd πc w = x ≫ pullback.snd πc w := by
    intro Z m x
    change lift m x ≫ pullbackSMul πc w hπcAct ≫ pullback.snd πc w =
      x ≫ pullback.snd πc w
    rw [hSMC_snd, ← Category.assoc, lift_snd]
  let k : P ⟶ Q := pullback.lift (snd Ea Ec) cover hw.symm
  have hk_fst : k ≫ pullback.fst πc w = snd Ea Ec := by
    simp only [k, pullback.lift_fst]
  have hk_snd : k ≫ pullback.snd πc w = cover := by
    simp only [k, pullback.lift_snd]
  have hk_mod : ∀ (Z : Over S) (m : Z ⟶ G) (l : Z ⟶ P),
      (m • l) ≫ k = m • (l ≫ k) := by
    intro Z m l
    apply pullback.hom_ext
    · calc ((m • l) ≫ k) ≫ pullback.fst πc w
          = (m • l) ≫ (k ≫ pullback.fst πc w) := Category.assoc _ _ _
        _ = (m • l) ≫ snd Ea Ec := by rw [hk_fst]
        _ = m • (l ≫ snd Ea Ec) := hdiag_smul_snd Z m l
        _ = m • ((l ≫ k) ≫ pullback.fst πc w) := by
              rw [Category.assoc, hk_fst]
        _ = (m • (l ≫ k)) ≫ pullback.fst πc w :=
              (hq_smul_fst Z m (l ≫ k)).symm
    · calc ((m • l) ≫ k) ≫ pullback.snd πc w
          = (m • l) ≫ (k ≫ pullback.snd πc w) := Category.assoc _ _ _
        _ = (m • l) ≫ cover := by rw [hk_snd]
        _ = l ≫ cover := hdiag_smul_cover Z m l
        _ = l ≫ (k ≫ pullback.snd πc w) := by rw [hk_snd]
        _ = (l ≫ k) ≫ pullback.snd πc w := (Category.assoc _ _ _).symm
        _ = (m • (l ≫ k)) ≫ pullback.snd πc w :=
              (hq_smul_snd Z m (l ≫ k)).symm
  haveI hkIso : IsIso k :=
    isIso_of_torsor_hom (G := G) cover (pullback.snd πc w) k hk_snd hk_mod
  have hComm : CommSq (snd Ea Ec) cover πc w := ⟨hw.symm⟩
  have hpb_flip : IsPullback (snd Ea Ec) cover πc w :=
    IsPullback.of_iso_pullback hComm (asIso k) hk_fst hk_snd
  have hpb_final : IsPullback cover (snd Ea Ec) w πc := hpb_flip.flip
  exact ⟨W, cover, w, hW, hpb_final⟩

end HodgeAtoms.Stack
