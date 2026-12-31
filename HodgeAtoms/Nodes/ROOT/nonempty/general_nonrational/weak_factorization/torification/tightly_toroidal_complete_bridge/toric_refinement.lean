module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.toric_refinement_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.normalization_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.normalization_iso_of_square_iso
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.normalization_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.normalization_iso_of_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.is_toric_morphism_of_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.toric_restrict_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.toric_refinement_squares.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_to_over_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_to_over_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toric_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.eq_of_dense
import StacksFrontier.AlgebraicGeometry.Curves.Models.ContractExceptionalComponentFibre
import StacksFrontier.CategoryTheory.Sites.InheritedTopology.StackOverMap
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.component_normalization_iso»

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- The toric common refinement of two proper toric morphisms to a common toric target,
obtained as the normalization of the diagonal torus in the fibre product. -/
theorem exists_toric_refinement {X₁ X₂ X₀ : ToricVariety} (t₁ : X₁.X ⟶ X₀.X)
    (t₂ : X₂.X ⟶ X₀.X)
    (g₁ : TauCeti.SplitTorus.groupScheme ℂ (Fin X₁.rank) ≅
      TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank))
    (g₂ : TauCeti.SplitTorus.groupScheme ℂ (Fin X₂.rank) ≅
      TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank))
    (hsq₁ : X₁.embedding ≫ t₁ = (Grp.forget (Over 𝐒)).map g₁.hom ≫ X₀.embedding)
    (hsq₂ : X₂.embedding ≫ t₂ = (Grp.forget (Over 𝐒)).map g₂.hom ≫ X₀.embedding)
    (heq₁ : ((Grp.forget (Over 𝐒)).map g₁.hom ⊗ₘ t₁) ≫ X₀.action.smul =
      X₁.action.smul ≫ t₁)
    (heq₂ : ((Grp.forget (Over 𝐒)).map g₂.hom ⊗ₘ t₂) ≫ X₀.action.smul =
      X₂.action.smul ≫ t₂)
    {f : (TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank)).X.left ⟶
        Limits.pullback t₁.left t₂.left} [QuasiCompact f] [QuasiSeparated f]
    (hf₁ : f ≫ Limits.pullback.fst t₁.left t₂.left =
      ((Grp.forget (Over 𝐒)).map g₁.inv ≫ X₁.embedding).left)
    (hf₂ : f ≫ Limits.pullback.snd t₁.left t₂.left =
      ((Grp.forget (Over 𝐒)).map g₂.inv ≫ X₂.embedding).left) :
    ∃ (X : ToricVariety)
      (β : TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank) ≅
        TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank))
      (e : X.X.left ≅ f.normalization) (s₁ : X.X ⟶ X₁.X) (s₂ : X.X ⟶ X₂.X),
      s₁.left = e.hom ≫ f.fromNormalization ≫ Limits.pullback.fst t₁.left t₂.left ∧
        s₂.left = e.hom ≫ f.fromNormalization ≫ Limits.pullback.snd t₁.left t₂.left ∧
        X.embedding.left ≫ e.hom =
          ((Grp.forget (Over 𝐒)).map β.hom).left ≫ f.toNormalization ∧
        IsToricMorphism s₁ ∧ IsToricMorphism s₂ ∧
        (IsProper t₁.left → IsProper t₂.left → IsProper s₁.left ∧ IsProper s₂.left) := by
  -- Maps between toric varieties are separated, locally of finite type and quasi-compact.
  have hbase : ∀ (Z : ToricVariety) (t : Z.X ⟶ X₀.X),
      IsSeparated t.left ∧ LocallyOfFiniteType t.left ∧ QuasiCompact t.left := by
    intro Z t
    have := Z.separated
    have := Z.locallyOfFiniteType
    have := Z.quasiCompact
    have := X₀.separated
    have : IsSeparated (t.left ≫ X₀.X.hom) := by rw [Over.w t]; infer_instance
    have : LocallyOfFiniteType (t.left ≫ X₀.X.hom) := by rw [Over.w t]; infer_instance
    have : QuasiCompact (t.left ≫ X₀.X.hom) := by rw [Over.w t]; infer_instance
    exact ⟨IsSeparated.of_comp t.left X₀.X.hom, locallyOfFiniteType_of_comp t.left X₀.X.hom,
      QuasiCompact.of_comp t.left X₀.X.hom⟩
  obtain ⟨_, _, _⟩ := hbase X₁ t₁
  obtain ⟨_, _, _⟩ := hbase X₂ t₂
  -- The torus of `X₀` as a toric variety over `Spec ℂ`, and its maps to the tori of the factors.
  set G : Over 𝐒 := (splitTorusOver 𝐒 (ULift.{0} (Fin X₀.rank))).X with hG
  set ψ0 : G ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank)).X :=
    (Grp.forget (Over 𝐒)).map (eTop X₀.rank).hom with hψ0
  set ψ1 : G ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin X₁.rank)).X :=
    ψ0 ≫ (Grp.forget (Over 𝐒)).map g₁.inv with hψ1
  set ψ2 : G ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin X₂.rank)).X :=
    ψ0 ≫ (Grp.forget (Over 𝐒)).map g₂.inv with hψ2
  haveI : IsIso ψ0 := by
    rw [hψ0]
    exact ((Grp.forget (Over 𝐒)).mapIso (eTop X₀.rank)).isIso_hom
  haveI : IsMonHom ψ0 := by
    rw [hψ0]
    exact inferInstanceAs (IsMonHom (eTop X₀.rank).hom.hom.hom)
  have hψ1' : ψ1 = (Grp.forget (Over 𝐒)).map ((eTop X₀.rank).hom ≫ g₁.inv) := by
    rw [hψ1, hψ0]
    exact (CategoryTheory.Functor.map_comp _ _ _).symm
  have hψ2' : ψ2 = (Grp.forget (Over 𝐒)).map ((eTop X₀.rank).hom ≫ g₂.inv) := by
    rw [hψ2, hψ0]
    exact (CategoryTheory.Functor.map_comp _ _ _).symm
  haveI : IsMonHom ψ1 := by
    rw [hψ1']
    exact inferInstanceAs (IsMonHom (((eTop X₀.rank).hom ≫ g₁.inv).hom.hom))
  haveI : IsMonHom ψ2 := by
    rw [hψ2']
    exact inferInstanceAs (IsMonHom (((eTop X₀.rank).hom ≫ g₂.inv).hom.hom))
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin X₁.rank)).X X₁.X := X₁.action
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin X₂.rank)).X X₂.X := X₂.action
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank)).X X₀.X := X₀.action
  letI : ModObj G X₁.X := Mod.scalarRestriction ψ1 X₁.X
  letI : ModObj G X₂.X := Mod.scalarRestriction ψ2 X₂.X
  letI hAct0 : ModObj G X₀.X := X₀.toToricVarietyOver.action
  have hγ0 : γ[G, X₀.X] =
      ((ψ0 ▷ X₀.X) ≫ γ[(TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank)).X, X₀.X]) :=
    toOver_smul X₀
  have hγ1 : γ[G, X₁.X] =
      ((ψ1 ▷ X₁.X) ≫ γ[(TauCeti.SplitTorus.groupScheme ℂ (Fin X₁.rank)).X, X₁.X]) :=
    Mod.scalarRestriction_smul ψ1 X₁.X
  have hγ2 : γ[G, X₂.X] =
      ((ψ2 ▷ X₂.X) ≫ γ[(TauCeti.SplitTorus.groupScheme ℂ (Fin X₂.rank)).X, X₂.X]) :=
    Mod.scalarRestriction_smul ψ2 X₂.X
  -- Equivariance of the two morphisms for the transported actions.
  have hfi1 : (Grp.forget (Over 𝐒)).map g₁.inv ≫ (Grp.forget (Over 𝐒)).map g₁.hom = 𝟙 _ := by
    simp only [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
  have hfi2 : (Grp.forget (Over 𝐒)).map g₂.inv ≫ (Grp.forget (Over 𝐒)).map g₂.hom = 𝟙 _ := by
    simp only [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
  have ht1 : γ[G, X₁.X] ≫ t₁ = (G ◁ t₁) ≫ γ[G, X₀.X] := by
    rw [hγ1, hγ0]
    exact equivariant_comp_scalar hψ1 hfi1 heq₁
  have ht2 : γ[G, X₂.X] ≫ t₂ = (G ◁ t₂) ≫ γ[G, X₀.X] := by
    rw [hγ2, hγ0]
    exact equivariant_comp_scalar hψ2 hfi2 heq₂
  haveI : IsModHom G t₁ := ⟨ht1⟩
  haveI : IsModHom G t₂ := ⟨ht2⟩
  -- The pullback in the slice category and its componentwise action.
  set πP : Limits.pullback t₁.left t₂.left ⟶ X₀.X.left :=
    Limits.pullback.fst t₁.left t₂.left ≫ t₁.left with hπP
  set Pover : Over 𝐒 := Over.mk (πP ≫ X₀.X.hom) with hPover
  set fstOver : Pover ⟶ X₁.X :=
    Over.homMk (Limits.pullback.fst t₁.left t₂.left) (by
      calc Limits.pullback.fst t₁.left t₂.left ≫ X₁.X.hom
          = Limits.pullback.fst t₁.left t₂.left ≫ (t₁.left ≫ X₀.X.hom) := by
            rw [Over.w t₁]
        _ = πP ≫ X₀.X.hom := by rw [hπP, Category.assoc]) with hfstOver
  set sndOver : Pover ⟶ X₂.X :=
    Over.homMk (Limits.pullback.snd t₁.left t₂.left) (by
      calc Limits.pullback.snd t₁.left t₂.left ≫ X₂.X.hom
          = Limits.pullback.snd t₁.left t₂.left ≫ (t₂.left ≫ X₀.X.hom) := by
            rw [Over.w t₂]
        _ = πP ≫ X₀.X.hom := by
            rw [hπP, Limits.pullback.condition, Category.assoc]) with hsndOver
  have sqP_sch : IsPullback (Limits.pullback.fst t₁.left t₂.left)
      (Limits.pullback.snd t₁.left t₂.left) t₁.left t₂.left :=
    ⟨⟨Limits.pullback.condition⟩, ⟨Limits.pullbackIsPullback t₁.left t₂.left⟩⟩
  have hsqP_w : fstOver ≫ t₁ = sndOver ≫ t₂ := by
    apply Over.OverMorphism.ext
    exact Limits.pullback.condition
  have sqP_over : IsPullback fstOver sndOver t₁ t₂ :=
    (Stacks.CategoryTheory.Over.isPullback_iff_left fstOver sndOver t₁ t₂ hsqP_w).mpr sqP_sch
  have hcomm : ((G ◁ fstOver) ≫ γ[G, X₁.X]) ≫ t₁ = ((G ◁ sndOver) ≫ γ[G, X₂.X]) ≫ t₂ := by
    calc ((G ◁ fstOver) ≫ γ[G, X₁.X]) ≫ t₁
        = (G ◁ (fstOver ≫ t₁)) ≫ γ[G, X₀.X] := by
          rw [Category.assoc (G ◁ fstOver) γ[G, X₁.X] t₁, ht1,
            ← Category.assoc (G ◁ fstOver) (G ◁ t₁) γ[G, X₀.X], ← whiskerLeft_comp]
      _ = ((G ◁ sndOver) ≫ γ[G, X₂.X]) ≫ t₂ := by
          rw [Category.assoc (G ◁ sndOver) γ[G, X₂.X] t₂, ht2,
            ← Category.assoc (G ◁ sndOver) (G ◁ t₂) γ[G, X₀.X], ← whiskerLeft_comp,
            sqP_over.w]
  set w : G ⊗ Pover ⟶ Pover :=
    sqP_over.lift ((G ◁ fstOver) ≫ γ[G, X₁.X]) ((G ◁ sndOver) ≫ γ[G, X₂.X]) hcomm with hw
  have hw_fst : w ≫ fstOver = (G ◁ fstOver) ≫ γ[G, X₁.X] := sqP_over.lift_fst _ _ _
  have hw_snd : w ≫ sndOver = (G ◁ sndOver) ≫ γ[G, X₂.X] := sqP_over.lift_snd _ _ _
  letI hActP : ModObj G Pover := modObj_pullback_lift_sqP sqP_over hcomm
  obtain ⟨hw1, hw2, hw0⟩ := isPullback_w_fst_snd sqP_over hcomm
  rw [← hw] at hw1 hw2 hw0
  -- The diagonal torus morphism as a morphism over `Spec ℂ`.
  have hfπ : f ≫ πP = X₀.embedding.left := by
    have h1 : (Grp.forget (Over 𝐒)).map g₁.inv ≫ (Grp.forget (Over 𝐒)).map g₁.hom = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    have e1 : (Grp.forget (Over 𝐒)).map g₁.inv ≫
        ((Grp.forget (Over 𝐒)).map g₁.hom ≫ X₀.embedding) = X₀.embedding :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ X₀.embedding) h1).trans (Category.id_comp _))
    have step1 : f ≫ πP = (f ≫ Limits.pullback.fst t₁.left t₂.left) ≫ t₁.left := by
      rw [hπP, Category.assoc]
    have step2 : ((Grp.forget (Over 𝐒)).map g₁.inv ≫ X₁.embedding ≫ t₁).left =
        X₀.embedding.left :=
      congrArg CommaMorphism.left
        ((congrArg ((Grp.forget (Over 𝐒)).map g₁.inv ≫ ·) hsq₁).trans e1)
    exact step1.trans ((congrArg (· ≫ t₁.left) hf₁).trans step2)
  set fOver : G ⟶ Pover := Over.homMk (ψ0.left ≫ f) (by
    calc (ψ0.left ≫ f) ≫ (πP ≫ X₀.X.hom)
        = ψ0.left ≫ (X₀.embedding.left ≫ X₀.X.hom) := by
          rw [Category.assoc ψ0.left f (πP ≫ X₀.X.hom),
            ← Category.assoc f πP X₀.X.hom, hfπ]
      _ = G.hom := by rw [Over.w X₀.embedding, Over.w ψ0]) with hfOver
  have hfOver_fst : fOver ≫ fstOver = ψ1 ≫ X₁.embedding := by
    apply Over.OverMorphism.ext
    show (ψ0.left ≫ f) ≫ Limits.pullback.fst t₁.left t₂.left =
      ψ1.left ≫ X₁.embedding.left
    calc (ψ0.left ≫ f) ≫ Limits.pullback.fst t₁.left t₂.left
        = ψ0.left ≫ (f ≫ Limits.pullback.fst t₁.left t₂.left) := Category.assoc _ _ _
      _ = ψ0.left ≫ (((Grp.forget (Over 𝐒)).map g₁.inv).left ≫ X₁.embedding.left) :=
          congrArg (ψ0.left ≫ ·) hf₁
      _ = (ψ0.left ≫ ((Grp.forget (Over 𝐒)).map g₁.inv).left) ≫ X₁.embedding.left :=
          (Category.assoc _ _ _).symm
      _ = ψ1.left ≫ X₁.embedding.left :=
          congrArg (· ≫ X₁.embedding.left) (congrArg CommaMorphism.left hψ1).symm
  have hfOver_snd : fOver ≫ sndOver = ψ2 ≫ X₂.embedding := by
    apply Over.OverMorphism.ext
    show (ψ0.left ≫ f) ≫ Limits.pullback.snd t₁.left t₂.left =
      ψ2.left ≫ X₂.embedding.left
    calc (ψ0.left ≫ f) ≫ Limits.pullback.snd t₁.left t₂.left
        = ψ0.left ≫ (f ≫ Limits.pullback.snd t₁.left t₂.left) := Category.assoc _ _ _
      _ = ψ0.left ≫ (((Grp.forget (Over 𝐒)).map g₂.inv).left ≫ X₂.embedding.left) :=
          congrArg (ψ0.left ≫ ·) hf₂
      _ = (ψ0.left ≫ ((Grp.forget (Over 𝐒)).map g₂.inv).left) ≫ X₂.embedding.left :=
          (Category.assoc _ _ _).symm
      _ = ψ2.left ≫ X₂.embedding.left :=
          congrArg (· ≫ X₂.embedding.left) (congrArg CommaMorphism.left hψ2).symm
  have hemb1 : (G ◁ (ψ1 ≫ X₁.embedding)) ≫ γ[G, X₁.X] = μ[G] ≫ (ψ1 ≫ X₁.embedding) := by
    rw [hγ1]
    exact smul_comp_embedding ψ1 X₁.embedding (ψ1 ≫ X₁.embedding) rfl
      X₁.action_extends_multiplication
  have hemb2 : (G ◁ (ψ2 ≫ X₂.embedding)) ≫ γ[G, X₂.X] = μ[G] ≫ (ψ2 ≫ X₂.embedding) := by
    rw [hγ2]
    exact smul_comp_embedding ψ2 X₂.embedding (ψ2 ≫ X₂.embedding) rfl
      X₂.action_extends_multiplication
  have heqw : (G ◁ fOver) ≫ w = μ[G] ≫ fOver := by
    refine sqP_over.hom_ext ?_ ?_
    · calc ((G ◁ fOver) ≫ w) ≫ fstOver
          = (G ◁ (ψ1 ≫ X₁.embedding)) ≫ γ[G, X₁.X] := by
            rw [Category.assoc (G ◁ fOver) w fstOver, hw_fst]
            simp only [← Category.assoc, ← whiskerLeft_comp, hfOver_fst]
        _ = (μ[G] ≫ fOver) ≫ fstOver := by
            rw [Category.assoc, hemb1, hfOver_fst]
    · calc ((G ◁ fOver) ≫ w) ≫ sndOver
          = (G ◁ (ψ2 ≫ X₂.embedding)) ≫ γ[G, X₂.X] := by
            rw [Category.assoc (G ◁ fOver) w sndOver, hw_snd]
            simp only [← Category.assoc, ← whiskerLeft_comp, hfOver_snd]
        _ = (μ[G] ≫ fOver) ≫ sndOver := by
            rw [Category.assoc, hemb2, hfOver_snd]
  letI : ModObj G G := ModObj.regular G
  have hγP : γ[G, Pover] = w := by
    show (modObj_pullback_lift_sqP sqP_over hcomm).smul = w
    rw [modObj_pullback_lift_sqP_smul, hw]
  haveI : IsModHom G fOver := ⟨by
    rw [hγP]
    show μ[G] ≫ fOver = (G ◁ fOver) ≫ w
    exact heqw.symm⟩
  -- Basic instances for the schemes in play.
  haveI : IsSeparated X₀.X.hom := X₀.separated
  haveI : LocallyOfFiniteType X₀.X.hom := X₀.locallyOfFiniteType
  haveI : QuasiCompact X₀.X.hom := X₀.quasiCompact
  haveI : IsOpenImmersion X₀.embedding.left := X₀.embedding_isOpenImmersion
  haveI : IsOpenImmersion X₁.embedding.left := X₁.embedding_isOpenImmersion
  haveI : IsOpenImmersion X₂.embedding.left := X₂.embedding_isOpenImmersion
  -- The action on the pullback and the second projection are smooth.
  have hTsm : Smooth G.hom := smooth_splitTorusOver X₀.rank
  haveI : Smooth G.hom := hTsm
  haveI hGint : IsIntegral G.left := by
    haveI : IsIntegral X₀.X.left := X₀.integral
    haveI : Nonempty (TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank)).X.left :=
      ⟨(1 : 𝟙_ (Over 𝐒) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank)).X).left
        (IsLocalRing.closedPoint ℂ)⟩
    have hT0 : IsIntegral (TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank)).X.left :=
      isIntegral_of_isOpenImmersion X₀.embedding.left
    haveI : Nonempty G.left :=
      ⟨(1 : 𝟙_ (Over 𝐒) ⟶ G).left (IsLocalRing.closedPoint ℂ)⟩
    exact isIntegral_of_isOpenImmersion ψ0.left
  haveI hGnorm : TauCeti.AlgebraicGeometry.IsNormalScheme G.left :=
    HodgeAtoms.Stack.isNormalScheme_of_smooth_over_field G.hom
  have hsnd_smooth : Smooth (snd G Pover).left := by
    rw [Over.snd_left]
    infer_instance
  haveI : IsIso ψ0.left := inferInstance
  haveI : QuasiCompact fOver.left := by
    have h : fOver.left = ψ0.left ≫ f := rfl
    rw [h]
    infer_instance
  haveI : QuasiSeparated fOver.left := by
    have h : fOver.left = ψ0.left ≫ f := rfl
    rw [h]
    infer_instance

  -- The action square and the second projection square for the torus morphism.
  have sqf1 : IsPullback μ[G] (G ◁ fOver) fOver w := by
    have h := (equivariant_smul_square_over (G := G) fOver).flip
    rwa [show γ[G, G] = μ[G] from rfl, hγP] at h
  have sqf2 : IsPullback (snd G G) (G ◁ fOver) fOver (snd G Pover) :=
    isPullback_snd_right fOver
  haveI : QuasiCompact (G ◁ fOver).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact)
      (isPullback_left_of_over sqf2) ‹QuasiCompact fOver.left›
  haveI : QuasiSeparated (G ◁ fOver).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiSeparated)
      (isPullback_left_of_over sqf2) ‹QuasiSeparated fOver.left›
  -- The diagonal morphism as a morphism over `X₀`, and the two squares over it.
  let πO : Pover ⟶ X₀.X := Over.homMk πP rfl
  have hπO_left : πO.left = πP := rfl
  have hw0' : IsPullback w (G ◁ πO) πO γ[G, X₀.X] := by
    have h : (fstOver ≫ t₁ : Pover ⟶ X₀.X) = πO := Over.OverMorphism.ext rfl
    rwa [h] at hw0
  have hsq1 : IsPullback w.left (G ◁ πO).left πP γ[G, X₀.X].left := by
    have h := isPullback_left_of_over hw0'
    rwa [hπO_left] at h
  have hsq2 : IsPullback (snd G Pover).left (G ◁ πO).left πP (snd G X₀.X).left := by
    have h := isPullback_left_of_over (isPullback_snd_right (C := Over 𝐒) (G := G) πO)
    rwa [hπO_left] at h
  have hw_smooth : Smooth w.left := by
    rw [← hγP]
    have hsh : γ[G, Pover] =
        (lift (fst G Pover) (fst G Pover • snd G Pover)) ≫ snd G Pover := by
      simp [Hom.smul_def]
    rw [hsh, Over.comp_left]
    haveI : IsIso (lift (fst G Pover) (fst G Pover • snd G Pover)) := by
      refine ⟨lift (fst G Pover) ((fst G Pover)⁻¹ • snd G Pover), ?_, ?_⟩
      · ext <;> simp [ModObj.comp_smul, smul_smul, GrpObj.comp_inv]
      · ext <;> simp [ModObj.comp_smul, smul_smul]
    haveI : Smooth (snd G Pover).left := hsnd_smooth
    infer_instance
  -- The two pullback squares over the action and over the second projection.
  have hnorm := isPullback_normalizationMap_comp_of_smooth_paste
    (f := fOver.left) (πP := πP)
    (w₁ := w.left) (w₂ := (snd G Pover).left)
    (v := (G ◁ πO).left) (u₁ := γ[G, X₀.X].left) (u₂ := (snd G X₀.X).left)
    (a₁ := μ[G].left) (a₂ := (snd G G).left) (p := (G ◁ fOver).left)
    (isPullback_left_of_over sqf1) (isPullback_left_of_over sqf2) hsq1 hsq2
  obtain ⟨hLa, hLq⟩ := hnorm
  -- The normalization of the torus morphism is integral and normal.
  haveI hsepP : IsSeparated Pover.hom := by
    show IsSeparated (πP ≫ X₀.X.hom)
    infer_instance
  haveI hlfP : LocallyOfFiniteType Pover.hom := by
    show LocallyOfFiniteType (πP ≫ X₀.X.hom)
    infer_instance
  haveI hqcP : QuasiCompact Pover.hom := by
    show QuasiCompact (πP ≫ X₀.X.hom)
    infer_instance
  haveI himm : IsImmersion fOver.left := by
    have hcomp : fOver.left ≫ πP = ψ0.left ≫ X₀.embedding.left := by
      rw [show fOver.left = ψ0.left ≫ f from rfl, Category.assoc, hfπ]
    have h : IsImmersion (fOver.left ≫ πP) := by
      rw [hcomp]
      infer_instance
    exact IsImmersion.of_comp fOver.left πP
  obtain ⟨hZint, hZnorm, hZfin, hZtoOI, hZtoDense⟩ :=
    normalization_immersion_props (t := G.hom) (p := Pover.hom) (f := fOver.left) (hf := by
      show fOver.left ≫ Pover.hom = G.hom
      calc fOver.left ≫ Pover.hom
          = (ψ0.left ≫ f) ≫ πP ≫ X₀.X.hom := rfl
        _ = ψ0.left ≫ (f ≫ πP) ≫ X₀.X.hom := by simp only [Category.assoc]
        _ = ψ0.left ≫ X₀.embedding.left ≫ X₀.X.hom := by rw [hfπ]
        _ = ψ0.left ≫ (TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank)).X.hom := by
            rw [Over.w X₀.embedding]
        _ = G.hom := Over.w ψ0)
  haveI := hZint
  haveI := hZnorm
  -- The torus of `X₀` in the two embeddings.
  have hRrange : Set.range X₀.toToricVarietyOver.embedding.left = Set.range X₀.embedding.left :=
    range_embedding_toToricVarietyOver X₀
  have hR : (X₀.embedding.left.opensRange : Set X₀.X.left) =
      Set.range X₀.toToricVarietyOver.embedding.left := by
    rw [hRrange]
    rfl
  -- The two torus maps are isomorphisms over the torus of `X₀`.
  have hIso₁ : IsIso (t₁.left ∣_ X₀.embedding.left.opensRange) :=
    (isIso_toric_restrict_range t₁ g₁.hom hsq₁).1
  have hIso₂ : IsIso (t₂.left ∣_ X₀.embedding.left.opensRange) :=
    (isIso_toric_restrict_range t₂ g₂.hom hsq₂).1
  -- The pullback over `X₀` is an isomorphism over the torus.
  have hπP_iso : IsIso (πP ∣_ X₀.embedding.left.opensRange) := by
    have h : πP = Limits.pullback.fst t₁.left t₂.left ≫ t₁.left := hπP
    rw [h, morphismRestrict_comp]
    have hfst : IsIso ((Limits.pullback.fst t₁.left t₂.left) ∣_
        (t₁.left ⁻¹ᵁ X₀.embedding.left.opensRange)) := by
      haveI := hIso₂
      exact Stacks.isIso_morphismRestrict_of_isPullback sqP_sch.flip
        X₀.embedding.left.opensRange
    exact CategoryTheory.IsIso.comp_isIso' hfst hIso₁
  haveI h1 : IsAffineHom fOver.left.fromNormalization := inferInstance
  haveI h2 : IsSeparated fOver.left.fromNormalization :=
    IsSeparated.of_isAffineHom (f := fOver.left.fromNormalization)
  -- `fromNormalization` is an isomorphism over the preimage of the torus.
  have hfrom_iso : IsIso (fOver.left.fromNormalization ∣_ (πP ⁻¹ᵁ X₀.embedding.left.opensRange)) := by
    set W : Pover.left.Opens := πP ⁻¹ᵁ X₀.embedding.left.opensRange with hW
    have hcompπ : fOver.left ≫ πP = ψ0.left ≫ X₀.embedding.left := by
      rw [show fOver.left = ψ0.left ≫ f from rfl, Category.assoc, hfπ]
    have hrange : Set.range fOver.left.toNormalization ⊆
        Set.range (fOver.left.fromNormalization ⁻¹ᵁ W).ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change fOver.left.fromNormalization (fOver.left.toNormalization x) ∈ W
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
      change πP (fOver.left x) ∈ (X₀.embedding.left.opensRange : Set X₀.X.left)
      exact ⟨ψ0.left x, (congrArg (fun k : G.left ⟶ X₀.X.left => k x) hcompπ).symm⟩
    let j : G.left ⟶ (fOver.left.fromNormalization ⁻¹ᵁ W).toScheme :=
      IsOpenImmersion.lift (fOver.left.fromNormalization ⁻¹ᵁ W).ι
        fOver.left.toNormalization hrange
    have hj : j ≫ (fOver.left.fromNormalization ⁻¹ᵁ W).ι = fOver.left.toNormalization :=
      IsOpenImmersion.lift_fac _ _ _
    let e' : (TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank)).X.left ≅
        X₀.embedding.left.opensRange.toScheme :=
      IsOpenImmersion.isoOfRangeEq X₀.embedding.left X₀.embedding.left.opensRange.ι (by
        rw [Scheme.Opens.range_ι]; rfl)
    have he' : e'.hom ≫ X₀.embedding.left.opensRange.ι = X₀.embedding.left :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have hkey : (j ≫ (fOver.left.fromNormalization ∣_ W)) ≫
        (πP ∣_ X₀.embedding.left.opensRange) = ψ0.left ≫ e'.hom := by
      apply (cancel_mono X₀.embedding.left.opensRange.ι).mp
      calc (((j ≫ (fOver.left.fromNormalization ∣_ W)) ≫
            (πP ∣_ X₀.embedding.left.opensRange)) ≫ X₀.embedding.left.opensRange.ι)
          = j ≫ ((fOver.left.fromNormalization ∣_ W) ≫
              ((πP ∣_ X₀.embedding.left.opensRange) ≫ X₀.embedding.left.opensRange.ι)) := by
            rw [Category.assoc, Category.assoc]
        _ = j ≫ ((fOver.left.fromNormalization ∣_ W) ≫ (W.ι ≫ πP)) := by
            rw [morphismRestrict_ι πP X₀.embedding.left.opensRange]
        _ = j ≫ ((fOver.left.fromNormalization ⁻¹ᵁ W).ι ≫ (fOver.left.fromNormalization ≫ πP)) := by
            rw [← Category.assoc (fOver.left.fromNormalization ∣_ W) W.ι πP,
              morphismRestrict_ι fOver.left.fromNormalization W, Category.assoc]
        _ = (j ≫ (fOver.left.fromNormalization ⁻¹ᵁ W).ι) ≫
              (fOver.left.fromNormalization ≫ πP) := by
            rw [← Category.assoc]
        _ = fOver.left.toNormalization ≫ (fOver.left.fromNormalization ≫ πP) := by
            rw [hj]
        _ = (fOver.left.toNormalization ≫ fOver.left.fromNormalization) ≫ πP := by
            rw [Category.assoc]
        _ = fOver.left ≫ πP := by
            rw [Scheme.Hom.toNormalization_fromNormalization]
        _ = ψ0.left ≫ X₀.embedding.left := hcompπ
        _ = (ψ0.left ≫ e'.hom) ≫ X₀.embedding.left.opensRange.ι := by
            rw [Category.assoc, he']
    haveI : IsIso ((j ≫ (fOver.left.fromNormalization ∣_ W)) ≫
        (πP ∣_ X₀.embedding.left.opensRange)) := by
      rw [hkey]
      exact CategoryTheory.IsIso.comp_isIso' ‹IsIso ψ0.left› e'.isIso_hom
    haveI : IsIso (j ≫ (fOver.left.fromNormalization ∣_ W)) :=
      IsIso.of_isIso_comp_right _ (πP ∣_ X₀.embedding.left.opensRange)
    haveI : IsDominant j := by
      haveI : IsDominant fOver.left.toNormalization := ⟨hZtoDense⟩
      exact IsDominant.of_comp_of_isOpenImmersion j
        (fOver.left.fromNormalization ⁻¹ᵁ W).ι
    haveI : IsSeparated (fOver.left.fromNormalization ∣_ W) := by
      haveI h : IsSeparated ((fOver.left.fromNormalization ∣_ W) ≫ W.ι) := by
        rw [morphismRestrict_ι fOver.left.fromNormalization W]
        infer_instance
      exact IsSeparated.of_comp (f := fOver.left.fromNormalization ∣_ W) (g := W.ι)
    haveI : IsReduced (fOver.left.fromNormalization ⁻¹ᵁ W).toScheme := by
      haveI : TauCeti.AlgebraicGeometry.IsNormalScheme
          (fOver.left.fromNormalization ⁻¹ᵁ W).toScheme :=
        TauCeti.AlgebraicGeometry.IsNormalScheme.of_isOpenImmersion
          (fOver.left.fromNormalization ⁻¹ᵁ W).ι
      infer_instance
    exact isIso_of_dominant_section j (fOver.left.fromNormalization ∣_ W)
  -- Hence the projection from the normalization is an isomorphism over the torus.
  haveI hπ0_iso : IsIso ((fOver.left.fromNormalization ≫ πP) ∣_ X₀.embedding.left.opensRange) := by
    rw [morphismRestrict_comp]
    exact CategoryTheory.IsIso.comp_isIso' hfrom_iso hπP_iso
  haveI h3 : IsSeparated πP := inferInstance
  -- The projection from the normalization to `X₀`.
  haveI hπ0sep : IsSeparated (fOver.left.fromNormalization ≫ πP) :=
    MorphismProperty.comp_mem (W := @IsSeparated) fOver.left.fromNormalization πP h2 h3
  haveI hπ0lft : LocallyOfFiniteType (fOver.left.fromNormalization ≫ πP) := inferInstance
  haveI hπ0qc : QuasiCompact (fOver.left.fromNormalization ≫ πP) := inferInstance
  haveI hπ0is : IsIso ((fOver.left.fromNormalization ≫ πP) ∣_ X₀.embedding.left.opensRange) :=
    hπ0_iso
  -- Build the toric variety from the pullback squares.
  obtain ⟨Y, i, ρ, gg, hgg, hρl, hρe, hρa, hρr⟩ :=
    @ToricVarietyOver.exists_of_isPullback X₀.toToricVarietyOver fOver.left.normalization
      (fOver.left.fromNormalization ≫ πP) hπ0sep hπ0lft hπ0qc hZint hZnorm
      X₀.embedding.left.opensRange hR hπ0is
      ((G ◁ fOver).left.normalization)
      ((G ◁ fOver).left.fromNormalization ≫ (G ◁ πO).left) _ _ hLa hLq
  -- The torus isomorphisms and the identification of the two normalizations.
  obtain ⟨eY, hY1, hY2⟩ := Y.exists_toComplex_torusIso
  obtain ⟨E, hE, hEto⟩ := normalizationIso_of_square_iso' fOver.left f (asIso ψ0.left) (Iso.refl Pover.left) (by rfl)
  let X : ToricVariety := Y.toComplex
  let gg' : splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank)) ⟶
      splitTorusOver 𝐒 (ULift.{0} (Fin X₀.rank)) := gg
  haveI hgg' : IsIso gg' := hgg
  let β := eY.trans ((asIso gg').trans (eTop X₀.rank))
  let e : X.X.left ≅ f.normalization := i.trans E
  have he_norm : e.hom ≫ f.fromNormalization = i.hom ≫ fOver.left.fromNormalization := by
    show (i.hom ≫ E.hom) ≫ f.fromNormalization = i.hom ≫ fOver.left.fromNormalization
    rw [Category.assoc, hE, Iso.refl_hom, Category.comp_id]
  -- The two morphisms to the factors.
  have hρl' : ρ.left = i.hom ≫ fOver.left.fromNormalization ≫ πP := hρl
  let s₁ : X.X ⟶ X₁.X := Over.homMk
    (e.hom ≫ f.fromNormalization ≫ Limits.pullback.fst t₁.left t₂.left) (by
      show (e.hom ≫ f.fromNormalization ≫ Limits.pullback.fst t₁.left t₂.left) ≫ X₁.X.hom
        = Y.X.hom
      have h1 : (e.hom ≫ f.fromNormalization ≫ Limits.pullback.fst t₁.left t₂.left) ≫
          t₁.left = ρ.left := by
        have h : (e.hom ≫ f.fromNormalization ≫ Limits.pullback.fst t₁.left t₂.left) ≫
            t₁.left = e.hom ≫ f.fromNormalization ≫ πP := by
          simp only [Category.assoc, hπP]
        rw [h]
        show (e.hom ≫ f.fromNormalization) ≫ πP = ρ.left
        rw [he_norm]
        exact hρl'.symm
      rw [← Over.w t₁, ← Category.assoc, h1]
      exact Over.w ρ)
  let s₂ : X.X ⟶ X₂.X := Over.homMk
    (e.hom ≫ f.fromNormalization ≫ Limits.pullback.snd t₁.left t₂.left) (by
      show (e.hom ≫ f.fromNormalization ≫ Limits.pullback.snd t₁.left t₂.left) ≫ X₂.X.hom
        = Y.X.hom
      have h2 : (e.hom ≫ f.fromNormalization ≫ Limits.pullback.snd t₁.left t₂.left) ≫
          t₂.left = ρ.left := by
        have h : (e.hom ≫ f.fromNormalization ≫ Limits.pullback.snd t₁.left t₂.left) ≫
            t₂.left = e.hom ≫ f.fromNormalization ≫ πP := by
          simp only [Category.assoc]
          rw [show Limits.pullback.snd t₁.left t₂.left ≫ t₂.left =
              Limits.pullback.fst t₁.left t₂.left ≫ t₁.left from Limits.pullback.condition.symm]
        rw [h]
        show (e.hom ≫ f.fromNormalization) ≫ πP = ρ.left
        rw [he_norm]
        exact hρl'.symm
      rw [← Over.w t₂, ← Category.assoc, h2]
      exact Over.w ρ)
  haveI := hπP_iso
  have hsquare : X.embedding.left ≫ e.hom =
      ((Grp.forget (Over 𝐒)).map β.hom).left ≫ f.toNormalization := by
    have hY1' : X.embedding.left = eY.hom.hom.hom.left ≫ Y.embedding.left :=
      congrArg CommaMorphism.left hY1
    have hto' : X₀.toToricVarietyOver.embedding =
        (eTop X₀.rank).hom.hom.hom ≫ X₀.embedding := by
      rw [toOver_embedding]
      rfl
    have hρe' : Y.embedding ≫ ρ = gg.hom.hom ≫ X₀.toToricVarietyOver.embedding := hρe
    have hρleft : Y.embedding.left ≫ ρ.left =
        gg'.hom.hom.left ≫ (eTop X₀.rank).hom.hom.hom.left ≫ X₀.embedding.left :=
      congrArg CommaMorphism.left (hρe'.trans (congrArg (gg.hom.hom ≫ ·) hto'))
    have hβ' : ((Grp.forget (Over 𝐒)).map β.hom).left =
        eY.hom.hom.hom.left ≫ gg'.hom.hom.left ≫ (eTop X₀.rank).hom.hom.hom.left := rfl
    have hEto'' : fOver.left.toNormalization ≫ E.hom =
        (eTop X₀.rank).hom.hom.hom.left ≫ f.toNormalization := hEto
    have hred : Y.embedding.left ≫ i.hom = gg'.hom.hom.left ≫ fOver.left.toNormalization := by
      have hcompL : (Y.embedding.left ≫ i.hom) ≫ (fOver.left.fromNormalization ≫ πP) =
          gg'.hom.hom.left ≫ (eTop X₀.rank).hom.hom.hom.left ≫ X₀.embedding.left :=
        (Category.assoc _ _ _).trans
          ((congrArg (Y.embedding.left ≫ ·) hρl'.symm).trans hρleft)
      have hfOverπ : fOver.left ≫ πP = (eTop X₀.rank).hom.hom.hom.left ≫ X₀.embedding.left :=
        (Category.assoc _ _ _).trans (congrArg (ψ0.left ≫ ·) hfπ)
      have hcompR : (gg'.hom.hom.left ≫ fOver.left.toNormalization) ≫
          (fOver.left.fromNormalization ≫ πP) =
          gg'.hom.hom.left ≫ (eTop X₀.rank).hom.hom.hom.left ≫ X₀.embedding.left :=
        (Category.assoc _ _ _).trans (congrArg (gg'.hom.hom.left ≫ ·)
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ πP)
              (Scheme.Hom.toNormalization_fromNormalization fOver.left)).trans hfOverπ)))
      haveI hTYred : IsReduced (HodgeAtoms.splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank))).X.left := by
        have hsm : Smooth (HodgeAtoms.splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank))).X.hom :=
          smooth_splitTorusOver Y.rank
        exact (HodgeAtoms.splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank))).X.hom.isReduced_of_smooth
      refine eq_of_comp_eq_of_dense (fOver.left.fromNormalization ≫ πP)
        X₀.embedding.left.opensRange
        (Y.embedding.left ≫ i.hom)
        (gg'.hom.hom.left ≫ fOver.left.toNormalization) (hcompL.trans hcompR.symm) ?_
      have hpre : (((Y.embedding.left ≫ i.hom) ≫
          (fOver.left.fromNormalization ≫ πP)) ⁻¹ᵁ X₀.embedding.left.opensRange) = ⊤ := by
        rw [hcompL]
        ext x
        exact ⟨fun _ => trivial, fun _ => ⟨(gg'.hom.hom.left ≫
          (eTop X₀.rank).hom.hom.hom.left) x, rfl⟩⟩
      rw [hpre]
      exact dense_univ
    have key : (Y.embedding.left ≫ i.hom) ≫ E.hom =
        (gg'.hom.hom.left ≫ (eTop X₀.rank).hom.hom.hom.left) ≫ f.toNormalization :=
      (congrArg (· ≫ E.hom) hred).trans ((Category.assoc _ _ _).trans
        ((congrArg (gg'.hom.hom.left ≫ ·) hEto'').trans (Category.assoc _ _ _).symm))
    refine (congrArg (· ≫ e.hom) hY1').trans ?_
    exact (Category.assoc _ _ _).trans
      ((congrArg (eY.hom.hom.hom.left ≫ ·) ((Category.assoc _ _ _).symm.trans key)).trans
        (Category.assoc _ _ _).symm)
  -- `s₁` and `s₂` are toric morphisms.
  have htor : ∀ {Z : Scheme} (p : Limits.pullback t₁.left t₂.left ⟶ Z)
      (q : (TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank)).X.left ⟶ Z), f ≫ p = q →
      X.embedding.left ≫ (e.hom ≫ f.fromNormalization ≫ p) =
        ((Grp.forget (Over 𝐒)).map β.hom).left ≫ q := by
    intro Z p q hpq
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (f.fromNormalization ≫ p)) hsquare).trans ?_
    refine (Category.assoc _ _ _).trans
      (congrArg (((Grp.forget (Over 𝐒)).map β.hom).left ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ p) (Scheme.Hom.toNormalization_fromNormalization f)).trans hpq)
  have hsq₁' : X.embedding ≫ s₁ =
      (Grp.forget (Over 𝐒)).map (β.hom ≫ g₁.inv) ≫ X₁.embedding := by
    apply Over.OverMorphism.ext
    exact (htor _ _ hf₁).trans (Category.assoc _ _ _).symm
  have hsq₂' : X.embedding ≫ s₂ =
      (Grp.forget (Over 𝐒)).map (β.hom ≫ g₂.inv) ≫ X₂.embedding := by
    apply Over.OverMorphism.ext
    exact (htor _ _ hf₂).trans (Category.assoc _ _ _).symm
  refine ⟨X, β, e, s₁, s₂, rfl, rfl, hsquare,
    isToricMorphism_of_embedding s₁ (β.hom ≫ g₁.inv) hsq₁',
    isToricMorphism_of_embedding s₂ (β.hom ≫ g₂.inv) hsq₂', ?_⟩
  · intro _ _
    constructor
    · show IsProper (e.hom ≫ f.fromNormalization ≫ Limits.pullback.fst t₁.left t₂.left)
      have h : e.hom ≫ f.fromNormalization ≫ Limits.pullback.fst t₁.left t₂.left
          = i.hom ≫ fOver.left.fromNormalization ≫ Limits.pullback.fst t₁.left t₂.left := by
        rw [← Category.assoc e.hom, he_norm]
        rfl
      rw [h]
      have hzf : IsProper fOver.left.fromNormalization :=
        (IsFinite.iff_isProper_and_isAffineHom).mp hZfin |>.1
      have hzfst : IsProper (Limits.pullback.fst t₁.left t₂.left) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sqP_sch.flip
          (inferInstance : IsProper t₂.left)
      have h2 : IsProper
          (fOver.left.fromNormalization ≫ Limits.pullback.fst t₁.left t₂.left) :=
        MorphismProperty.comp_mem (W := @IsProper) _ _ hzf hzfst
      exact MorphismProperty.comp_mem (W := @IsProper) _ _ (inferInstance : IsProper i.hom) h2
    · show IsProper (e.hom ≫ f.fromNormalization ≫ Limits.pullback.snd t₁.left t₂.left)
      have h : e.hom ≫ f.fromNormalization ≫ Limits.pullback.snd t₁.left t₂.left
          = i.hom ≫ fOver.left.fromNormalization ≫ Limits.pullback.snd t₁.left t₂.left := by
        rw [← Category.assoc e.hom, he_norm]
        rfl
      rw [h]
      have hzf : IsProper fOver.left.fromNormalization :=
        (IsFinite.iff_isProper_and_isAffineHom).mp hZfin |>.1
      have hzfst : IsProper (Limits.pullback.snd t₁.left t₂.left) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sqP_sch
          (inferInstance : IsProper t₁.left)
      have h2 : IsProper
          (fOver.left.fromNormalization ≫ Limits.pullback.snd t₁.left t₂.left) :=
        MorphismProperty.comp_mem (W := @IsProper) _ _ hzf hzfst
      exact MorphismProperty.comp_mem (W := @IsProper) _ _ (inferInstance : IsProper i.hom) h2

end HodgeAtoms
