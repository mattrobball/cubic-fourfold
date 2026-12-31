module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals
public import HodgeAtoms.Nodes.Concepts.AkmwBalancedTorificIdeal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideal_exists_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_character_ideal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.weight_generators.open_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.weight_generators.action_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.blowup_quotient.semi_invariant_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.geometric_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.quotient_descent

/-!
# Per-factor weight spanning on affine preimages

For each affine open `U` of the good quotient `Q` and each character index `j`, the chosen
`c_j`-torific factor ideal on `q⁻¹U` is spanned by its weight-`c_j` semi-invariant sections
for the restricted `G_m`-action (AKMW toric charts, TeX lines 1910-1940).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

section
variable {K : Type} [Field K] [_root_.IsAlgClosed K] [_root_.CharZero K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K)

/-- Per-factor weight spanning: on each affine preimage `q⁻¹U`, the `c_j`-torific factor
ideal is spanned by its weight-`c_j` semi-invariant sections for the restricted
`G_m`-action, where semi-invariance is the equality of the action pullback with the
character multiple of the projection pullback on `G_m × B`. -/
@[blueprint "leaf2_factor_weight_spanning"]
theorem leaf2Factor_weightSpanning
    {B : Scheme} (b : B ⟶ 𝐒)
    [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    [Smooth b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (cob : BirationalCobordism b normal x₁ x₂ φ hφ)
    (hQE :
      let (_, _, _, _, _, _, _, _, _, _, precedes) :=
        (OrbitLimits.construction b normal).val
      letI := ClosedPointAction.action b
      ∀ F₁ F₂ : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints B)),
        ¬ precedes F₁ F₂)
    (Q : Over 𝐒)
    [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom]
    (pi : Over.mk b ⟶ Q)
    (hpi :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      actB.smul ≫ pi = snd 𝐆ₘ (Over.mk b) ≫ pi)
    (hpi_good :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      affineGoodQuotient 𝐆ₘ (Over.mk b) Q actB pi hpi)
    (hloc :
      letI : IsIntegral (Over.mk b).left := ‹_›
      letI : IsSeparated (Over.mk b).hom := ‹_›
      letI : LocallyOfFiniteType (Over.mk b).hom := ‹_›
      letI : QuasiCompact (Over.mk b).hom := ‹_›
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      locallyToricGmAction K (Over.mk b) actB Q pi hpi hpi_good)
    (n : ℕ) (c : Fin n → ℤ)
    (_hc : (torificIdeals K).2.2.1 B b n c) :
    let q : B ⟶ Q.left := pi.left
    have hq : IsAffineHom q := hpi_good.1
    let preimage : Q.left.affineOpens → B.affineOpens :=
      fun U => ⟨q ⁻¹ᵁ U.1, U.2.preimage q⟩
    let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
      (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
        (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
          (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
    let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
    let P : Scheme := (𝐆ₘ ⊗ Over.mk b).left
    let actPull : ∀ U : Q.left.affineOpens,
        Γ(B, q ⁻¹ᵁ U.1) →+* Γ(P, (snd 𝐆ₘ (Over.mk b)).left ⁻¹ᵁ (q ⁻¹ᵁ U.1)) := fun U =>
      ((((TopCat.Sheaf.pushforward CommRingCat pi.left.base).map
        (⟨actB.smul.left.c⟩ : B.sheaf ⟶
          (TopCat.Sheaf.pushforward CommRingCat actB.smul.left.base).obj
            P.sheaf) ≫
        eqToHom (congrArg (fun f : P ⟶ Q.left =>
          (TopCat.Sheaf.pushforward CommRingCat f.base).obj P.sheaf)
          (congrArg Over.Hom.left hpi))).hom.app (.op U.1))).hom
    let sndPull : ∀ U : Q.left.affineOpens,
        Γ(B, q ⁻¹ᵁ U.1) →+* Γ(P, (snd 𝐆ₘ (Over.mk b)).left ⁻¹ᵁ (q ⁻¹ᵁ U.1)) := fun U =>
      (((TopCat.Sheaf.pushforward CommRingCat pi.left.base).map
        (⟨(snd 𝐆ₘ (Over.mk b)).left.c⟩ : B.sheaf ⟶
          (TopCat.Sheaf.pushforward CommRingCat (snd 𝐆ₘ (Over.mk b)).left.base).obj
            P.sheaf)).hom.app (.op U.1)).hom
    let coordUnit : Γ(𝐆ₘ.left, ⊤)ˣ :=
      TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsAlgΓMulEquiv 𝐆ₘ
        (𝟙 _)
    let χ : ∀ U : Q.left.affineOpens, ℤ → Γ(P, (snd 𝐆ₘ (Over.mk b)).left ⁻¹ᵁ (q ⁻¹ᵁ U.1)) :=
      fun U k =>
        P.presheaf.map ((snd 𝐆ₘ (Over.mk b)).left ⁻¹ᵁ (q ⁻¹ᵁ U.1)).leTop.op
          ((fst 𝐆ₘ (Over.mk b)).left.appTop.hom ((coordUnit ^ k).val))
    ∀ (U : Q.left.affineOpens) (j : Fin n),
      ((torificIdeals K).2.1 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc
        (c j)).ideal (preimage U) =
        Ideal.span {s | s ∈ ((torificIdeals K).2.1 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi
          hpi hpi_good hloc (c j)).ideal (preimage U) ∧
          actPull U s = χ U (c j) * sndPull U s} := by
  intro q hq preimage gmToSplit actB P actPull sndPull coordUnit χ U j
  have hinv : γ[𝐆, Over.mk b] ≫ pi = snd 𝐆 (Over.mk b) ≫ pi :=
    invariant_of_gmToSplit pi hpi
  have hst := stable_preimage_of_invariant b Q pi hinv U.1
  let O : B.Opens := q ⁻¹ᵁ U.1
  have hOaff : IsAffineOpen O := U.2.preimage q
  let actO : ModObj 𝐆 (Over.mk (O.ι ≫ b)) := ClosedPointAction.openAction b O hst
  have hO₁ := ClosedPointAction.openAction_equivariant b O hst
  let iO : Over.mk (O.ι ≫ b) ⟶ Over.mk b := Over.homMk O.ι rfl
  let actO' : ModObj 𝐆ₘ (Over.mk (O.ι ≫ b)) :=
    Mod.scalarRestriction gmToSplit (Over.mk (O.ι ≫ b))
  have hO₂ : IsModHom 𝐆ₘ iO := Mod.scalarRestriction_hom gmToSplit _ _ _
  have htop : ⊤ ≤ O.ι ⁻¹ᵁ O := (Scheme.Opens.ι_preimage_self O).symm.le
  have hO₃ : IsOpenImmersion iO.left := inferInstanceAs (IsOpenImmersion O.ι)
  have : IsAffine (Over.mk (O.ι ≫ b)).left := hOaff
  set Jc := (torificIdeals K).2.1 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc
    (c j) with hJcdef
  have hJspec := (Classical.choose_spec
    (torific_ideal_exists_unique b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc
      (c j)).exists).2
  have hJeq : Jc.comap (γ[𝐆, Over.mk b]).left = Jc.comap (snd 𝐆 (Over.mk b)).left :=
    hJspec.1
  have hJstalk : ∀ p : closedPoints B,
      p.val ∉ ⋃ (q : closedPoints B)
        (_ : ¬ IsClosed (Set.range (ClosedPointAction.orbit b q).left)),
        Set.range (ClosedPointAction.orbit b q).left →
      Jc.stalkIdeal p.val = torificStalkCharacterIdeal b p (c j) := fun p hp =>
    (hJspec.2 p hp).trans (torificStalkCharacterIdeal_eq_span b p (c j)).symm
  have hStep1 := ideal_map_eq_span_weight b normal Q pi hinv hJeq (c j) hJstalk U.1 hOaff
    (Over.mk (O.ι ≫ b)) iO hO₂ O.ι_image_top htop
  have hbij : Function.Bijective (iO.left.appLE O ⊤ htop).hom :=
    appLE_bijective_of_isOpenImmersion iO.left htop
      (fun x hx => ⟨⟨x, hx⟩, trivial, rfl⟩)
  have e : actB.smul.left ≫ q = (snd 𝐆ₘ (Over.mk b)).left ≫ q :=
    congrArg Over.Hom.left hpi
  have eO : actB.smul.left ⁻¹ᵁ O = (snd 𝐆ₘ (Over.mk b)).left ⁻¹ᵁ O := by
    ext x
    change q (actB.smul.left x) ∈ U.1 ↔ q ((snd 𝐆ₘ (Over.mk b)).left x) ∈ U.1
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, e]
  have hle : (snd 𝐆ₘ (Over.mk b)).left ⁻¹ᵁ O ≤ actB.smul.left ⁻¹ᵁ O := eO.ge
  have hact : ∀ s : Γ(B, O), actPull U s =
      actB.smul.left.appLE O ((snd 𝐆ₘ (Over.mk b)).left ⁻¹ᵁ O) hle s := by
    intro s
    have eqToHom_hom : ∀ {X Y : TopCat.Sheaf CommRingCat Q.left.toPresheafedSpace.carrier}
        (e : X = Y), (eqToHom e).hom = eqToHom (congrArg (fun F => F.obj) e) := by
      intro X Y e
      cases e
      rfl
    have eqToHom_app : ∀ {X Y : TopCat.Presheaf CommRingCat Q.left.toPresheafedSpace.carrier}
        (e : X = Y) (Z), (eqToHom e).app Z = eqToHom (congrArg (fun F => F.obj Z) e) := by
      intro X Y e Z
      cases e
      rfl
    have hmorph : (homOfLE hle).op = eqToHom (congrArg Opposite.op eO) := by
      rfl
    have hmap : P.presheaf.map (homOfLE hle).op =
        eqToHom (congrArg (fun U : P.Opens => Γ(P, U)) eO) := by
      rw [hmorph, eqToHom_map]
    have hLHS : actPull U s = eqToHom (congrArg (fun U : P.Opens => Γ(P, U)) eO)
        (actB.smul.left.app O s) := by
      show ((eqToHom (congrArg (fun f : P ⟶ Q.left =>
        (TopCat.Sheaf.pushforward CommRingCat f.base).obj P.sheaf)
        (congrArg Over.Hom.left hpi))).hom.app (.op U.1))
        (actB.smul.left.app O s) = _
      rw [eqToHom_hom, eqToHom_app]
      rfl
    show actPull U s = P.presheaf.map (homOfLE hle).op (actB.smul.left.app O s)
    rw [hmap, hLHS]
  have hsnd : ∀ s : Γ(B, O), sndPull U s =
      (snd 𝐆ₘ (Over.mk b)).left.appLE O
        ((snd 𝐆ₘ (Over.mk b)).left ⁻¹ᵁ O) le_rfl s := by
    intro s
    have happ : sndPull U s = (snd 𝐆ₘ (Over.mk b)).left.app O s := by
      rfl
    rw [happ, Scheme.Hom.app_eq_appLE]
  have hStep3 : Jc.ideal ⟨O, hOaff⟩ =
      Ideal.span {s | s ∈ Jc.ideal ⟨O, hOaff⟩ ∧
        IsWeightFunction K (Over.mk (O.ι ≫ b)) (c j)
          ((iO.left.appLE O ⊤ htop).hom s)} := by
    have hφS : (iO.left.appLE O ⊤ htop).hom ''
        {s | s ∈ Jc.ideal ⟨O, hOaff⟩ ∧
          IsWeightFunction K (Over.mk (O.ι ≫ b)) (c j)
            ((iO.left.appLE O ⊤ htop).hom s)} =
        {a | IsWeightFunction K (Over.mk (O.ι ≫ b)) (c j) a} := by
      ext a
      constructor
      · rintro ⟨s, ⟨-, hsW⟩, rfl⟩
        exact hsW
      · intro haW
        obtain ⟨s, hs⟩ := hbij.2 a
        have haJ : a ∈ (Jc.ideal ⟨O, hOaff⟩).map (iO.left.appLE O ⊤ htop).hom := by
          rw [hStep1]
          exact Ideal.subset_span haW
        have hsJ : s ∈ Jc.ideal ⟨O, hOaff⟩ := by
          have hcomap := Ideal.comap_map_of_bijective (iO.left.appLE O ⊤ htop).hom hbij
            (I := Jc.ideal ⟨O, hOaff⟩)
          rw [← hcomap, Ideal.mem_comap, hs]
          exact haJ
        refine ⟨s, ⟨hsJ, ?_⟩, hs⟩
        rw [hs]
        exact haW
    calc Jc.ideal ⟨O, hOaff⟩ =
          ((Jc.ideal ⟨O, hOaff⟩).map (iO.left.appLE O ⊤ htop).hom).comap
            (iO.left.appLE O ⊤ htop).hom :=
        (Ideal.comap_map_of_bijective _ hbij).symm
      _ = (Ideal.span {a | IsWeightFunction K (Over.mk (O.ι ≫ b)) (c j) a}).comap
            (iO.left.appLE O ⊤ htop).hom := by
        rw [hStep1]
      _ = (Ideal.span ((iO.left.appLE O ⊤ htop).hom ''
            {s | s ∈ Jc.ideal ⟨O, hOaff⟩ ∧
              IsWeightFunction K (Over.mk (O.ι ≫ b)) (c j)
                ((iO.left.appLE O ⊤ htop).hom s)})).comap
            (iO.left.appLE O ⊤ htop).hom := by
        rw [hφS]
      _ = Ideal.span {s | s ∈ Jc.ideal ⟨O, hOaff⟩ ∧
            IsWeightFunction K (Over.mk (O.ι ≫ b)) (c j)
              ((iO.left.appLE O ⊤ htop).hom s)} := by
        rw [← Ideal.map_span, Ideal.comap_map_of_bijective _ hbij]
        rfl
  have hStep4 : ∀ s : Γ(B, O), s ∈ Jc.ideal ⟨O, hOaff⟩ →
      IsWeightFunction K (Over.mk (O.ι ≫ b)) (c j)
        ((iO.left.appLE O ⊤ htop).hom s) →
      actPull U s = χ U (c j) * sndPull U s := by
    intro s hsJ hsW
    let φi : (𝐆ₘ ⊗ Over.mk (O.ι ≫ b)).left ⟶ P := (𝐆ₘ ◁ iO).left
    let Wp : P.Opens := (snd 𝐆ₘ (Over.mk b)).left ⁻¹ᵁ O
    have hsndφi : φi ≫ (snd 𝐆ₘ (Over.mk b)).left =
        (snd 𝐆ₘ (Over.mk (O.ι ≫ b))).left ≫ iO.left :=
      congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerLeft_snd 𝐆ₘ iO)
    have htopW : ⊤ ≤ φi ⁻¹ᵁ Wp := by
      have hpt : ∀ x, (snd 𝐆ₘ (Over.mk b)).left (φi x) =
          iO.left ((snd 𝐆ₘ (Over.mk (O.ι ≫ b))).left x) := by
        intro x
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hsndφi]
      intro x _
      change (snd 𝐆ₘ (Over.mk b)).left (φi x) ∈ O
      rw [hpt x]
      exact ((snd 𝐆ₘ (Over.mk (O.ι ≫ b))).left x).property
    have hres_act : (φi.appLE Wp ⊤ htopW).hom (actPull U s) =
        (γ[𝐆ₘ, Over.mk (O.ι ≫ b)]).left.appTop ((iO.left.appLE O ⊤ htop).hom s) := by
      have e1 : (φi.appLE Wp ⊤ htopW).hom
            ((actB.smul.left.appLE O Wp hle).hom s) =
          ((φi ≫ actB.smul.left).appLE O ⊤ _).hom s :=
        ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE φi actB.smul.left O Wp ⊤ hle htopW) s
      have e2 : φi ≫ actB.smul.left =
          (γ[𝐆ₘ, Over.mk (O.ι ≫ b)]).left ≫ iO.left :=
        (congrArg Over.Hom.left hO₂.smul_hom).symm
      have hf : ⊤ ≤ (φi ≫ actB.smul.left) ⁻¹ᵁ O := by
        rw [Scheme.Hom.comp_base, ← TopologicalSpace.Opens.map_comp_obj]
        exact htopW.trans ((TopologicalSpace.Opens.map φi.base).map (homOfLE hle)).le
      have hg : ⊤ ≤ ((γ[𝐆ₘ, Over.mk (O.ι ≫ b)]).left ≫ iO.left) ⁻¹ᵁ O := by
        intro x _
        change iO.left ((γ[𝐆ₘ, Over.mk (O.ι ≫ b)]).left x) ∈ O
        exact ((γ[𝐆ₘ, Over.mk (O.ι ≫ b)]).left x).property
      have e3 : ((φi ≫ actB.smul.left).appLE O ⊤ hf).hom s =
          (((γ[𝐆ₘ, Over.mk (O.ι ≫ b)]).left ≫ iO.left).appLE O ⊤ hg).hom s :=
        ConcreteCategory.congr_hom (appLE_congr_hom e2 hf hg) s
      have e4 : (γ[𝐆ₘ, Over.mk (O.ι ≫ b)]).left.appTop
            ((iO.left.appLE O ⊤ htop).hom s) =
          (((γ[𝐆ₘ, Over.mk (O.ι ≫ b)]).left ≫ iO.left).appLE O ⊤ hg).hom s := by
        have h := ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE (γ[𝐆ₘ, Over.mk (O.ι ≫ b)]).left iO.left O ⊤ ⊤
            htop le_top) s
        rw [← h]
        exact (ConcreteCategory.congr_hom
          (Scheme.Hom.app_eq_appLE (γ[𝐆ₘ, Over.mk (O.ι ≫ b)]).left).symm _).symm
      rw [hact s, e1, e3, ← e4]
    have hres_snd : (φi.appLE Wp ⊤ htopW).hom (sndPull U s) =
        (snd 𝐆ₘ (Over.mk (O.ι ≫ b))).left.appTop ((iO.left.appLE O ⊤ htop).hom s) := by
      have e1 : (φi.appLE Wp ⊤ htopW).hom
            (((snd 𝐆ₘ (Over.mk b)).left.appLE O Wp le_rfl).hom s) =
          ((φi ≫ (snd 𝐆ₘ (Over.mk b)).left).appLE O ⊤ _).hom s :=
        ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE φi (snd 𝐆ₘ (Over.mk b)).left O Wp ⊤ le_rfl htopW) s
      have hf : ⊤ ≤ (φi ≫ (snd 𝐆ₘ (Over.mk b)).left) ⁻¹ᵁ O := by
        rw [Scheme.Hom.comp_base, ← TopologicalSpace.Opens.map_comp_obj]
        exact htopW
      have hg : ⊤ ≤ ((snd 𝐆ₘ (Over.mk (O.ι ≫ b))).left ≫ iO.left) ⁻¹ᵁ O := by
        intro x _
        change iO.left ((snd 𝐆ₘ (Over.mk (O.ι ≫ b))).left x) ∈ O
        exact ((snd 𝐆ₘ (Over.mk (O.ι ≫ b))).left x).property
      have e3 : ((φi ≫ (snd 𝐆ₘ (Over.mk b)).left).appLE O ⊤ hf).hom s =
          (((snd 𝐆ₘ (Over.mk (O.ι ≫ b))).left ≫ iO.left).appLE O ⊤ hg).hom s :=
        ConcreteCategory.congr_hom (appLE_congr_hom hsndφi hf hg) s
      have e4 : (snd 𝐆ₘ (Over.mk (O.ι ≫ b))).left.appTop
            ((iO.left.appLE O ⊤ htop).hom s) =
          (((snd 𝐆ₘ (Over.mk (O.ι ≫ b))).left ≫ iO.left).appLE O ⊤ hg).hom s := by
        have h := ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE (snd 𝐆ₘ (Over.mk (O.ι ≫ b))).left iO.left O ⊤ ⊤
            htop le_top) s
        rw [← h]
        exact (ConcreteCategory.congr_hom
          (Scheme.Hom.app_eq_appLE (snd 𝐆ₘ (Over.mk (O.ι ≫ b))).left).symm _).symm
      rw [hsnd s, e1, e3, ← e4]
    have hres_χ : (φi.appLE Wp ⊤ htopW).hom (χ U (c j)) =
        (fst 𝐆ₘ (Over.mk (O.ι ≫ b))).left.appTop ((coordUnit ^ (c j)).val) := by
      have ecomp : ∀ Y : Γ(P, ⊤),
          (φi.appLE Wp ⊤ htopW).hom ((Scheme.Hom.appLE (𝟙 P) ⊤ Wp le_top).hom Y) =
          φi.appTop Y := by
        intro Y
        have h := ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE φi (𝟙 P) ⊤ Wp ⊤ le_top htopW) Y
        rw [Category.comp_id] at h
        exact h.trans (ConcreteCategory.congr_hom
          (Scheme.Hom.app_eq_appLE φi).symm Y)
      have e1 : (φi.appLE Wp ⊤ htopW).hom (χ U (c j)) =
          φi.appTop ((fst 𝐆ₘ (Over.mk b)).left.appTop ((coordUnit ^ (c j)).val)) :=
        ecomp _
      rw [e1]
      have e2 : φi.appTop ((fst 𝐆ₘ (Over.mk b)).left.appTop ((coordUnit ^ (c j)).val)) =
          ((φi ≫ (fst 𝐆ₘ (Over.mk b)).left).appTop ((coordUnit ^ (c j)).val)) :=
        (ConcreteCategory.congr_hom
          (Scheme.Hom.comp_appTop φi (fst 𝐆ₘ (Over.mk b)).left) _).symm
      have e3 : φi ≫ (fst 𝐆ₘ (Over.mk b)).left =
          (fst 𝐆ₘ (Over.mk (O.ι ≫ b))).left :=
        congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerLeft_fst 𝐆ₘ iO)
      rw [e2, e3]
    have hinj : Function.Injective (φi.appLE Wp ⊤ htopW).hom := by
      let σ₁ : Wp.toScheme ⟶ (Over.mk (O.ι ≫ b)).left :=
        morphismRestrict (snd 𝐆ₘ (Over.mk b)).left O
      let WOver : Over (Spec (CommRingCat.of K)) :=
        Over.mk (Wp.ι ≫ (snd 𝐆ₘ (Over.mk b)).left ≫ b)
      have hthom : (𝐆ₘ ⊗ Over.mk b).hom = (snd 𝐆ₘ (Over.mk b)).left ≫ b :=
        (Over.w (snd 𝐆ₘ (Over.mk b))).symm
      let incl : WOver ⟶ 𝐆ₘ ⊗ Over.mk b :=
        Over.homMk Wp.ι (by rw [hthom]; rfl)
      let σOver : WOver ⟶ 𝐆ₘ ⊗ Over.mk (O.ι ≫ b) :=
        lift (incl ≫ fst 𝐆ₘ (Over.mk b)) (Over.homMk σ₁ (by
          show σ₁ ≫ (O.ι ≫ b) = Wp.ι ≫ (snd 𝐆ₘ (Over.mk b)).left ≫ b
          rw [← Category.assoc, morphismRestrict_ι]
          rfl))
      have hσfac : σOver ≫ (𝐆ₘ ◁ iO) = incl := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, lift_fst]
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
            lift_snd]
          apply Over.OverMorphism.ext
          show σ₁ ≫ O.ι = Wp.ι ≫ (snd 𝐆ₘ (Over.mk b)).left
          exact morphismRestrict_ι _ _
      have hσleft : σOver.left ≫ φi = Wp.ι := congrArg Over.Hom.left hσfac
      have hιbij : Function.Bijective
          (Wp.ι.appLE Wp ⊤ (Scheme.Opens.ι_preimage_self Wp).symm.le).hom :=
        appLE_bijective_of_isOpenImmersion Wp.ι _
          (fun x hx => ⟨⟨x, hx⟩, trivial, rfl⟩)
      intro x y hxy
      apply hιbij.1
      have key : ∀ z : Γ(P, Wp), σOver.left.appTop ((φi.appLE Wp ⊤ htopW).hom z) =
          (Wp.ι.appLE Wp ⊤ (Scheme.Opens.ι_preimage_self Wp).symm.le).hom z := by
        intro z
        have hf : ⊤ ≤ (σOver.left ≫ φi) ⁻¹ᵁ Wp := by
          intro x _
          change φi (σOver.left x) ∈ Wp
          rw [← Scheme.Hom.comp_apply, hσleft]
          exact x.property
        have he2 : ⊤ ≤ σOver.left ⁻¹ᵁ (⊤ : (𝐆ₘ ⊗ Over.mk (O.ι ≫ b)).left.Opens) := by
          intro x _
          trivial
        have e1 : (σOver.left ≫ φi).appLE Wp ⊤ hf =
            Wp.ι.appLE Wp ⊤ (Scheme.Opens.ι_preimage_self Wp).symm.le :=
          appLE_congr_hom hσleft hf _
        have e2 := ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE σOver.left φi Wp ⊤ ⊤ htopW he2) z
        rw [e1] at e2
        have e3 : σOver.left.appTop = σOver.left.appLE ⊤ ⊤ le_top :=
          Scheme.Hom.app_eq_appLE σOver.left
        rw [e3]
        exact e2
      rw [← key x, ← key y, hxy]
    apply hinj
    rw [hres_act, map_mul, hres_χ, hres_snd]
    exact hsW.smul_appTop_eq
  show Jc.ideal ⟨q ⁻¹ᵁ U.1, hOaff⟩ =
    Ideal.span {s | s ∈ Jc.ideal ⟨q ⁻¹ᵁ U.1, hOaff⟩ ∧
      actPull U s = χ U (c j) * sndPull U s}
  apply le_antisymm
  · calc Jc.ideal ⟨q ⁻¹ᵁ U.1, hOaff⟩ =
          Ideal.span {s | s ∈ Jc.ideal ⟨O, hOaff⟩ ∧
            IsWeightFunction K (Over.mk (O.ι ≫ b)) (c j)
              ((iO.left.appLE O ⊤ htop).hom s)} := hStep3
      _ ≤ Ideal.span {s | s ∈ Jc.ideal ⟨q ⁻¹ᵁ U.1, hOaff⟩ ∧
            actPull U s = χ U (c j) * sndPull U s} :=
        Ideal.span_mono fun s hs => ⟨hs.1, hStep4 s hs.1 hs.2⟩
  · exact Ideal.span_le.2 fun s hs => hs.1

end

end HodgeAtoms
