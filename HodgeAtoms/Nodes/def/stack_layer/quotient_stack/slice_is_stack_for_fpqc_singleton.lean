module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_prestack
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Descent.Fpqc
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.coherence_associator
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.coherence_left_unitor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.coherence_right_unitor

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack

open QuotientStack

variable {S : Scheme.{u}}

private theorem quotientSlice_descend_isFppfGTorsor {G P T T' : Over S} [GrpObj G] [ModObj G P]
    (p : T' ⟶ T) [Surjective p.left] [Flat p.left] [QuasiCompact p.left]
    (x : QuotientStackObj G P T') (DD : TauCeti.DescentDatum p.left (Over.mk x.π.left))
    (E₀_T : Over T.left)
    (fDD : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange p.left E₀_T) DD)
    [IsIso fDD.hom]
    (act₀ : ModObj G (Over.mk (E₀_T.hom ≫ T.hom)))
    (hactOver₀ : letI := act₀;
      γ[G, Over.mk (E₀_T.hom ≫ T.hom)] ≫
          (Over.homMk E₀_T.hom rfl : Over.mk (E₀_T.hom ≫ T.hom) ⟶ T) =
        snd G (Over.mk (E₀_T.hom ≫ T.hom)) ≫
          (Over.homMk E₀_T.hom rfl : Over.mk (E₀_T.hom ≫ T.hom) ⟶ T))
    (toE₀ : x.E ⟶ Over.mk (E₀_T.hom ≫ T.hom))
    (htoE₀ : toE₀.left = fDD.inv.hom.left ≫ pullback.fst E₀_T.hom p.left)
    (hintertwine : letI := act₀; IsModHom G toE₀) :
    @IsFppfGTorsor S G T (Over.mk (E₀_T.hom ≫ T.hom)) _ act₀
      (Over.homMk E₀_T.hom rfl : Over.mk (E₀_T.hom ≫ T.hom) ⟶ T) := by
  let := act₀
  let E₀ : Over S := Over.mk (E₀_T.hom ≫ T.hom)
  let π₀ : E₀ ⟶ T := Over.homMk E₀_T.hom rfl
  let q_E : pullback E₀_T.hom p.left ⟶ E₀.left := pullback.fst E₀_T.hom p.left
  have : IsIso fDD.hom.left := (Over.forget T'.left).map_isIso fDD.hom
  have hfDD_pi : fDD.hom.left ≫ x.π.left = pullback.snd E₀_T.hom p.left := by
    simpa using Over.w fDD.hom
  have hinv_pi : fDD.inv.hom.left ≫ pullback.snd E₀_T.hom p.left = x.π.left := by
    simpa using Over.w fDD.inv.hom
  have hfDD_inv_hom : fDD.inv.hom.left ≫ fDD.hom.left = 𝟙 x.E.left := by
    rw [← Over.comp_left, TauCeti.DescentDatum.Hom.inv_hom, IsIso.inv_hom_id, Over.id_left]; rfl
  have hfDD_hom_inv : fDD.hom.left ≫ fDD.inv.hom.left = 𝟙 (pullback E₀_T.hom p.left) := by
    rw [← Over.comp_left, TauCeti.DescentDatum.Hom.inv_hom, IsIso.hom_inv_id, Over.id_left]; rfl
  have hπ₀_flat : Flat π₀.left := fDD.mem_of_descendsAlong (P := @Flat.{u}) x.isTorsor.isFlat
  have hπ₀_surj : Surjective π₀.left :=
    fDD.mem_of_descendsAlong (P := @Surjective.{u}) x.isTorsor.isSurjective
  have hπ₀_lfp : LocallyOfFinitePresentation π₀.left :=
    fDD.mem_of_descendsAlong (P := @LocallyOfFinitePresentation.{u})
      x.isTorsor.locallyOfFinitePresentation
  have htoE₀_pi : toE₀.left ≫ π₀.left = x.π.left ≫ p.left := by
    rw [htoE₀]
    simp only [π₀, Over.homMk_left, Category.assoc, pullback.condition, reassoc_of% hinv_pi]
  let v₁ : (G ⊗ x.E).left ⟶ (G ⊗ E₀).left := (G ◁ toE₀).left
  let v₂ : pullback x.π.left x.π.left ⟶ pullback π₀.left π₀.left :=
    pullback.map x.π.left x.π.left π₀.left π₀.left toE₀.left toE₀.left p.left
      htoE₀_pi.symm htoE₀_pi.symm
  have hv₂_pb : IsPullback v₂ (pullback.snd x.π.left x.π.left ≫ x.π.left)
      (pullback.snd π₀.left π₀.left ≫ π₀.left) p.left := by
    refine IsPullback.of_isLimit (c := PullbackCone.mk v₂
        (pullback.snd x.π.left x.π.left ≫ x.π.left) (by
          simp only [v₂, Category.assoc, pullback.lift_snd_assoc, htoE₀_pi]))
      (PullbackCone.IsLimit.mk _ (fun s => ?_) ?_ ?_ ?_)
    · refine pullback.lift
        (pullback.lift (s.fst ≫ pullback.fst π₀.left π₀.left) s.snd (by
          change s.fst ≫ pullback.fst π₀.left π₀.left ≫ π₀.left = s.snd ≫ p.left
          rw [pullback.condition, s.condition]) ≫ fDD.hom.left)
        (pullback.lift (s.fst ≫ pullback.snd π₀.left π₀.left) s.snd (by
          rw [Category.assoc]; exact s.condition) ≫ fDD.hom.left)
        (by simp [Category.assoc, hfDD_pi])
    · intro s
      apply pullback.hom_ext
      · simp only [v₂, Category.assoc, pullback.lift_fst, htoE₀]
        rw [pullback.lift_fst_assoc, Category.assoc, reassoc_of% hfDD_hom_inv,
          Category.id_comp (pullback.fst E₀_T.hom p.left), pullback.lift_fst]
      · simp only [v₂, Category.assoc, pullback.lift_snd, htoE₀]
        rw [pullback.lift_snd_assoc, Category.assoc, reassoc_of% hfDD_hom_inv,
          Category.id_comp (pullback.fst E₀_T.hom p.left), pullback.lift_fst]
    · intro s
      simp [Category.assoc, hfDD_pi]
    · intro s m hm₁ hm₂
      apply pullback.hom_ext
      · rw [pullback.lift_fst, ← cancel_mono fDD.inv.hom.left,
          Category.assoc (pullback.lift _ _ _), hfDD_hom_inv, Category.comp_id]
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Category.assoc, Category.assoc]
          have h1 := hm₁ =≫ pullback.fst π₀.left π₀.left
          simpa [v₂, htoE₀, Category.assoc] using h1
        · rw [pullback.lift_snd, Category.assoc, hinv_pi, Category.assoc,
            pullback.condition, ← Category.assoc]
          exact hm₂
      · rw [pullback.lift_snd, ← cancel_mono fDD.inv.hom.left,
          Category.assoc (pullback.lift _ _ _), hfDD_hom_inv, Category.comp_id]
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Category.assoc, Category.assoc]
          have h2 := hm₁ =≫ pullback.snd π₀.left π₀.left
          simpa [v₂, htoE₀, Category.assoc] using h2
        · rw [pullback.lift_snd, Category.assoc, hinv_pi]
          exact hm₂
  have hv₁_pb : IsPullback v₁ ((snd G x.E).left ≫ x.π.left)
      ((snd G E₀).left ≫ π₀.left) p.left := by
    have hv₁_comm : v₁ ≫ (snd G E₀).left ≫ π₀.left =
        ((snd G x.E).left ≫ x.π.left) ≫ p.left := by
      dsimp only [v₁]
      rw [← Over.comp_left_assoc, whiskerLeft_snd, Over.comp_left, Category.assoc, htoE₀_pi,
        Category.assoc]
    have hs_lift_hom : ∀ (s : PullbackCone ((snd G E₀).left ≫ π₀.left) p.left),
        (pullback.lift (s.fst ≫ (snd G E₀).left) s.snd (by
          rw [Category.assoc]; exact s.condition) ≫ fDD.hom.left) ≫ x.E.hom =
        s.fst ≫ (G ⊗ E₀).hom := fun s => by
      rw [Category.assoc, ← Over.w x.π, ← Over.w p, ← Category.assoc, ← Category.assoc,
        Category.assoc (pullback.lift _ _ _), hfDD_pi, pullback.lift_snd,
        ← Category.assoc s.snd, ← s.condition, Category.assoc, Category.assoc]
      exact congrArg (s.fst ≫ ·) (Over.w (snd G E₀))
    refine IsPullback.of_isLimit (c := PullbackCone.mk v₁ ((snd G x.E).left ≫ x.π.left) hv₁_comm)
      (PullbackCone.IsLimit.mk _ (fun s => ?_) ?_ ?_ ?_)
    · let Z_S : Over S := Over.mk (s.fst ≫ (G ⊗ E₀).hom)
      let h_s : Z_S ⟶ G := Over.homMk (s.fst ≫ (fst G E₀).left) (by simp [Z_S])
      let e_s : Z_S ⟶ x.E := Over.homMk
        (pullback.lift (s.fst ≫ (snd G E₀).left) s.snd (by
          rw [Category.assoc]; exact s.condition) ≫ fDD.hom.left) (hs_lift_hom s)
      exact (lift h_s e_s).left
    · intro s
      let Z_S : Over S := Over.mk (s.fst ≫ (G ⊗ E₀).hom)
      let h_s : Z_S ⟶ G := Over.homMk (s.fst ≫ (fst G E₀).left) (by simp [Z_S])
      let e_s : Z_S ⟶ x.E := Over.homMk
        (pullback.lift (s.fst ≫ (snd G E₀).left) s.snd (by
          rw [Category.assoc]; exact s.condition) ≫ fDD.hom.left) (hs_lift_hom s)
      have heq : lift h_s e_s ≫ (G ◁ toE₀) = Over.homMk s.fst rfl := by
        apply CartesianMonoidalCategory.hom_ext
        · ext
          change (lift h_s e_s ≫ (G ◁ toE₀) ≫ fst G E₀).left =
            (Over.homMk s.fst rfl ≫ fst G E₀).left
          rw [whiskerLeft_fst, lift_fst]; rfl
        · ext
          change (lift h_s e_s ≫ (G ◁ toE₀) ≫ snd G E₀).left =
            (Over.homMk s.fst rfl ≫ snd G E₀).left
          rw [whiskerLeft_snd, lift_snd_assoc, Over.comp_left, Over.comp_left, htoE₀]
          have he_s : e_s.left =
              pullback.lift (s.fst ≫ (snd G E₀).left) s.snd
                (by rw [Category.assoc]; exact s.condition) ≫ fDD.hom.left := rfl
          have hs_fst : (Over.homMk s.fst rfl : Z_S ⟶ G ⊗ E₀).left = s.fst := rfl
          rw [he_s, hs_fst, Category.assoc, reassoc_of% hfDD_hom_inv,
            Category.id_comp (pullback.fst E₀_T.hom p.left), pullback.lift_fst]
      exact congrArg CommaMorphism.left heq
    · intro s
      rw [← Over.comp_left_assoc, lift_snd]
      simp [Category.assoc, hfDD_pi]
    · intro s m hm₁ hm₂
      let Z_S : Over S := Over.mk (s.fst ≫ (G ⊗ E₀).hom)
      let m_S : Z_S ⟶ G ⊗ x.E := Over.homMk m (by
        dsimp only [Z_S, Over.mk_hom]
        rw [← Over.w (G ◁ toE₀), ← Category.assoc, hm₁])
      have hm_eq : m_S = lift (Over.homMk (s.fst ≫ (fst G E₀).left) (by simp [Z_S]) : Z_S ⟶ G)
          (Over.homMk (pullback.lift (s.fst ≫ (snd G E₀).left) s.snd (by
            rw [Category.assoc]; exact s.condition) ≫ fDD.hom.left) (hs_lift_hom s)) := by
        apply CartesianMonoidalCategory.hom_ext
        · ext
          rw [lift_fst]
          have h1 := congrArg (· ≫ (fst G E₀).left) hm₁
          change m ≫ (fst G x.E).left = s.fst ≫ (fst G E₀).left
          rw [Category.assoc] at h1
          have hw : (G ◁ toE₀).left ≫ (fst G E₀).left = (fst G x.E).left := by
            rw [← Over.comp_left, whiskerLeft_fst]
          rw [← hw, ← Category.assoc]
          exact h1
        · ext
          simp only [Over.comp_left, m_S, Over.homMk_left, lift_snd]
          rw [← cancel_mono fDD.inv.hom.left, Category.assoc (pullback.lift _ _ _),
            hfDD_hom_inv, Category.comp_id]
          apply pullback.hom_ext
          · rw [pullback.lift_fst]
            have h1 := congrArg (· ≫ (snd G E₀).left) hm₁
            rw [Category.assoc] at h1
            have hw : (G ◁ toE₀).left ≫ (snd G E₀).left =
                (snd G x.E).left ≫ fDD.inv.hom.left ≫ pullback.fst E₀_T.hom p.left := by
              rw [← Over.comp_left, whiskerLeft_snd, Over.comp_left, htoE₀]
            rw [Category.assoc, Category.assoc, ← hw, ← Category.assoc]
            exact h1
          · rw [pullback.lift_snd, Category.assoc, hinv_pi]
            exact hm₂
      exact congrArg CommaMorphism.left hm_eq
  have hsq_comm : fppfTorsorMap x.π x.isTorsor.actOver ≫ v₂ =
      v₁ ≫ fppfTorsorMap π₀ hactOver₀ := by
    apply pullback.hom_ext
    · simp only [fppfTorsorMap, v₂, v₁, Category.assoc, pullback.lift_fst]
      rw [pullback.lift_fst_assoc, ← Over.comp_left, ← Over.comp_left]
      exact congrArg CommaMorphism.left hintertwine.smul_hom
    · simp only [fppfTorsorMap, v₂, v₁, Category.assoc, pullback.lift_snd]
      rw [pullback.lift_snd_assoc]
      exact congrArg CommaMorphism.left (whiskerLeft_snd G toE₀).symm
  have hsq_pb : IsPullback (fppfTorsorMap x.π x.isTorsor.actOver) v₁ v₂
      (fppfTorsorMap π₀ hactOver₀) := by
    refine IsPullback.of_right ?_ hsq_comm hv₂_pb.flip
    convert hv₁_pb.flip using 1
    · simp [fppfTorsorMap]
    · simp [fppfTorsorMap]
  have hv₂_surj : Surjective v₂ :=
    MorphismProperty.of_isPullback hv₂_pb.flip (inferInstance : Surjective p.left)
  have hv₂_flat : Flat v₂ :=
    MorphismProperty.of_isPullback hv₂_pb.flip (inferInstance : Flat p.left)
  have hv₂_qc : QuasiCompact v₂ :=
    MorphismProperty.of_isPullback hv₂_pb.flip (inferInstance : QuasiCompact p.left)
  have : IsIso (fppfTorsorMap x.π x.isTorsor.actOver) := x.isTorsor.isTorsorIso
  have hπ₀_torsorIso : IsIso (fppfTorsorMap π₀ hactOver₀) :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := MorphismProperty.isomorphisms Scheme.{u})
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsq_pb
      ⟨⟨hv₂_surj, hv₂_flat⟩, hv₂_qc⟩ this
  exact
    { actOver := hactOver₀
      isFlat := hπ₀_flat
      isSurjective := hπ₀_surj
      locallyOfFinitePresentation := hπ₀_lfp
      isTorsorIso := hπ₀_torsorIso }

private theorem quotientSlice_descend_eps_act {G P T T' : Over S} [GrpObj G] [ModObj G P]
    (p : T' ⟶ T) [Surjective p.left] [Flat p.left] [QuasiCompact p.left]
    (x : QuotientStackObj G P T') (DD : TauCeti.DescentDatum p.left (Over.mk x.π.left))
    (hDD_eps : DD.act ≫ x.eps.left =
      pullback.snd p.left ((Over.mk x.π.left).hom ≫ p.left) ≫ x.eps.left)
    (hDD_smul : ∀ {Z : Over S} (h : Z ⟶ G) (c : Z ⟶ T') (e : Z ⟶ x.E)
      (hc : c.left ≫ p.left = e.left ≫ (Over.mk x.π.left).hom ≫ p.left)
      (e' : Z ⟶ x.E), e'.left = pullback.lift c.left e.left hc ≫ DD.act →
      (lift h e' ≫ γ[G, x.E]).left =
        pullback.lift c.left (lift h e ≫ γ[G, x.E]).left (by
          dsimp only [Over.mk_hom]
          rw [← Over.comp_left_assoc, Category.assoc (lift h e), x.isTorsor.actOver,
            lift_snd_assoc, Over.comp_left, Category.assoc]
          exact hc) ≫ DD.act)
    (E₀_T : Over T.left)
    (fDD : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange p.left E₀_T) DD)
    [IsIso fDD.hom] :
    let E₀ : Over S := Over.mk (E₀_T.hom ≫ T.hom)
    let π₀ : E₀ ⟶ T := Over.homMk E₀_T.hom rfl
    let q_E : pullback E₀_T.hom p.left ⟶ E₀.left := pullback.fst E₀_T.hom p.left
    ∃ (eps₀ : E₀ ⟶ P) (act₀ : G ⊗ E₀ ⟶ E₀) (hactOver₀ : act₀ ≫ π₀ = snd G E₀ ≫ π₀),
      q_E ≫ eps₀.left = fDD.hom.left ≫ x.eps.left ∧
      (∀ {Z : Over S} (h : Z ⟶ G) (u : Z.left ⟶ pullback E₀_T.hom p.left)
        (e₀_Z : Z ⟶ E₀) (_he₀ : e₀_Z.left = u ≫ q_E)
        (e_Z : Z ⟶ x.E) (_he : e_Z.left = u ≫ fDD.hom.left),
        (lift h e₀_Z ≫ act₀).left = (lift h e_Z ≫ γ[G, x.E]).left ≫ fDD.inv.hom.left ≫ q_E ∧
        pullback.lift (lift h e₀_Z ≫ act₀).left (u ≫ pullback.snd E₀_T.hom p.left) (by
          rw [Over.comp_left, Category.assoc,
            show act₀.left ≫ E₀_T.hom = (snd G E₀).left ≫ E₀_T.hom from
              congrArg CommaMorphism.left hactOver₀,
            ← Over.comp_left_assoc, lift_snd, _he₀, Category.assoc, pullback.condition,
            ← Category.assoc]) ≫
          fDD.hom.left = (lift h e_Z ≫ γ[G, x.E]).left) := by
  have : IsIso fDD.hom.left := (Over.forget T'.left).map_isIso fDD.hom
  let E₀ : Over S := Over.mk (E₀_T.hom ≫ T.hom)
  let π₀ : E₀ ⟶ T := Over.homMk E₀_T.hom rfl
  let q_E : pullback E₀_T.hom p.left ⟶ E₀.left := pullback.fst E₀_T.hom p.left
  have : Surjective q_E := inferInstance
  have : Flat q_E := inferInstance
  have : QuasiCompact q_E := inferInstance
  have : EffectiveEpi q_E := inferInstance
  have hfDD_pi : fDD.hom.left ≫ x.π.left = pullback.snd E₀_T.hom p.left := by
    simpa using Over.w fDD.hom
  have hinv_pi : fDD.inv.hom.left ≫ pullback.snd E₀_T.hom p.left = x.π.left := by
    simpa using Over.w fDD.inv.hom
  have hfDD_inv_hom : fDD.inv.hom.left ≫ fDD.hom.left = 𝟙 x.E.left := by
    rw [← Over.comp_left, TauCeti.DescentDatum.Hom.inv_hom, IsIso.inv_hom_id, Over.id_left]; rfl
  have hfDD_hom_inv : fDD.hom.left ≫ fDD.inv.hom.left = 𝟙 (pullback E₀_T.hom p.left) := by
    rw [← Over.comp_left, TauCeti.DescentDatum.Hom.inv_hom, IsIso.hom_inv_id, Over.id_left]; rfl
  have hpb_hom : ∀ {Z : Scheme.{u}} {w : Z ⟶ S} (u : Z ⟶ pullback E₀_T.hom p.left),
      u ≫ q_E ≫ E₀.hom = w → (u ≫ fDD.hom.left) ≫ x.E.hom = w := by
    intro Z w u hu
    rw [Category.assoc, ← Over.w x.π, ← Over.w p, ← Category.assoc fDD.hom.left, hfDD_pi,
      ← Category.assoc (pullback.snd E₀_T.hom p.left), ← pullback.condition,
      Category.assoc (pullback.fst E₀_T.hom p.left)]
    exact hu
  -- Descend `x.eps : x.E ⟶ P` to `eps₀ : E₀ ⟶ P`.
  have heps_desc : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ pullback E₀_T.hom p.left),
      g₁ ≫ q_E = g₂ ≫ q_E →
      g₁ ≫ fDD.hom.left ≫ x.eps.left = g₂ ≫ fDD.hom.left ≫ x.eps.left := by
    intro Z g₁ g₂ hg
    let c : Z ⟶ T'.left := g₂ ≫ pullback.snd E₀_T.hom p.left
    have hc : c ≫ p.left = (g₁ ≫ fDD.hom.left) ≫ (Over.mk x.π.left).hom ≫ p.left := by
      simp only [c, Category.assoc, Over.mk_hom, reassoc_of% hfDD_pi, ← pullback.condition]
      rw [← Category.assoc g₂, ← Category.assoc g₁,
        show g₂ ≫ pullback.fst E₀_T.hom p.left = g₁ ≫ pullback.fst E₀_T.hom p.left from hg.symm]
    have hact := fDD.lift_comp_act c g₁ hc
    have hrhs : pullback.lift (g₁ ≫ pullback.fst E₀_T.hom p.left) c
        (by rw [Category.assoc, pullback.condition, hc]; simp [reassoc_of% hfDD_pi]) = g₂ := by
      apply pullback.hom_ext
      · simpa [q_E] using hg
      · simp [c]
    rw [hrhs] at hact
    rw [← Category.assoc g₂, ← hact, Category.assoc, hDD_eps, pullback.lift_snd_assoc,
      Category.assoc]
  let eps₀_left : E₀.left ⟶ P.left := EffectiveEpi.desc q_E (fDD.hom.left ≫ x.eps.left) heps_desc
  have heps₀_fac : q_E ≫ eps₀_left = fDD.hom.left ≫ x.eps.left :=
    EffectiveEpi.fac q_E (fDD.hom.left ≫ x.eps.left) heps_desc
  let eps₀ : E₀ ⟶ P := Over.homMk eps₀_left (by
    rw [← cancel_epi q_E, reassoc_of% heps₀_fac]
    dsimp only [E₀, Over.mk_hom]
    rw [Over.w x.eps, ← Over.w x.π, ← Over.w p, ← Category.assoc, ← Category.assoc,
      hfDD_pi, ← pullback.condition, Category.assoc])
  -- Descend the `G`-action on `x.E` to `act₀ : G ⊗ E₀ ⟶ E₀`.
  let Q : Scheme.{u} := pullback ((snd G E₀).left ≫ E₀_T.hom) p.left
  let q_GE : Q ⟶ (G ⊗ E₀).left := pullback.fst ((snd G E₀).left ≫ E₀_T.hom) p.left
  have : Surjective q_GE := inferInstance
  have : Flat q_GE := inferInstance
  have : QuasiCompact q_GE := inferInstance
  have : EffectiveEpi q_GE := inferInstance
  let prE : Q ⟶ pullback E₀_T.hom p.left :=
    pullback.lift (q_GE ≫ (snd G E₀).left) (pullback.snd ((snd G E₀).left ≫ E₀_T.hom) p.left)
      (by rw [Category.assoc]; exact pullback.condition)
  have hpr_fst : prE ≫ pullback.fst E₀_T.hom p.left = q_GE ≫ (snd G E₀).left :=
    pullback.lift_fst _ _ _
  have hpr_snd : prE ≫ pullback.snd E₀_T.hom p.left =
      pullback.snd ((snd G E₀).left ≫ E₀_T.hom) p.left :=
    pullback.lift_snd _ _ _
  let Q_S : Over S := Over.mk (q_GE ≫ (G ⊗ E₀).hom)
  let hG_Q : Q_S ⟶ G := Over.homMk (q_GE ≫ (fst G E₀).left) (by simp [Q_S])
  let hE_Q : Q_S ⟶ x.E := Over.homMk (prE ≫ fDD.hom.left) (by
    dsimp only [Q_S, Over.mk_hom]
    rw [← Over.w x.π, ← Over.w p, ← Category.assoc, ← Category.assoc,
      Category.assoc prE, hfDD_pi, hpr_snd, ← pullback.condition, Category.assoc, Category.assoc]
    have hw : (snd G E₀).left ≫ E₀_T.hom ≫ T.hom = (G ⊗ E₀).hom := Over.w (snd G E₀)
    rw [hw])
  let α_act : Q ⟶ E₀.left := (lift hG_Q hE_Q ≫ γ[G, x.E]).left ≫ fDD.inv.hom.left ≫ q_E
  have hact_desc : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ Q), g₁ ≫ q_GE = g₂ ≫ q_GE →
      g₁ ≫ α_act = g₂ ≫ α_act := by
    intro Z g₁ g₂ hg
    let Z_S : Over S := Over.mk (g₁ ≫ q_GE ≫ (G ⊗ E₀).hom)
    let g₁_S : Z_S ⟶ Q_S := Over.homMk g₁ (by simp [Z_S, Q_S])
    let g₂_S : Z_S ⟶ Q_S := Over.homMk g₂ (by simp [Z_S, Q_S, reassoc_of% hg])
    let hZ : Z_S ⟶ G := g₁_S ≫ hG_Q
    have hhZ : g₂_S ≫ hG_Q = hZ := by
      ext; simp [hZ, g₁_S, g₂_S, hG_Q, reassoc_of% hg]
    let e₁ : Z_S ⟶ x.E := g₁_S ≫ hE_Q
    let e₂ : Z_S ⟶ x.E := g₂_S ≫ hE_Q
    let c_Z : Z_S ⟶ T' := e₂ ≫ x.π
    have hc : c_Z.left ≫ p.left = e₁.left ≫ (Over.mk x.π.left).hom ≫ p.left := by
      simp only [Over.comp_left, Category.assoc, Over.mk_hom, c_Z, e₁, e₂, g₁_S, g₂_S, hE_Q,
        Over.homMk_left, reassoc_of% hfDD_pi, ← pullback.condition]
      rw [reassoc_of% hpr_fst, reassoc_of% hg]
    have he₂_left : e₂.left = pullback.lift c_Z.left e₁.left hc ≫ DD.act := by
      have hc' : c_Z.left ≫ p.left =
          ((g₁ ≫ prE) ≫ fDD.hom.left) ≫ (Over.mk x.π.left).hom ≫ p.left := by
        simpa [e₁, g₁_S, hE_Q, Category.assoc] using hc
      have hact := fDD.lift_comp_act c_Z.left (g₁ ≫ prE) hc'
      have hrhs : pullback.lift ((g₁ ≫ prE) ≫ pullback.fst E₀_T.hom p.left) c_Z.left
          (by rw [Category.assoc, pullback.condition, hc']; simp [reassoc_of% hfDD_pi]) = g₂ ≫ prE := by
        apply pullback.hom_ext
        · simp only [pullback.lift_fst, Category.assoc, hpr_fst]
          exact (reassoc_of% hg) _
        · simp [c_Z, e₂, g₂_S, hE_Q, hfDD_pi, hpr_snd]
      rw [hrhs] at hact
      simpa [e₁, e₂, g₁_S, g₂_S, hE_Q, Category.assoc] using hact.symm
    have hleft := hDD_smul hZ c_Z e₁ hc e₂ he₂_left
    have hinv := fDD.inv.lift_act_comp_fst c_Z.left (lift hZ e₁ ≫ γ[G, x.E]).left (by
      dsimp only [Over.mk_hom]
      rw [← Over.comp_left_assoc, Category.assoc (lift hZ e₁), x.isTorsor.actOver,
        lift_snd_assoc, Over.comp_left, Category.assoc]
      exact hc)
    have hg₁_eq : g₁ ≫ α_act = (lift hZ e₁ ≫ γ[G, x.E]).left ≫ fDD.inv.hom.left ≫ q_E := by
      have hl : g₁_S ≫ lift hG_Q hE_Q = lift hZ e₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [hZ, e₁]
      have := congrArg (fun k => (k ≫ γ[G, x.E]).left ≫ fDD.inv.hom.left ≫ q_E) hl
      simpa only [Over.comp_left, Category.assoc, α_act, g₁_S, Over.homMk_left] using this
    have hg₂_eq : g₂ ≫ α_act = (lift hZ e₂ ≫ γ[G, x.E]).left ≫ fDD.inv.hom.left ≫ q_E := by
      have hl : g₂_S ≫ lift hG_Q hE_Q = lift hZ e₂ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [hhZ, e₂]
      have := congrArg (fun k => (k ≫ γ[G, x.E]).left ≫ fDD.inv.hom.left ≫ q_E) hl
      simpa only [Over.comp_left, Category.assoc, α_act, g₂_S, Over.homMk_left] using this
    rw [hg₁_eq, hg₂_eq, hleft, Category.assoc]
    exact hinv.symm
  let act₀_left : (G ⊗ E₀).left ⟶ E₀.left := EffectiveEpi.desc q_GE α_act hact_desc
  have hact₀_fac : q_GE ≫ act₀_left = α_act := EffectiveEpi.fac q_GE α_act hact_desc
  have hact₀_pi : act₀_left ≫ E₀_T.hom = (snd G E₀).left ≫ E₀_T.hom := by
    rw [← cancel_epi q_GE, reassoc_of% hact₀_fac]
    dsimp only [α_act, q_E]
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hinv_pi]
    have hact_pi : (lift hG_Q hE_Q ≫ γ[G, x.E]).left ≫ x.π.left = (hE_Q ≫ x.π).left := by
      have := congrArg CommaMorphism.left
        (show lift hG_Q hE_Q ≫ γ[G, x.E] ≫ x.π = hE_Q ≫ x.π by
          rw [x.isTorsor.actOver, lift_snd_assoc])
      simpa [Category.assoc] using this
    rw [← Category.assoc _ x.π.left, hact_pi]
    simp only [Over.comp_left, hE_Q, Over.homMk_left, Category.assoc, reassoc_of% hfDD_pi,
      ← pullback.condition]
    exact (reassoc_of% hpr_fst) E₀_T.hom
  let act₀ : G ⊗ E₀ ⟶ E₀ := Over.homMk act₀_left (by
    dsimp only [E₀, Over.mk_hom]
    rw [← Category.assoc, hact₀_pi, Category.assoc]
    exact Over.w (snd G E₀))
  have hactOver₀ : act₀ ≫ π₀ = snd G E₀ ≫ π₀ := by ext; exact hact₀_pi
  have hact₀_cond : ∀ {Z : Over S} (h : Z ⟶ G) (u : Z.left ⟶ pullback E₀_T.hom p.left)
      (hu : u ≫ q_E ≫ E₀.hom = Z.hom),
      (lift h (Over.homMk (u ≫ q_E) (by simpa [Category.assoc] using hu) : Z ⟶ E₀) ≫ act₀).left ≫
        E₀_T.hom = (u ≫ pullback.snd E₀_T.hom p.left) ≫ p.left := by
    intro Z h u hu
    rw [Over.comp_left, Category.assoc,
      show act₀.left ≫ E₀_T.hom = (snd G E₀).left ≫ E₀_T.hom from hact₀_pi,
      ← Over.comp_left_assoc, lift_snd]
    simp only [Over.homMk_left, Category.assoc, q_E, pullback.condition]
  have hact₀_pb :
      pullback.lift (q_GE ≫ act₀_left) (pullback.snd ((snd G E₀).left ≫ E₀_T.hom) p.left)
        (by rw [Category.assoc, hact₀_pi]; exact pullback.condition) =
      (lift hG_Q hE_Q ≫ γ[G, x.E]).left ≫ fDD.inv.hom.left := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc]
      exact hact₀_fac
    · simp only [pullback.lift_snd, Category.assoc, hinv_pi]
      have hact_pi : (lift hG_Q hE_Q ≫ γ[G, x.E]).left ≫ x.π.left = (hE_Q ≫ x.π).left := by
        have := congrArg CommaMorphism.left
          (show lift hG_Q hE_Q ≫ γ[G, x.E] ≫ x.π = hE_Q ≫ x.π by
            rw [x.isTorsor.actOver, lift_snd_assoc])
        simpa [Category.assoc] using this
      rw [hact_pi]
      simp only [Over.comp_left, hE_Q, Over.homMk_left, Category.assoc, hfDD_pi, hpr_snd]
  have hact₀_fDD :
      pullback.lift (q_GE ≫ act₀_left) (pullback.snd ((snd G E₀).left ≫ E₀_T.hom) p.left)
        (by rw [Category.assoc, hact₀_pi]; exact pullback.condition) ≫
        fDD.hom.left =
      (lift hG_Q hE_Q ≫ γ[G, x.E]).left := by
    rw [hact₀_pb, Category.assoc, hfDD_inv_hom, Category.comp_id]
  have hact₀_pt : ∀ {Z : Over S} (h : Z ⟶ G) (u : Z.left ⟶ pullback E₀_T.hom p.left)
      (e₀_Z : Z ⟶ E₀) (he₀ : e₀_Z.left = u ≫ q_E)
      (e_Z : Z ⟶ x.E) (he : e_Z.left = u ≫ fDD.hom.left),
      (lift h e₀_Z ≫ act₀).left = (lift h e_Z ≫ γ[G, x.E]).left ≫ fDD.inv.hom.left ≫ q_E ∧
      pullback.lift (lift h e₀_Z ≫ act₀).left (u ≫ pullback.snd E₀_T.hom p.left) (by
        rw [Over.comp_left, Category.assoc,
          show act₀.left ≫ E₀_T.hom = (snd G E₀).left ≫ E₀_T.hom from
            congrArg CommaMorphism.left hactOver₀,
          ← Over.comp_left_assoc, lift_snd, he₀, Category.assoc, pullback.condition,
          ← Category.assoc]) ≫
        fDD.hom.left = (lift h e_Z ≫ γ[G, x.E]).left := by
    intro Z h u e₀_Z he₀ e_Z he
    have hl_cond : (lift h e₀_Z).left ≫ (snd G E₀).left ≫ E₀_T.hom =
        (u ≫ pullback.snd E₀_T.hom p.left) ≫ p.left := by
      rw [← Over.comp_left_assoc, lift_snd, he₀, Category.assoc, pullback.condition,
        ← Category.assoc]
    let l : Z.left ⟶ Q := pullback.lift (lift h e₀_Z).left (u ≫ pullback.snd E₀_T.hom p.left) hl_cond
    have hl_q : l ≫ q_GE = (lift h e₀_Z).left := pullback.lift_fst _ _ _
    have hl_snd : l ≫ pullback.snd ((snd G E₀).left ≫ E₀_T.hom) p.left =
        u ≫ pullback.snd E₀_T.hom p.left := pullback.lift_snd _ _ _
    have hl_prE : l ≫ prE = u := by
      apply pullback.hom_ext
      · rw [Category.assoc, hpr_fst, ← Category.assoc, hl_q, ← Over.comp_left, lift_snd, he₀]
      · rw [Category.assoc, hpr_snd, hl_snd]
    let l_S : Z ⟶ Q_S := Over.homMk l (by
      dsimp only [Q_S, Over.mk_hom]
      rw [← Category.assoc, hl_q, Over.w])
    have hl_lift : l_S ≫ lift hG_Q hE_Q = lift h e_Z := by
      apply CartesianMonoidalCategory.hom_ext
      · ext
        change l ≫ (lift hG_Q hE_Q ≫ fst G x.E).left = (lift h e_Z ≫ fst G x.E).left
        rw [lift_fst, lift_fst]
        simp only [hG_Q, Over.homMk_left, ← Category.assoc, hl_q, ← Over.comp_left, lift_fst]
      · ext
        change l ≫ (lift hG_Q hE_Q ≫ snd G x.E).left = (lift h e_Z ≫ snd G x.E).left
        rw [lift_snd, lift_snd, he]
        simp only [hE_Q, Over.homMk_left, ← Category.assoc, hl_prE]
    have h1 : (lift h e₀_Z ≫ act₀).left =
        (lift h e_Z ≫ γ[G, x.E]).left ≫ fDD.inv.hom.left ≫ q_E := by
      change (lift h e₀_Z).left ≫ act₀_left = _
      rw [← hl_q, Category.assoc, hact₀_fac]
      have := congrArg (fun k => (k ≫ γ[G, x.E]).left ≫ fDD.inv.hom.left ≫ q_E) hl_lift
      simpa only [Over.comp_left, Category.assoc, α_act, l_S, Over.homMk_left] using this
    have h2 : pullback.lift (lift h e₀_Z ≫ act₀).left (u ≫ pullback.snd E₀_T.hom p.left) (by
          rw [Over.comp_left, Category.assoc,
            show act₀.left ≫ E₀_T.hom = (snd G E₀).left ≫ E₀_T.hom from
              congrArg CommaMorphism.left hactOver₀,
            ← Over.comp_left_assoc, lift_snd, he₀, Category.assoc, pullback.condition,
            ← Category.assoc]) ≫
          fDD.hom.left = (lift h e_Z ≫ γ[G, x.E]).left := by
      have hlt : pullback.lift (lift h e₀_Z ≫ act₀).left (u ≫ pullback.snd E₀_T.hom p.left) (by
            rw [Over.comp_left, Category.assoc,
              show act₀.left ≫ E₀_T.hom = (snd G E₀).left ≫ E₀_T.hom from
                congrArg CommaMorphism.left hactOver₀,
              ← Over.comp_left_assoc, lift_snd, he₀, Category.assoc, pullback.condition,
              ← Category.assoc]) =
          l ≫ pullback.lift (q_GE ≫ act₀_left) (pullback.snd ((snd G E₀).left ≫ E₀_T.hom) p.left)
            (by rw [Category.assoc, hact₀_pi]; exact pullback.condition) := by
        apply pullback.hom_ext
        · simp only [pullback.lift_fst, Category.assoc, ← Category.assoc l q_GE, hl_q]
          rfl
        · simp only [pullback.lift_snd, Category.assoc, hl_snd]
      rw [hlt, Category.assoc, hact₀_fDD]
      have := congrArg (fun k => (k ≫ γ[G, x.E]).left) hl_lift
      simpa only [Over.comp_left, Category.assoc, l_S, Over.homMk_left] using this
    exact ⟨h1, h2⟩
  exact ⟨eps₀, act₀, hactOver₀, heps₀_fac, hact₀_pt⟩

private theorem quotientSlice_descend_torsor_data {G P T T' : Over S} [GrpObj G] [ModObj G P]
    (p : T' ⟶ T) [Surjective p.left] [Flat p.left] [QuasiCompact p.left]
    (x : QuotientStackObj G P T') (DD : TauCeti.DescentDatum p.left (Over.mk x.π.left))
    (hDD_eps : DD.act ≫ x.eps.left =
      pullback.snd p.left ((Over.mk x.π.left).hom ≫ p.left) ≫ x.eps.left)
    (hDD_smul : ∀ {Z : Over S} (h : Z ⟶ G) (c : Z ⟶ T') (e : Z ⟶ x.E)
      (hc : c.left ≫ p.left = e.left ≫ (Over.mk x.π.left).hom ≫ p.left)
      (e' : Z ⟶ x.E), e'.left = pullback.lift c.left e.left hc ≫ DD.act →
      (lift h e' ≫ γ[G, x.E]).left =
        pullback.lift c.left (lift h e ≫ γ[G, x.E]).left (by
          dsimp only [Over.mk_hom]
          rw [← Over.comp_left_assoc, Category.assoc (lift h e), x.isTorsor.actOver,
            lift_snd_assoc, Over.comp_left, Category.assoc]
          exact hc) ≫ DD.act)
    (E₀_T : Over T.left)
    (fDD : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange p.left E₀_T) DD)
    [IsIso fDD.hom] :
    ∃ (act₀ : ModObj G (Over.mk (E₀_T.hom ≫ T.hom)))
      (isTorsor₀ : @IsFppfGTorsor S G T (Over.mk (E₀_T.hom ≫ T.hom)) _ act₀
        (Over.homMk E₀_T.hom rfl : Over.mk (E₀_T.hom ≫ T.hom) ⟶ T))
      (eps₀ : Over.mk (E₀_T.hom ≫ T.hom) ⟶ P)
      (isEquiv₀ : letI := act₀; IsModHom G eps₀),
      let y : QuotientStackObj G P T :=
        { E := Over.mk (E₀_T.hom ≫ T.hom)
          π := Over.homMk E₀_T.hom rfl
          act := act₀
          isTorsor := isTorsor₀
          eps := eps₀
          isEquivariant := isEquiv₀ }
      ∃ (e : pullbackObj p y ≅ x),
        e.hom.u.left =
          pullback.lift (pullback.fst y.π p).left (pullback.snd y.π p).left
            (by simpa [y] using congrArg CommaMorphism.left (pullback.condition (f := y.π) (g := p))) ≫
            fDD.hom.left := by
  have : IsIso fDD.hom.left := (Over.forget T'.left).map_isIso fDD.hom
  let E₀ : Over S := Over.mk (E₀_T.hom ≫ T.hom)
  let π₀ : E₀ ⟶ T := Over.homMk E₀_T.hom rfl
  let q_E : pullback E₀_T.hom p.left ⟶ E₀.left := pullback.fst E₀_T.hom p.left
  have : Surjective q_E := inferInstance
  have : Flat q_E := inferInstance
  have : QuasiCompact q_E := inferInstance
  have : EffectiveEpi q_E := inferInstance
  have hfDD_pi : fDD.hom.left ≫ x.π.left = pullback.snd E₀_T.hom p.left := by
    simpa using Over.w fDD.hom
  have hinv_pi : fDD.inv.hom.left ≫ pullback.snd E₀_T.hom p.left = x.π.left := by
    simpa using Over.w fDD.inv.hom
  have hfDD_inv_hom : fDD.inv.hom.left ≫ fDD.hom.left = 𝟙 x.E.left := by
    rw [← Over.comp_left, TauCeti.DescentDatum.Hom.inv_hom, IsIso.inv_hom_id, Over.id_left]; rfl
  have hfDD_hom_inv : fDD.hom.left ≫ fDD.inv.hom.left = 𝟙 (pullback E₀_T.hom p.left) := by
    rw [← Over.comp_left, TauCeti.DescentDatum.Hom.inv_hom, IsIso.hom_inv_id, Over.id_left]; rfl
  have hpb_hom : ∀ {Z : Scheme.{u}} {w : Z ⟶ S} (u : Z ⟶ pullback E₀_T.hom p.left),
      u ≫ q_E ≫ E₀.hom = w → (u ≫ fDD.hom.left) ≫ x.E.hom = w := by
    intro Z w u hu
    rw [Category.assoc, ← Over.w x.π, ← Over.w p, ← Category.assoc fDD.hom.left, hfDD_pi,
      ← Category.assoc (pullback.snd E₀_T.hom p.left), ← pullback.condition,
      Category.assoc (pullback.fst E₀_T.hom p.left)]
    exact hu
  obtain ⟨eps₀, act₀, hactOver₀, heps₀_fac, hact₀_pt⟩ :=
    quotientSlice_descend_eps_act p x DD hDD_eps hDD_smul E₀_T fDD
  have hact₀_pi : act₀.left ≫ E₀_T.hom = (snd G E₀).left ≫ E₀_T.hom :=
    congrArg CommaMorphism.left hactOver₀
  have hact₀_cond : ∀ {Z : Over S} (h : Z ⟶ G) (u : Z.left ⟶ pullback E₀_T.hom p.left)
      (hu : u ≫ q_E ≫ E₀.hom = Z.hom),
      (lift h (Over.homMk (u ≫ q_E) (by simpa [Category.assoc] using hu) : Z ⟶ E₀) ≫ act₀).left ≫
        E₀_T.hom = (u ≫ pullback.snd E₀_T.hom p.left) ≫ p.left := by
    intro Z h u hu
    rw [Over.comp_left, Category.assoc, hact₀_pi, ← Over.comp_left_assoc, lift_snd]
    simp only [Over.homMk_left, Category.assoc, q_E, pullback.condition]
  -- `ModObj G E₀` and `IsModHom G eps₀`.
  have hone_smul₀ : (η[G] ▷ E₀) ≫ act₀ = (λ_ E₀).hom := by
    rw [← cancel_epi (λ_ E₀).inv, Iso.inv_hom_id]
    ext
    rw [← cancel_epi q_E]
    let P₀_S : Over S := Over.mk (q_E ≫ E₀.hom)
    let h_η : P₀_S ⟶ G := toUnit P₀_S ≫ η[G]
    let e₀_P : P₀_S ⟶ E₀ := Over.homMk q_E rfl
    have hid_P₀ : 𝟙 (pullback E₀_T.hom p.left) ≫ q_E ≫ E₀.hom = P₀_S.hom :=
      Category.id_comp _
    let e_P : P₀_S ⟶ x.E := Over.homMk fDD.hom.left (by
      simpa [Category.id_comp] using hpb_hom (𝟙 (pullback E₀_T.hom p.left)) hid_P₀)
    have hpt := (hact₀_pt h_η (𝟙 (pullback E₀_T.hom p.left))
      e₀_P (Category.id_comp q_E).symm e_P (Category.id_comp fDD.hom.left).symm).1
    have hL : (lift h_η e₀_P ≫ act₀).left = q_E ≫ ((λ_ E₀).inv ≫ (η[G] ▷ E₀) ≫ act₀).left := by
      have hlift : lift h_η e₀_P = e₀_P ≫ (λ_ E₀).inv ≫ (η[G] ▷ E₀) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, Category.assoc, whiskerRight_fst, h_η]
          rw [← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ η[G]) (Subsingleton.elim (toUnit P₀_S) _)
        · simp only [lift_snd, Category.assoc, whiskerRight_snd, Category.comp_id,
            ← leftUnitor_hom, Iso.inv_hom_id, Category.comp_id]
      have := congrArg (fun k => (k ≫ act₀).left) hlift
      simpa only [Over.comp_left, Category.assoc, e₀_P, Over.homMk_left] using this
    have hR : (lift h_η e_P ≫ γ[G, x.E]).left = fDD.hom.left := by
      have hlift : lift h_η e_P ≫ γ[G, x.E] = e_P := by
        have hl : lift h_η e_P = e_P ≫ (λ_ x.E).inv ≫ (η[G] ▷ x.E) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [lift_fst, Category.assoc, whiskerRight_fst, h_η]
            rw [← Category.assoc, ← Category.assoc]
            exact congrArg (· ≫ η[G]) (Subsingleton.elim (toUnit P₀_S) _)
          · simp only [lift_snd, Category.assoc, whiskerRight_snd, Category.comp_id,
              ← leftUnitor_hom, Iso.inv_hom_id, Category.comp_id]
        rw [hl, Category.assoc, Category.assoc,
          show (η[G] ▷ x.E) ≫ γ[G, x.E] = (λ_ x.E).hom from ModObj.one_smul x.E]
        simp
      simpa [e_P] using congrArg CommaMorphism.left hlift
    rw [← hL, hpt, hR, ← Category.assoc, hfDD_hom_inv, Category.id_comp q_E, Over.id_left,
      Category.comp_id]
  have hmul_smul₀ : (μ[G] ▷ E₀) ≫ act₀ = (α_ G G E₀).hom ≫ (G ◁ act₀) ≫ act₀ := by
    ext
    let Q₂ : Scheme.{u} := pullback ((snd (G ⊗ G) E₀).left ≫ E₀_T.hom) p.left
    let q_GGE : Q₂ ⟶ ((G ⊗ G) ⊗ E₀).left := pullback.fst ((snd (G ⊗ G) E₀).left ≫ E₀_T.hom) p.left
    have : Surjective q_GGE := inferInstance
    have : Flat q_GGE := inferInstance
    have : QuasiCompact q_GGE := inferInstance
    have : EffectiveEpi q_GGE := inferInstance
    rw [← cancel_epi q_GGE]
    let Q₂_S : Over S := Over.mk (q_GGE ≫ ((G ⊗ G) ⊗ E₀).hom)
    let q₂_S : Q₂_S ⟶ (G ⊗ G) ⊗ E₀ := Over.homMk q_GGE rfl
    let h₁ : Q₂_S ⟶ G := q₂_S ≫ fst (G ⊗ G) E₀ ≫ fst G G
    let h₂ : Q₂_S ⟶ G := q₂_S ≫ fst (G ⊗ G) E₀ ≫ snd G G
    let u₂ : Q₂ ⟶ pullback E₀_T.hom p.left :=
      pullback.lift (q_GGE ≫ (snd (G ⊗ G) E₀).left)
        (pullback.snd ((snd (G ⊗ G) E₀).left ≫ E₀_T.hom) p.left)
        (by rw [Category.assoc]; exact pullback.condition)
    have hu₂_fst : u₂ ≫ q_E = q_GGE ≫ (snd (G ⊗ G) E₀).left := pullback.lift_fst _ _ _
    have hu₂_hom : u₂ ≫ q_E ≫ E₀.hom = Q₂_S.hom := by
      dsimp only [Q₂_S, Over.mk_hom]
      rw [← Category.assoc, hu₂_fst, Category.assoc, Over.w]
    let e₀_Q₂ : Q₂_S ⟶ E₀ := q₂_S ≫ snd (G ⊗ G) E₀
    let e_Q₂ : Q₂_S ⟶ x.E := Over.homMk (u₂ ≫ fDD.hom.left) (hpb_hom u₂ hu₂_hom)
    have he₀_Q₂ : e₀_Q₂.left = u₂ ≫ q_E := hu₂_fst.symm
    have hptL := (hact₀_pt (lift h₁ h₂ ≫ μ[G]) u₂ e₀_Q₂ he₀_Q₂ e_Q₂ rfl).1
    have hpt2 := (hact₀_pt h₂ u₂ e₀_Q₂ he₀_Q₂ e_Q₂ rfl).2
    let u₂' : Q₂ ⟶ pullback E₀_T.hom p.left :=
      pullback.lift (lift h₂ e₀_Q₂ ≫ act₀).left (u₂ ≫ pullback.snd E₀_T.hom p.left) (by
        rw [Over.comp_left, Category.assoc, hact₀_pi, ← Over.comp_left_assoc, lift_snd, he₀_Q₂,
          Category.assoc, pullback.condition, ← Category.assoc])
    have hu₂'_fst : u₂' ≫ q_E = (lift h₂ e₀_Q₂ ≫ act₀).left := pullback.lift_fst _ _ _
    have hptR := (hact₀_pt h₁ u₂' (lift h₂ e₀_Q₂ ≫ act₀) hu₂'_fst.symm
      (lift h₂ e_Q₂ ≫ γ[G, x.E]) hpt2.symm).1
    have hLHS : q_GGE ≫ ((μ[G] ▷ E₀) ≫ act₀).left = (lift (lift h₁ h₂ ≫ μ[G]) e₀_Q₂ ≫ act₀).left := by
      have hl : q₂_S ≫ (μ[G] ▷ E₀) = lift (lift h₁ h₂ ≫ μ[G]) e₀_Q₂ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerRight_fst, lift_fst]
          have : q₂_S ≫ fst (G ⊗ G) E₀ = lift h₁ h₂ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [h₁, h₂]
          rw [← Category.assoc, this]
        · simp [e₀_Q₂]
      have := congrArg (fun k => (k ≫ act₀).left) hl
      simpa only [Over.comp_left, Category.assoc, q₂_S, Over.homMk_left] using this
    have hRHS : q_GGE ≫ ((α_ G G E₀).hom ≫ (G ◁ act₀) ≫ act₀).left =
        (lift h₁ (lift h₂ e₀_Q₂ ≫ act₀) ≫ act₀).left := by
      have hl : q₂_S ≫ (α_ G G E₀).hom ≫ (G ◁ act₀) = lift h₁ (lift h₂ e₀_Q₂ ≫ act₀) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [h₁]
        · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
          have h2 : q₂_S ≫ (α_ G G E₀).hom ≫ snd G (G ⊗ E₀) = lift h₂ e₀_Q₂ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [h₂]
            · simp [e₀_Q₂]
          simpa only [Category.assoc] using congrArg (· ≫ act₀) h2
      have := congrArg (fun k => (k ≫ act₀).left) hl
      simpa only [Over.comp_left, Category.assoc, q₂_S, Over.homMk_left] using this
    rw [hLHS, hRHS, hptL, hptR]
    congr 2
    have hmul : lift (lift h₁ h₂ ≫ μ[G]) e_Q₂ ≫ γ[G, x.E] =
        lift h₁ (lift h₂ e_Q₂ ≫ γ[G, x.E]) ≫ γ[G, x.E] := by
      have h1 : lift (lift h₁ h₂ ≫ μ[G]) e_Q₂ = lift (lift h₁ h₂) e_Q₂ ≫ (μ[G] ▷ x.E) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      have h2 : lift h₁ (lift h₂ e_Q₂ ≫ γ[G, x.E]) =
          lift (lift h₁ h₂) e_Q₂ ≫ (α_ G G x.E).hom ≫ (G ◁ γ[G, x.E]) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
          have h3 : lift (lift h₁ h₂) e_Q₂ ≫ (α_ G G x.E).hom ≫ snd G (G ⊗ x.E) =
              lift h₂ e_Q₂ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          simpa only [Category.assoc] using (congrArg (· ≫ γ[G, x.E]) h3).symm
      rw [h1, h2, Category.assoc, Category.assoc, Category.assoc]
      exact congrArg (lift (lift h₁ h₂) e_Q₂ ≫ ·) (ModObj.mul_smul x.E)
    exact hmul
  let act₀_mod : ModObj G E₀ :=
    { smul := act₀
      one_smul := hone_smul₀
      mul_smul := hmul_smul₀ }
  have heps₀_mod : letI := act₀_mod; IsModHom G eps₀ := by
    let := act₀_mod
    refine { smul_hom := ?_ }
    ext
    let Q : Scheme.{u} := pullback ((snd G E₀).left ≫ E₀_T.hom) p.left
    let q_GE : Q ⟶ (G ⊗ E₀).left := pullback.fst ((snd G E₀).left ≫ E₀_T.hom) p.left
    have : Surjective q_GE := inferInstance
    have : Flat q_GE := inferInstance
    have : QuasiCompact q_GE := inferInstance
    have : EffectiveEpi q_GE := inferInstance
    rw [← cancel_epi q_GE]
    let prE : Q ⟶ pullback E₀_T.hom p.left :=
      pullback.lift (q_GE ≫ (snd G E₀).left) (pullback.snd ((snd G E₀).left ≫ E₀_T.hom) p.left)
        (by rw [Category.assoc]; exact pullback.condition)
    have hpr_fst : prE ≫ q_E = q_GE ≫ (snd G E₀).left := pullback.lift_fst _ _ _
    let Q_S : Over S := Over.mk (q_GE ≫ (G ⊗ E₀).hom)
    let hG_Q : Q_S ⟶ G := Over.homMk (q_GE ≫ (fst G E₀).left) (by simp [Q_S])
    have hpr_hom : prE ≫ q_E ≫ E₀.hom = Q_S.hom := by
      dsimp only [Q_S, Over.mk_hom]
      rw [← Category.assoc, hpr_fst, Category.assoc, Over.w]
    let e₀_Q : Q_S ⟶ E₀ := Over.homMk (prE ≫ q_E) (by simpa [Category.assoc] using hpr_hom)
    let hE_Q : Q_S ⟶ x.E := Over.homMk (prE ≫ fDD.hom.left) (hpb_hom prE hpr_hom)
    have hpt := (hact₀_pt hG_Q prE e₀_Q rfl hE_Q rfl).1
    have hlQ : lift hG_Q e₀_Q = Over.homMk q_GE rfl := by
      apply CartesianMonoidalCategory.hom_ext
      · ext; simp [hG_Q]
      · ext; simp [e₀_Q, hpr_fst]
    have hL : q_GE ≫ (act₀ ≫ eps₀).left = (lift hG_Q e₀_Q ≫ act₀).left ≫ eps₀.left := by
      rw [hlQ]; rfl
    change q_GE ≫ (act₀ ≫ eps₀).left = q_GE ≫ ((G ◁ eps₀) ≫ γ[G, P]).left
    rw [hL, hpt, Category.assoc, Category.assoc, heps₀_fac, reassoc_of% hfDD_inv_hom,
      Category.id_comp x.eps.left]
    have hcomm : (lift hG_Q hE_Q ≫ γ[G, x.E]).left ≫ x.eps.left =
        (lift hG_Q (hE_Q ≫ x.eps) ≫ γ[G, P]).left := by
      have h1 : lift hG_Q hE_Q ≫ γ[G, x.E] ≫ x.eps = lift hG_Q (hE_Q ≫ x.eps) ≫ γ[G, P] := by
        rw [x.isEquivariant.smul_hom]
        change lift hG_Q hE_Q ≫ (G ◁ x.eps) ≫ γ[G, P] = _
        have : lift hG_Q hE_Q ≫ (G ◁ x.eps) = lift hG_Q (hE_Q ≫ x.eps) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc, this]
      simpa only [Over.comp_left, Category.assoc] using congrArg CommaMorphism.left h1
    rw [hcomm]
    have hlift : lift hG_Q (hE_Q ≫ x.eps) = (Over.homMk q_GE rfl : Q_S ⟶ G ⊗ E₀) ≫ (G ◁ eps₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · ext; simp [hG_Q]
      · ext
        simp only [Over.comp_left, lift_snd, whiskerLeft_snd, hE_Q, Over.homMk_left,
          Category.assoc]
        rw [← heps₀_fac, ← Category.assoc, hpr_fst, Category.assoc]
    have := congrArg (fun k => (k ≫ γ[G, P]).left) hlift
    simpa only [Over.comp_left, Category.assoc, Over.homMk_left] using this
  -- `IsFppfGTorsor π₀` via `quotientSlice_descend_isFppfGTorsor`.
  let toE₀ : x.E ⟶ E₀ := Over.homMk (fDD.inv.hom.left ≫ q_E) (by
    dsimp only [E₀, Over.mk_hom]
    rw [Category.assoc, ← Category.assoc q_E, pullback.condition,
      ← Category.assoc fDD.inv.hom.left, ← Category.assoc fDD.inv.hom.left,
      hinv_pi, Category.assoc, Over.w p, Over.w x.π])
  have htoE₀_mod : letI := act₀_mod; IsModHom G toE₀ := by
    let := act₀_mod
    refine { smul_hom := ?_ }
    ext
    have hpt := (hact₀_pt (fst G x.E) ((snd G x.E).left ≫ fDD.inv.hom.left)
      (snd G x.E ≫ toE₀) (by simp only [Over.comp_left, toE₀, Over.homMk_left, Category.assoc]; rfl)
      (snd G x.E) (by rw [Category.assoc, hfDD_inv_hom, Category.comp_id])).1
    have hl₁ : lift (fst G x.E) (snd G x.E ≫ toE₀) = G ◁ toE₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hl₂ : lift (fst G x.E) (snd G x.E) = 𝟙 (G ⊗ x.E) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hl₁, hl₂, Category.id_comp] at hpt
    exact hpt.symm
  have isTorsor₀ : @IsFppfGTorsor S G T E₀ _ act₀_mod π₀ :=
    quotientSlice_descend_isFppfGTorsor p x DD E₀_T fDD act₀_mod hactOver₀ toE₀ rfl htoE₀_mod
  -- Assemble `y` and `e : pullbackObj p y ≅ x`.
  let y : QuotientStackObj G P T :=
    { E := E₀
      π := π₀
      act := act₀_mod
      isTorsor := isTorsor₀
      eps := eps₀
      isEquivariant := heps₀_mod }
  let pbToP₀ : (pullback π₀ p).left ⟶ pullback E₀_T.hom p.left :=
    pullback.lift (pullback.fst π₀ p).left (pullback.snd π₀ p).left
      (by simpa [π₀] using congrArg CommaMorphism.left (pullback.condition (f := π₀) (g := p)))
  have hpbToP₀_fst : pbToP₀ ≫ q_E = (pullback.fst π₀ p).left := pullback.lift_fst _ _ _
  have hpbToP₀_snd : pbToP₀ ≫ pullback.snd E₀_T.hom p.left = (pullback.snd π₀ p).left :=
    pullback.lift_snd _ _ _
  let e_u : pullback π₀ p ⟶ x.E := Over.homMk (pbToP₀ ≫ fDD.hom.left) (by
    rw [← Over.w x.π, ← Over.w p, ← Category.assoc, ← Category.assoc, Category.assoc pbToP₀,
      hfDD_pi, hpbToP₀_snd, Category.assoc, Over.w p, Over.w])
  let e_u_inv : x.E ⟶ pullback π₀ p :=
    pullback.lift toE₀ x.π (by
      ext
      simp only [Over.comp_left, toE₀, π₀, Over.homMk_left, Category.assoc, q_E,
        pullback.condition, reassoc_of% hinv_pi])
  have he_u_hom_inv : e_u ≫ e_u_inv = 𝟙 (pullback π₀ p) := by
    apply pullback.hom_ext
    · ext
      change (e_u ≫ e_u_inv ≫ pullback.fst π₀ p).left =
        (𝟙 (pullback π₀ p) ≫ pullback.fst π₀ p).left
      rw [pullback.lift_fst]
      simp only [Over.comp_left, Category.id_comp, e_u, toE₀, Over.homMk_left, Category.assoc]
      rw [← Category.assoc fDD.hom.left, hfDD_hom_inv, Category.id_comp q_E, hpbToP₀_fst]
    · ext
      change (e_u ≫ e_u_inv ≫ pullback.snd π₀ p).left =
        (𝟙 (pullback π₀ p) ≫ pullback.snd π₀ p).left
      rw [pullback.lift_snd]
      simp only [Over.comp_left, Category.id_comp, e_u, Over.homMk_left,
        Category.assoc, hfDD_pi, hpbToP₀_snd]
  have he_u_inv_hom : e_u_inv ≫ e_u = 𝟙 x.E := by
    ext
    simp only [Over.comp_left, Over.id_left, e_u, Over.homMk_left, ← Category.assoc]
    have hfst_eu : (e_u_inv ≫ pullback.fst π₀ p).left = fDD.inv.hom.left ≫ q_E := by
      rw [pullback.lift_fst]; rfl
    have hsnd_eu : (e_u_inv ≫ pullback.snd π₀ p).left = x.π.left := by
      rw [pullback.lift_snd]
    have h1 : e_u_inv.left ≫ pbToP₀ = fDD.inv.hom.left := by
      apply pullback.hom_ext
      · rw [Category.assoc, hpbToP₀_fst, ← Over.comp_left, hfst_eu]
      · rw [Category.assoc, hpbToP₀_snd, ← Over.comp_left, hsnd_eu, hinv_pi]
    rw [h1, hfDD_inv_hom]
  have he_u_overT : e_u ≫ x.π = pullback.snd π₀ p := by
    ext; simp [e_u, Category.assoc, hfDD_pi, hpbToP₀_snd]
  have he_u_comm : e_u ≫ x.eps = pullback.fst π₀ p ≫ eps₀ := by
    ext
    simp only [Over.comp_left, e_u, Over.homMk_left, Category.assoc]
    rw [← heps₀_fac, ← Category.assoc, hpbToP₀_fst]
  have he_u_equiv :
      letI : ModObj G (pullback π₀ p) := pullbackModObj π₀ p hactOver₀
      IsModHom G e_u := by
    let : ModObj G (pullback π₀ p) := pullbackModObj π₀ p hactOver₀
    refine { smul_hom := ?_ }
    ext
    have hpt := (hact₀_pt (fst G (pullback π₀ p)) ((snd G (pullback π₀ p)).left ≫ pbToP₀)
      (snd G (pullback π₀ p) ≫ pullback.fst π₀ p)
      (by simp only [Over.comp_left, Category.assoc, ← hpbToP₀_fst]; rfl)
      (snd G (pullback π₀ p) ≫ e_u) (by simp [e_u, Category.assoc])).2
    have hsmul_pb : (pullbackSMul π₀ p hactOver₀).left ≫ pbToP₀ =
        pullback.lift (lift (fst G (pullback π₀ p))
            (snd G (pullback π₀ p) ≫ pullback.fst π₀ p) ≫ act₀).left
          (((snd G (pullback π₀ p)).left ≫ pbToP₀) ≫ pullback.snd E₀_T.hom p.left) (by
            rw [Over.comp_left, Category.assoc, hact₀_pi, ← Over.comp_left_assoc, lift_snd]
            simp only [Over.comp_left, Category.assoc, ← hpbToP₀_fst, q_E, pullback.condition]) := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst]
        rw [show pbToP₀ ≫ pullback.fst E₀_T.hom p.left = (pullback.fst π₀ p).left from hpbToP₀_fst]
        have h1 : pullbackSMul π₀ p hactOver₀ ≫ pullback.fst π₀ p =
            lift (fst G (pullback π₀ p)) (snd G (pullback π₀ p) ≫ pullback.fst π₀ p) ≫ act₀ :=
          pullback.lift_fst _ _ _
        exact congrArg CommaMorphism.left h1
      · simp only [Category.assoc, hpbToP₀_snd, pullback.lift_snd]
        have h2 : pullbackSMul π₀ p hactOver₀ ≫ pullback.snd π₀ p =
            snd G (pullback π₀ p) ≫ pullback.snd π₀ p := pullback.lift_snd _ _ _
        exact congrArg CommaMorphism.left h2
    have hG_eu : lift (fst G (pullback π₀ p)) (snd G (pullback π₀ p) ≫ e_u) = G ◁ e_u := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    change (pullbackSMul π₀ p hactOver₀).left ≫ pbToP₀ ≫ fDD.hom.left = ((G ◁ e_u) ≫ γ[G, x.E]).left
    rw [← Category.assoc, hsmul_pb, hpt, hG_eu]
  let e_hom : pullbackObj p y ⟶ x :=
    { u := e_u
      overT := he_u_overT
      isIso := ⟨⟨e_u_inv, he_u_hom_inv, he_u_inv_hom⟩⟩
      equivariant := he_u_equiv
      commutes := he_u_comm }
  let e_obj : pullbackObj p y ≅ x :=
    { hom := e_hom
      inv := @Groupoid.inv _ (quotientStackGroupoid G P T') _ _ e_hom
      hom_inv_id := @Groupoid.comp_inv _ (quotientStackGroupoid G P T') _ _ e_hom
      inv_hom_id := @Groupoid.inv_comp _ (quotientStackGroupoid G P T') _ _ e_hom }
  exact ⟨act₀_mod, isTorsor₀, eps₀, heps₀_mod, e_obj, rfl⟩

/-- If `G` is affine over `S`, the slice quotient stack `[P/G]` on `Sch/S` satisfies effective
descent for any single surjective, flat, quasi-compact morphism `p : T' ⟶ T` in `Sch/S`. -/
@[blueprint "def.stack_layer.quotient_stack.slice_is_stack_for_fpqc_singleton"]
theorem quotientSlice_isStackFor_fpqc_singleton (G P : Over S) [GrpObj G] [ModObj G P]
    [IsAffineHom G.hom] {T T' : Over S} (p : T' ⟶ T)
    [Surjective p.left] [Flat p.left] [QuasiCompact p.left] :
    (quotientSlice G P).IsStackFor (Presieve.singleton p) := by
  have hsing : Presieve.singleton p =
      Presieve.ofArrows (fun (_ : PUnit.{1}) => T') (fun _ => p) := by
    funext Z f
    exact propext ⟨fun h => by cases h; exact Presieve.ofArrows.mk PUnit.unit,
      fun h => by cases h; exact Presieve.singleton_self p⟩
  rw [hsing, Pseudofunctor.isStackFor_ofArrows_iff]
  have hcov : Sieve.generate (Presieve.singleton p) ∈ (Scheme.fpqcTopology.over S) T := by
    rw [GrothendieckTopology.mem_over_iff]
    refine Scheme.fpqcTopology.superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck p.left.singleton_mem_fpqcPrecoverage)
    rw [Sieve.generate_le_iff]
    rintro Z _ ⟨⟩
    rw [Sieve.overEquiv_iff]
    exact ⟨T', Over.homMk (𝟙 T'.left) (by simp), p,
      Presieve.singleton_self p, by ext; simp⟩
  have hff : Nonempty ((quotientSlice G P).toDescentData
      (fun (_ : PUnit.{1}) => p)).FullyFaithful := by
    have : (quotientSlice G P).IsPrestack (Scheme.fpqcTopology.over S) :=
      quotientSlice_isPrestack G P
    have hpreFor : (quotientSlice G P).IsPrestackFor (Presieve.singleton p) :=
      Pseudofunctor.isPrestackFor (quotientSlice G P) (Presieve.singleton p) hcov
    rwa [hsing, Pseudofunctor.isPrestackFor_ofArrows_iff] at hpreFor
  have : ((quotientSlice G P).toDescentData (fun (_ : PUnit.{1}) => p)).Full :=
    hff.some.full
  have : ((quotientSlice G P).toDescentData (fun (_ : PUnit.{1}) => p)).Faithful :=
    hff.some.faithful
  have : ((quotientSlice G P).toDescentData (fun (_ : PUnit.{1}) => p)).EssSurj := by
    refine ⟨fun D => ?_⟩
    let x : QuotientStackObj G P T' := D.obj PUnit.unit
    -- Step 1: `x.π.left` is an affine morphism because `G.hom` is affine and `x.π` is an fppf G-torsor.
    have hx_aff : IsAffineHom x.π.left := by
      have hpb_GE : IsPullback (fst G x.E).left (snd G x.E).left G.hom x.E.hom := by
        refine IsPullback.of_isLimit (c := PullbackCone.mk (fst G x.E).left (snd G x.E).left
            (by rw [Over.w, Over.w]))
          (PullbackCone.IsLimit.mk _ (fun s => ?_) ?_ ?_ ?_)
        · exact (lift (Over.homMk s.fst rfl : Over.mk (s.fst ≫ G.hom) ⟶ G)
            (Over.homMk s.snd s.condition.symm : Over.mk (s.fst ≫ G.hom) ⟶ x.E)).left
        · intro s
          have := congrArg CommaMorphism.left
            (lift_fst (Over.homMk s.fst rfl : Over.mk (s.fst ≫ G.hom) ⟶ G)
              (Over.homMk s.snd s.condition.symm : Over.mk (s.fst ≫ G.hom) ⟶ x.E))
          simpa only [Over.comp_left, Over.homMk_left] using this
        · intro s
          have := congrArg CommaMorphism.left
            (lift_snd (Over.homMk s.fst rfl : Over.mk (s.fst ≫ G.hom) ⟶ G)
              (Over.homMk s.snd s.condition.symm : Over.mk (s.fst ≫ G.hom) ⟶ x.E))
          simpa only [Over.comp_left, Over.homMk_left] using this
        · intro s m hm₁ hm₂
          let m' : Over.mk (s.fst ≫ G.hom) ⟶ G ⊗ x.E :=
            Over.homMk m (by rw [← Over.w (fst G x.E), ← Category.assoc, hm₁]; rfl)
          have hm' : m' = lift (Over.homMk s.fst rfl : Over.mk (s.fst ≫ G.hom) ⟶ G)
              (Over.homMk s.snd s.condition.symm : Over.mk (s.fst ≫ G.hom) ⟶ x.E) := by
            apply CartesianMonoidalCategory.hom_ext
            · ext; simpa [m'] using hm₁
            · ext; simpa [m'] using hm₂
          exact congrArg CommaMorphism.left hm'
      have hsnd_aff : IsAffineHom (snd G x.E).left :=
        isAffineHom_isStableUnderBaseChange.of_isPullback hpb_GE (inferInstance : IsAffineHom G.hom)
      have hpb_snd_aff : IsAffineHom (pullback.snd x.π.left x.π.left) := by
        have : IsIso (fppfTorsorMap x.π x.isTorsor.actOver) := x.isTorsor.isTorsorIso
        have hcomp : inv (fppfTorsorMap x.π x.isTorsor.actOver) ≫ (snd G x.E).left =
            pullback.snd x.π.left x.π.left := by
          rw [IsIso.inv_comp_eq]; exact (pullback.lift_snd _ _ _).symm
        rw [← hcomp]
        infer_instance
      have : IsZariskiLocalAtTarget @IsAffineHom.{u} :=
        @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
      have : MorphismProperty.DescendsAlong @IsAffineHom.{u}
          (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
        IsAffineHom.descendsAlong_surjective_inf_flat_inf_quasiCompact
      have : MorphismProperty.DescendsAlong @IsAffineHom.{u}
          (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
        @instDescendsAlongSchemeMinMorphismPropertySurjectiveFlatLocallyOfFinitePresentationOfQuasiCompactOfIsZariskiLocalAtTarget
          @IsAffineHom.{u} ‹_› ‹_›
      have : Flat x.π.left := x.isTorsor.isFlat
      have : Surjective x.π.left := x.isTorsor.isSurjective
      have : LocallyOfFinitePresentation x.π.left := x.isTorsor.locallyOfFinitePresentation
      exact MorphismProperty.of_isPullback_of_descendsAlong
        (P := @IsAffineHom.{u}) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
        (IsPullback.of_hasPullback x.π.left x.π.left).flip
        ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hpb_snd_aff
    -- Step 2: Build `dAct` and the `TauCeti.DescentDatum p.left (Over.mk x.π.left)`.
    have hpullHom_fst : ∀ {Z' Z : Over S} (k : Z' ⟶ Z) {g₁ g₂ : Z ⟶ T'}
        (h : pullbackObj g₁ x ⟶ pullbackObj g₂ x),
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P)
          (f₁ := g₁) (f₂ := g₂) (M₁ := D.obj PUnit.unit) (M₂ := D.obj PUnit.unit)
          h k (k ≫ g₁) (k ≫ g₂) rfl rfl).u ≫ pullback.fst x.π (k ≫ g₂) =
        pullback.map x.π (k ≫ g₁) x.π g₁ (𝟙 x.E) k (𝟙 T') (by simp) (by simp) ≫
          h.u ≫ pullback.fst x.π g₂ := by
      intro Z' Z k g₁ g₂ h
      change ((((quotientSlice G P).mapComp' g₁.op.toLoc k.op.toLoc
          (g₁.op.toLoc ≫ k.op.toLoc) rfl).hom.toNatTrans.app (D.obj PUnit.unit) ≫
          ((quotientSlice G P).map k.op.toLoc).toFunctor.map h ≫
          ((quotientSlice G P).mapComp' g₂.op.toLoc k.op.toLoc
            (g₂.op.toLoc ≫ k.op.toLoc) rfl).inv.toNatTrans.app (D.obj PUnit.unit)).u) ≫
          pullback.fst x.π (k ≫ g₂) = _
      rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
      dsimp only [quotientSlice, LocallyDiscrete.mkPseudofunctor_mapComp,
        LocallyDiscrete.mkPseudofunctor_map, Quiver.Hom.toLoc_as, unop_op]
      change (((pullbackCompIso k g₁).hom.app x ≫ (pullbackFunctor k).map h ≫
        (pullbackCompIso k g₂).inv.app x).u) ≫ pullback.fst x.π (k ≫ g₂) = _
      dsimp only [pullbackCompIso, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
        pullbackCompIsoApp, pullbackCompHom, pullbackCompInv, pullbackFunctor, pullbackHom]
      let hu : pullback x.π g₁ ⟶ pullback x.π g₂ := h.u
      have hover : hu ≫ pullback.snd x.π g₂ = pullback.snd x.π g₁ := h.overT
      change (((pullbackLeftPullbackSndIso x.π g₁ k).inv ≫
          pullback.map (pullback.snd x.π g₁) k (pullback.snd x.π g₂) k hu (𝟙 Z') (𝟙 Z)
            (by simpa using hover.symm) (by simp) ≫
          (pullbackLeftPullbackSndIso x.π g₂ k).hom) ≫ pullback.fst x.π (k ≫ g₂)) = _
      rw [Category.assoc (pullbackLeftPullbackSndIso x.π g₁ k).inv,
        Category.assoc (pullback.map _ _ _ _ _ _ _ _ _),
        pullbackLeftPullbackSndIso_hom_fst, pullback.lift_fst_assoc,
        Category.assoc (pullback.fst _ _)]
      have hl : (pullbackLeftPullbackSndIso x.π g₁ k).inv ≫
          pullback.fst (pullback.snd x.π g₁) k =
          pullback.map x.π (k ≫ g₁) x.π g₁ (𝟙 x.E) k (𝟙 T') (by simp) (by simp) := by
        apply pullback.hom_ext
        · simp [pullbackLeftPullbackSndIso_inv_fst]
        · simp [pullbackLeftPullbackSndIso_inv_fst_snd]
      rw [← Category.assoc (pullbackLeftPullbackSndIso x.π g₁ k).inv, hl]
      rfl
    let dHom : ∀ {Z : Over S} (g₁ g₂ : Z ⟶ T') (_hg : g₁ ≫ p = g₂ ≫ p),
        pullbackObj g₁ x ⟶ pullbackObj g₂ x := fun g₁ g₂ hg =>
      D.hom (g₂ ≫ p) g₁ g₂ hg rfl
    let dHomU : ∀ {Z : Over S} (g₁ g₂ : Z ⟶ T') (_hg : g₁ ≫ p = g₂ ≫ p),
        pullback x.π g₁ ⟶ pullback x.π g₂ := fun g₁ g₂ hg =>
      (dHom g₁ g₂ hg).u
    let dAct : ∀ {Z : Over S} (g₁ g₂ : Z ⟶ T') (_hg : g₁ ≫ p = g₂ ≫ p)
        (e : Z ⟶ x.E) (_he : e ≫ x.π = g₁), Z ⟶ x.E := fun g₁ g₂ hg e he =>
      pullback.lift e (𝟙 _) (by simpa using he) ≫
        dHomU g₁ g₂ hg ≫ pullback.fst x.π g₂
    have dAct_pi : ∀ {Z : Over S} (g₁ g₂ : Z ⟶ T') (hg : g₁ ≫ p = g₂ ≫ p)
        (e : Z ⟶ x.E) (he : e ≫ x.π = g₁), dAct g₁ g₂ hg e he ≫ x.π = g₂ := by
      intro Z g₁ g₂ hg e he
      dsimp only [dAct]
      rw [Category.assoc, Category.assoc, pullback.condition]
      have hov : dHomU g₁ g₂ hg ≫ pullback.snd x.π g₂ = pullback.snd x.π g₁ :=
        (dHom g₁ g₂ hg).overT
      rw [← Category.assoc (dHomU g₁ g₂ hg), hov, pullback.lift_snd_assoc, Category.id_comp]
    have dAct_self : ∀ {Z : Over S} (g : Z ⟶ T') (e : Z ⟶ x.E) (he : e ≫ x.π = g),
        dAct g g rfl e he = e := by
      intro Z g e he
      dsimp only [dAct]
      have hself : dHomU g g rfl = 𝟙 (pullback x.π g) :=
        congrArg QuotientStackHom.u (D.hom_self (g ≫ p) g rfl)
      rw [hself, Category.id_comp (pullback.fst x.π g), pullback.lift_fst]
    have dAct_comp : ∀ {Z : Over S} (g₁ g₂ g₃ : Z ⟶ T') (hg₁₂ : g₁ ≫ p = g₂ ≫ p)
        (hg₂₃ : g₂ ≫ p = g₃ ≫ p) (e : Z ⟶ x.E) (he : e ≫ x.π = g₁),
        dAct g₂ g₃ hg₂₃ (dAct g₁ g₂ hg₁₂ e he) (dAct_pi g₁ g₂ hg₁₂ e he) =
          dAct g₁ g₃ (hg₁₂.trans hg₂₃) e he := by
      intro Z g₁ g₂ g₃ hg₁₂ hg₂₃ e he
      have hpi₁₂ : (pullback.lift e (𝟙 Z) (by simpa using he) ≫ dHomU g₁ g₂ hg₁₂ ≫
          pullback.fst x.π g₂) ≫ x.π = 𝟙 Z ≫ g₂ := by
        rw [Category.id_comp g₂]; exact dAct_pi g₁ g₂ hg₁₂ e he
      dsimp only [dAct]
      have hlift : pullback.lift
          (pullback.lift e (𝟙 Z) (by simpa using he) ≫ dHomU g₁ g₂ hg₁₂ ≫
            pullback.fst x.π g₂) (𝟙 Z) hpi₁₂ =
          pullback.lift e (𝟙 Z) (by simpa using he) ≫ dHomU g₁ g₂ hg₁₂ := by
        apply pullback.hom_ext
        · simp
        · simp only [pullback.lift_snd]
          have hov : dHomU g₁ g₂ hg₁₂ ≫ pullback.snd x.π g₂ = pullback.snd x.π g₁ :=
            (dHom g₁ g₂ hg₁₂).overT
          rw [Category.assoc, hov, pullback.lift_snd]
      rw [hlift, Category.assoc]
      have hhom_eq : dHomU g₁ g₂ hg₁₂ ≫ dHomU g₂ g₃ hg₂₃ =
          dHomU g₁ g₃ (hg₁₂.trans hg₂₃) := by
        have h1 : D.hom (g₂ ≫ p) (i₁ := PUnit.unit) (i₂ := PUnit.unit) g₁ g₂ hg₁₂ rfl =
            D.hom (g₃ ≫ p) (i₁ := PUnit.unit) (i₂ := PUnit.unit) g₁ g₂ (hg₁₂.trans hg₂₃) hg₂₃ := by
          have hq : ∀ (q₁ q₂ : Z ⟶ T) (h₁ : g₁ ≫ p = q₁) (h₂ : g₂ ≫ p = q₁)
              (h₁' : g₁ ≫ p = q₂) (h₂' : g₂ ≫ p = q₂), q₁ = q₂ →
              D.hom q₁ (i₁ := PUnit.unit) (i₂ := PUnit.unit) g₁ g₂ h₁ h₂ =
              D.hom q₂ (i₁ := PUnit.unit) (i₂ := PUnit.unit) g₁ g₂ h₁' h₂' := by
            rintro _ _ _ _ _ _ rfl; rfl
          exact hq (g₂ ≫ p) (g₃ ≫ p) hg₁₂ rfl (hg₁₂.trans hg₂₃) hg₂₃ hg₂₃
        have hcomp := congrArg QuotientStackHom.u
          (D.hom_comp (g₃ ≫ p) (i₁ := PUnit.unit) (i₂ := PUnit.unit) (i₃ := PUnit.unit)
            g₁ g₂ g₃ (hg₁₂.trans hg₂₃) hg₂₃ rfl)
        change (D.hom (g₂ ≫ p) (i₁ := PUnit.unit) (i₂ := PUnit.unit) g₁ g₂ hg₁₂ rfl).u ≫
          (D.hom (g₃ ≫ p) (i₁ := PUnit.unit) (i₂ := PUnit.unit) g₂ g₃ hg₂₃ rfl).u = _
        rw [h1]
        exact hcomp
      rw [← Category.assoc (dHomU g₁ g₂ hg₁₂), hhom_eq]
    have dAct_natural : ∀ {Z' Z : Over S} (k : Z' ⟶ Z) (g₁ g₂ : Z ⟶ T') (hg : g₁ ≫ p = g₂ ≫ p)
        (e : Z ⟶ x.E) (he : e ≫ x.π = g₁),
        k ≫ dAct g₁ g₂ hg e he =
          dAct (k ≫ g₁) (k ≫ g₂) (by rw [Category.assoc, hg, Category.assoc]) (k ≫ e)
            (by rw [Category.assoc, he]) := by
      intro Z' Z k g₁ g₂ hg e he
      dsimp only [dAct]
      have hph : Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P)
          (f₁ := g₁) (f₂ := g₂) (M₁ := D.obj PUnit.unit) (M₂ := D.obj PUnit.unit)
          (dHom g₁ g₂ hg) k (k ≫ g₁) (k ≫ g₂) rfl rfl =
          dHom (k ≫ g₁) (k ≫ g₂) (by rw [Category.assoc, hg, Category.assoc]) :=
        D.pullHom_hom k (g₂ ≫ p) ((k ≫ g₂) ≫ p) (by simp) g₁ g₂ hg rfl (k ≫ g₁) (k ≫ g₂) rfl rfl
      have hfst : dHomU (k ≫ g₁) (k ≫ g₂) (by rw [Category.assoc, hg, Category.assoc]) ≫
          pullback.fst x.π (k ≫ g₂) =
          pullback.map x.π (k ≫ g₁) x.π g₁ (𝟙 x.E) k (𝟙 T') (by simp) (by simp) ≫
            dHomU g₁ g₂ hg ≫ pullback.fst x.π g₂ := by
        have h := hpullHom_fst k (dHom g₁ g₂ hg)
        rw [hph] at h
        exact h
      rw [hfst]
      have hlift : pullback.lift (k ≫ e) (𝟙 Z') (by simp [he]) ≫
          pullback.map x.π (k ≫ g₁) x.π g₁ (𝟙 x.E) k (𝟙 T') (by simp) (by simp) =
          k ≫ pullback.lift e (𝟙 Z) (by simpa using he) := by
        apply pullback.hom_ext <;> simp
      rw [← Category.assoc (pullback.lift (k ≫ e) (𝟙 Z') _), hlift, Category.assoc]
    have dAct_eps : ∀ {Z : Over S} (g₁ g₂ : Z ⟶ T') (hg : g₁ ≫ p = g₂ ≫ p)
        (e : Z ⟶ x.E) (he : e ≫ x.π = g₁),
        dAct g₁ g₂ hg e he ≫ x.eps = e ≫ x.eps := by
      intro Z g₁ g₂ hg e he
      dsimp only [dAct]
      have hcomm : dHomU g₁ g₂ hg ≫ pullback.fst x.π g₂ ≫ x.eps = pullback.fst x.π g₁ ≫ x.eps :=
        (dHom g₁ g₂ hg).commutes
      rw [Category.assoc, Category.assoc, hcomm, pullback.lift_fst_assoc]
    have dAct_smul : ∀ {Z : Over S} (g₁ g₂ : Z ⟶ T') (hg : g₁ ≫ p = g₂ ≫ p)
        (e : Z ⟶ x.E) (he : e ≫ x.π = g₁) (h : Z ⟶ G),
        lift h (dAct g₁ g₂ hg e he) ≫ γ[G, x.E] =
          dAct g₁ g₂ hg (lift h e ≫ γ[G, x.E])
            (by rw [Category.assoc, x.isTorsor.actOver, lift_snd_assoc, he]) := by
      intro Z g₁ g₂ hg e he h
      dsimp only [dAct]
      let dh : pullback x.π g₁ ⟶ pullback x.π g₂ := dHomU g₁ g₂ hg
      have heq : pullbackSMul x.π g₁ x.isTorsor.actOver ≫ dh =
          (G ◁ dh) ≫ pullbackSMul x.π g₂ x.isTorsor.actOver := (dHom g₁ g₂ hg).equivariant.smul_hom
      have h1 : lift h (pullback.lift e (𝟙 Z) (by simpa using he)) ≫
          pullbackSMul x.π g₁ x.isTorsor.actOver =
          pullback.lift (lift h e ≫ γ[G, x.E]) (𝟙 Z)
            (by rw [Category.assoc, x.isTorsor.actOver, lift_snd_assoc, he, Category.id_comp]) := by
        apply pullback.hom_ext
        · have hfst : pullbackSMul x.π g₁ x.isTorsor.actOver ≫ pullback.fst x.π g₁ =
              (G ◁ pullback.fst x.π g₁) ≫ γ[G, x.E] := pullback.lift_fst _ _ _
          rw [Category.assoc, hfst, pullback.lift_fst]
          have : lift h (pullback.lift e (𝟙 Z) (by simpa using he)) ≫ (G ◁ pullback.fst x.π g₁) =
              lift h e := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [← Category.assoc, this]
        · simp [pullbackSMul]
      change lift h (pullback.lift e (𝟙 Z) _ ≫ dh ≫ pullback.fst x.π g₂) ≫ γ[G, x.E] =
        pullback.lift (lift h e ≫ γ[G, x.E]) (𝟙 Z) _ ≫ dh ≫ pullback.fst x.π g₂
      rw [← h1, Category.assoc, ← Category.assoc (pullbackSMul x.π g₁ _), heq, Category.assoc]
      have h2 : pullbackSMul x.π g₂ x.isTorsor.actOver ≫ pullback.fst x.π g₂ =
          (G ◁ pullback.fst x.π g₂) ≫ γ[G, x.E] := pullback.lift_fst _ _ _
      rw [h2, ← Category.assoc (G ◁ dh), ← whiskerLeft_comp]
      have h3 : lift h (pullback.lift e (𝟙 Z) (by simpa using he) ≫ dh ≫ pullback.fst x.π g₂) =
          lift h (pullback.lift e (𝟙 Z) (by simpa using he)) ≫
            (G ◁ (dh ≫ pullback.fst x.π g₂)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc (lift h _), ← h3]
    let A_S : Over S := Over.mk (pullback.fst p.left (x.π.left ≫ p.left) ≫ T'.hom)
    let f₂_A : A_S ⟶ T' := Over.homMk (pullback.fst p.left (x.π.left ≫ p.left)) rfl
    let e_A : A_S ⟶ x.E := Over.homMk (pullback.snd p.left (x.π.left ≫ p.left)) (by
      have hcond := pullback.condition (f := p.left) (g := x.π.left ≫ p.left)
      dsimp only [A_S, Over.mk_hom]
      rw [← Over.w x.π, ← Over.w p, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        Category.assoc (pullback.snd _ _), ← hcond])
    let f₁_A : A_S ⟶ T' := e_A ≫ x.π
    have hfA : f₁_A ≫ p = f₂_A ≫ p := by
      ext
      simpa [f₁_A, f₂_A, e_A, Category.assoc] using
        (pullback.condition (f := p.left) (g := x.π.left ≫ p.left)).symm
    let actA : A_S ⟶ x.E := dAct f₁_A f₂_A hfA e_A rfl
    have hDD_hom : actA.left ≫ x.π.left = pullback.fst p.left (x.π.left ≫ p.left) := by
      simpa [actA, f₂_A] using congrArg CommaMorphism.left (dAct_pi f₁_A f₂_A hfA e_A rfl)
    have hDD_lift : pullback.lift x.π.left (𝟙 x.E.left) (by simp) ≫ actA.left = 𝟙 x.E.left := by
      let k : x.E ⟶ A_S := Over.homMk (pullback.lift x.π.left (𝟙 x.E.left) (by simp)) (by
        simp [A_S, Over.w x.π])
      have hnat := congrArg CommaMorphism.left (dAct_natural k f₁_A f₂_A hfA e_A rfl)
      have hkf₁ : k ≫ f₁_A = x.π := by ext; simp [k, f₁_A, e_A]
      have hkf₂ : k ≫ f₂_A = x.π := by ext; simp [k, f₂_A]
      have hke : k ≫ e_A = 𝟙 x.E := by ext; simp [k, e_A]
      have hstep : dAct (k ≫ f₁_A) (k ≫ f₂_A) (by rw [Category.assoc, hfA, Category.assoc])
          (k ≫ e_A) (by rw [Category.assoc]) = 𝟙 x.E := by
        have hgen : ∀ (g₁ g₂ : x.E ⟶ T') (hg : g₁ ≫ p = g₂ ≫ p) (e' : x.E ⟶ x.E)
            (he' : e' ≫ x.π = g₁), g₁ = x.π → g₂ = x.π → e' = 𝟙 x.E →
            dAct g₁ g₂ hg e' he' = 𝟙 x.E := by
          rintro _ _ _ _ _ rfl rfl rfl
          exact dAct_self x.π (𝟙 x.E) (Category.id_comp _)
        exact hgen _ _ _ _ (by rw [Category.assoc]) hkf₁ hkf₂ hke
      simpa [k, actA] using hnat.trans (congrArg CommaMorphism.left hstep)
    have hDD_assoc :
        pullback.lift (pullback.fst p.left (pullback.fst p.left (x.π.left ≫ p.left) ≫ p.left))
            (pullback.snd p.left (pullback.fst p.left (x.π.left ≫ p.left) ≫ p.left) ≫ actA.left)
            (by rw [Category.assoc, reassoc_of% hDD_hom]; exact pullback.condition) ≫ actA.left =
          pullback.lift (pullback.fst p.left (pullback.fst p.left (x.π.left ≫ p.left) ≫ p.left))
            (pullback.snd p.left (pullback.fst p.left (x.π.left ≫ p.left) ≫ p.left) ≫
              pullback.snd p.left (x.π.left ≫ p.left))
            (by
              rw [Category.assoc, ← pullback.condition (f := p.left) (g := x.π.left ≫ p.left)]
              exact pullback.condition) ≫ actA.left := by
      let B_S : Over S :=
        Over.mk (pullback.fst p.left (pullback.fst p.left (x.π.left ≫ p.left) ≫ p.left) ≫ T'.hom)
      let kL : B_S ⟶ A_S := Over.homMk
        (pullback.lift (pullback.fst p.left (pullback.fst p.left (x.π.left ≫ p.left) ≫ p.left))
          (pullback.snd p.left (pullback.fst p.left (x.π.left ≫ p.left) ≫ p.left) ≫ actA.left)
          (by rw [Category.assoc, reassoc_of% hDD_hom]; exact pullback.condition))
        (by simp [B_S, A_S])
      let kR : B_S ⟶ A_S := Over.homMk
        (pullback.lift (pullback.fst p.left (pullback.fst p.left (x.π.left ≫ p.left) ≫ p.left))
          (pullback.snd p.left (pullback.fst p.left (x.π.left ≫ p.left) ≫ p.left) ≫
            pullback.snd p.left (x.π.left ≫ p.left))
          (by
            rw [Category.assoc, ← pullback.condition (f := p.left) (g := x.π.left ≫ p.left)]
            exact pullback.condition))
        (by simp [B_S, A_S])
      let qB : B_S ⟶ A_S := Over.homMk
        (pullback.snd p.left (pullback.fst p.left (x.π.left ≫ p.left) ≫ p.left))
        (by
          dsimp only [B_S, A_S, Over.mk_hom]
          rw [← Over.w p, ← Category.assoc, ← Category.assoc, ← Category.assoc,
            Category.assoc (pullback.snd _ _),
            ← pullback.condition (f := p.left) (g := pullback.fst p.left (x.π.left ≫ p.left) ≫ p.left)])
      have hL := dAct_natural kL f₁_A f₂_A hfA e_A rfl
      have hR := dAct_natural kR f₁_A f₂_A hfA e_A rfl
      have hq := dAct_natural qB f₁_A f₂_A hfA e_A rfl
      have hkeL : kL ≫ e_A = qB ≫ actA := by ext; simp [kL, e_A, qB]
      have hkeR : kR ≫ e_A = qB ≫ e_A := by ext; simp [kR, e_A, qB]
      have hkf₂ : kL ≫ f₂_A = kR ≫ f₂_A := by ext; simp [kL, kR, f₂_A]
      have hkf₁L : kL ≫ f₁_A = qB ≫ f₂_A := by
        rw [show f₁_A = e_A ≫ x.π from rfl, ← Category.assoc, hkeL, Category.assoc]
        rw [show actA ≫ x.π = f₂_A from dAct_pi f₁_A f₂_A hfA e_A rfl]
      have hkf₁R : kR ≫ f₁_A = qB ≫ f₁_A := by
        rw [show f₁_A = e_A ≫ x.π from rfl, ← Category.assoc, hkeR, Category.assoc]
      have hmain : kL ≫ actA = kR ≫ actA := by
        rw [hL, hR]
        have hgen : ∀ (a₁ a₂ a₃ : B_S ⟶ T') (ha₁₂ : a₁ ≫ p = a₂ ≫ p) (ha₂₃ : a₂ ≫ p = a₃ ≫ p)
            (u₁ : B_S ⟶ x.E) (hu₁ : u₁ ≫ x.π = a₁)
            (b₁ b₃ : B_S ⟶ T') (hb : b₁ ≫ p = b₃ ≫ p)
            (u₂ : B_S ⟶ x.E) (hu₂ : u₂ ≫ x.π = a₂)
            (v₁ : B_S ⟶ x.E) (hv₁ : v₁ ≫ x.π = b₁),
            a₁ = b₁ → a₃ = b₃ → u₁ = v₁ → u₂ = dAct a₁ a₂ ha₁₂ u₁ hu₁ →
            dAct a₂ a₃ ha₂₃ u₂ hu₂ = dAct b₁ b₃ hb v₁ hv₁ := by
          rintro a₁ a₂ a₃ ha₁₂ ha₂₃ u₁ hu₁ _ _ _ _ _ _ _ rfl rfl rfl rfl
          exact dAct_comp a₁ a₂ a₃ ha₁₂ ha₂₃ u₁ hu₁
        refine hgen (qB ≫ f₁_A) (kL ≫ f₁_A) (kL ≫ f₂_A) ?_ ?_ (qB ≫ e_A) (by rw [Category.assoc])
          (kR ≫ f₁_A) (kR ≫ f₂_A) ?_ (kL ≫ e_A) (by rw [Category.assoc]) (kR ≫ e_A) (by rw [Category.assoc])
          hkf₁R.symm hkf₂ hkeR.symm ?_
        · rw [hkf₁L, Category.assoc, hfA, Category.assoc]
        · have hgen2 : ∀ (u v : B_S ⟶ T') (hu : (qB ≫ f₁_A) ≫ p = u ≫ p)
              (hv : (qB ≫ f₁_A) ≫ p = v ≫ p) (w : B_S ⟶ x.E),
              w = dAct (qB ≫ f₁_A) u hu (qB ≫ e_A) (by rw [Category.assoc]) →
              u = v →
              w = dAct (qB ≫ f₁_A) v hv (qB ≫ e_A) (by rw [Category.assoc]) := by
            rintro _ _ _ _ _ rfl rfl; rfl
          exact hgen2 (qB ≫ f₂_A) (kL ≫ f₁_A) _ _ (kL ≫ e_A) (hkeL.trans hq) hkf₁L.symm
      exact congrArg CommaMorphism.left hmain
    let DD : TauCeti.DescentDatum p.left (Over.mk x.π.left) :=
      ⟨actA.left, hDD_hom, hDD_lift, hDD_assoc⟩
    have dAct_eq_DD : ∀ {Z : Over S} (g₁ g₂ : Z ⟶ T') (hg : g₁ ≫ p = g₂ ≫ p)
        (e : Z ⟶ x.E) (he : e ≫ x.π = g₁),
        (dAct g₁ g₂ hg e he).left =
          pullback.lift g₂.left e.left (by
            dsimp only [Over.mk_hom]
            rw [← Over.comp_left, ← Over.comp_left, ← Over.comp_left, ← Category.assoc e, he, hg]) ≫
            DD.act := by
      intro Z g₁ g₂ hg e he
      let k : Z ⟶ A_S := Over.homMk
        (pullback.lift g₂.left e.left (by
          rw [← Over.comp_left, ← Over.comp_left, ← Over.comp_left, ← Category.assoc e, he, hg]))
        (by simp [A_S, Over.w g₂])
      have hnat := dAct_natural k f₁_A f₂_A hfA e_A rfl
      have hke : k ≫ e_A = e := by ext; simp [k, e_A]
      have hkf₂ : k ≫ f₂_A = g₂ := by ext; simp [k, f₂_A]
      have hkf₁ : k ≫ f₁_A = g₁ := by
        rw [show f₁_A = e_A ≫ x.π from rfl, ← Category.assoc, hke, he]
      have hgen : ∀ (a₁ a₂ : Z ⟶ T') (ha : a₁ ≫ p = a₂ ≫ p) (u : Z ⟶ x.E) (hu : u ≫ x.π = a₁),
          a₁ = g₁ → a₂ = g₂ → u = e → dAct a₁ a₂ ha u hu = dAct g₁ g₂ hg e he := by
        rintro _ _ _ _ _ rfl rfl rfl; rfl
      exact (congrArg CommaMorphism.left
        (hnat.trans (hgen _ _ _ _ (by rw [Category.assoc]) hkf₁ hkf₂ hke))).symm
    have hDD_eps : DD.act ≫ x.eps.left =
        pullback.snd p.left ((Over.mk x.π.left).hom ≫ p.left) ≫ x.eps.left := by
      simpa [DD, actA, e_A] using congrArg CommaMorphism.left (dAct_eps f₁_A f₂_A hfA e_A rfl)
    have hDD_smul : ∀ {Z : Over S} (h : Z ⟶ G) (c : Z ⟶ T') (e : Z ⟶ x.E)
        (hc : c.left ≫ p.left = e.left ≫ (Over.mk x.π.left).hom ≫ p.left)
        (e' : Z ⟶ x.E), e'.left = pullback.lift c.left e.left hc ≫ DD.act →
        (lift h e' ≫ γ[G, x.E]).left =
          pullback.lift c.left (lift h e ≫ γ[G, x.E]).left (by
            dsimp only [Over.mk_hom]
            rw [← Over.comp_left_assoc, Category.assoc (lift h e), x.isTorsor.actOver,
              lift_snd_assoc, Over.comp_left, Category.assoc]
            exact hc) ≫ DD.act := by
      intro Z h c e hc e' he'
      have hcg : (e ≫ x.π) ≫ p = c ≫ p := by
        ext
        simpa only [Over.comp_left, Category.assoc, Over.mk_hom] using hc.symm
      have he'_eq : e' = dAct (e ≫ x.π) c hcg e rfl := by
        ext
        rw [he', dAct_eq_DD (e ≫ x.π) c hcg e rfl]
      rw [he'_eq, dAct_smul (e ≫ x.π) c hcg e rfl h,
        dAct_eq_DD (e ≫ x.π) c hcg (lift h e ≫ γ[G, x.E])
          (by rw [Category.assoc, x.isTorsor.actOver, lift_snd_assoc])]
    -- Step 3: Apply effective descent for affine morphisms in TauCeti and descend the torsor data.
    have : IsAffineHom (Over.mk x.π.left).hom := hx_aff
    obtain ⟨E₀_T, _, fDD, hfDD_iso⟩ := DD.exists_isAffineHom_baseChange_hom_isIso_of_quasiCompact
    have : IsIso fDD.hom := hfDD_iso
    obtain ⟨act₀_mod, isTorsor₀, eps₀, heps₀_mod, e_obj, he_obj_left⟩ :=
      quotientSlice_descend_torsor_data p x DD hDD_eps hDD_smul E₀_T fDD
    let y : QuotientStackObj G P T :=
      { E := Over.mk (E₀_T.hom ≫ T.hom)
        π := Over.homMk E₀_T.hom rfl
        act := act₀_mod
        isTorsor := isTorsor₀
        eps := eps₀
        isEquivariant := heps₀_mod }
    let π₀ : y.E ⟶ T := y.π
    let pbToP₀ : (pullback π₀ p).left ⟶ pullback E₀_T.hom p.left :=
      pullback.lift (pullback.fst π₀ p).left (pullback.snd π₀ p).left
        (by simpa [y, π₀] using congrArg CommaMorphism.left (pullback.condition (f := π₀) (g := p)))
    have hpbToP₀_fst : pbToP₀ ≫ pullback.fst E₀_T.hom p.left = (pullback.fst π₀ p).left :=
      pullback.lift_fst _ _ _
    have hpbToP₀_snd : pbToP₀ ≫ pullback.snd E₀_T.hom p.left = (pullback.snd π₀ p).left :=
      pullback.lift_snd _ _ _
    have hfDD_pi : fDD.hom.left ≫ x.π.left = pullback.snd E₀_T.hom p.left := by
      simpa using Over.w fDD.hom
    -- Step 4: Prove the `mapComp'` projection identities for `y` and conclude `ofObj y ≅ D`.
    have hmapComp'_inv_fst : ∀ {Y : Over S} (q : Y ⟶ T) (g : Y ⟶ T') (hg : g ≫ p = q),
        (((quotientSlice G P).mapComp' p.op.toLoc g.op.toLoc q.op.toLoc
            (by rw [← hg]; rfl)).inv.toNatTrans.app y).u ≫ pullback.fst y.π q =
        pullback.fst (pullback.snd y.π p) g ≫ pullback.fst y.π p := by
      intro Y q g hg
      subst hg
      change (((quotientSlice G P).mapComp' p.op.toLoc g.op.toLoc
          (p.op.toLoc ≫ g.op.toLoc) rfl).inv.toNatTrans.app y).u ≫ pullback.fst y.π (g ≫ p) = _
      rw [Pseudofunctor.mapComp'_eq_mapComp]
      dsimp only [quotientSlice, LocallyDiscrete.mkPseudofunctor_mapComp, Quiver.Hom.toLoc_as,
        unop_op, pullbackCompIso, NatIso.ofComponents_inv_app, pullbackCompIsoApp, pullbackCompInv]
      exact pullbackLeftPullbackSndIso_hom_fst y.π p g
    have hmapComp'_inv_snd : ∀ {Y : Over S} (q : Y ⟶ T) (g : Y ⟶ T') (hg : g ≫ p = q),
        (((quotientSlice G P).mapComp' p.op.toLoc g.op.toLoc q.op.toLoc
            (by rw [← hg]; rfl)).inv.toNatTrans.app y).u ≫ pullback.snd y.π q =
        pullback.snd (pullback.snd y.π p) g := by
      intro Y q g hg
      subst hg
      change (((quotientSlice G P).mapComp' p.op.toLoc g.op.toLoc
          (p.op.toLoc ≫ g.op.toLoc) rfl).inv.toNatTrans.app y).u ≫ pullback.snd y.π (g ≫ p) = _
      rw [Pseudofunctor.mapComp'_eq_mapComp]
      dsimp only [quotientSlice, LocallyDiscrete.mkPseudofunctor_mapComp, Quiver.Hom.toLoc_as,
        unop_op, pullbackCompIso, NatIso.ofComponents_inv_app, pullbackCompIsoApp, pullbackCompInv]
      exact pullbackLeftPullbackSndIso_hom_snd y.π p g
    have hmapComp'_hom_fst_fst : ∀ {Y : Over S} (q : Y ⟶ T) (g : Y ⟶ T') (hg : g ≫ p = q),
        (((quotientSlice G P).mapComp' p.op.toLoc g.op.toLoc q.op.toLoc
            (by rw [← hg]; rfl)).hom.toNatTrans.app y).u ≫
          pullback.fst (pullback.snd y.π p) g ≫ pullback.fst y.π p =
        pullback.fst y.π q := by
      intro Y q g hg
      subst hg
      change (((quotientSlice G P).mapComp' p.op.toLoc g.op.toLoc
          (p.op.toLoc ≫ g.op.toLoc) rfl).hom.toNatTrans.app y).u ≫
          pullback.fst (pullback.snd y.π p) g ≫ pullback.fst y.π p = _
      rw [Pseudofunctor.mapComp'_eq_mapComp]
      change (pullbackLeftPullbackSndIso y.π p g).inv ≫
          pullback.fst (pullback.snd y.π p) g ≫ pullback.fst y.π p = _
      exact pullbackLeftPullbackSndIso_inv_fst y.π p g
    have hmapComp'_hom_fst_snd : ∀ {Y : Over S} (q : Y ⟶ T) (g : Y ⟶ T') (hg : g ≫ p = q),
        (((quotientSlice G P).mapComp' p.op.toLoc g.op.toLoc q.op.toLoc
            (by rw [← hg]; rfl)).hom.toNatTrans.app y).u ≫
          pullback.fst (pullback.snd y.π p) g ≫ pullback.snd y.π p =
        pullback.snd y.π q ≫ g := by
      intro Y q g hg
      subst hg
      change (((quotientSlice G P).mapComp' p.op.toLoc g.op.toLoc
          (p.op.toLoc ≫ g.op.toLoc) rfl).hom.toNatTrans.app y).u ≫
          pullback.fst (pullback.snd y.π p) g ≫ pullback.snd y.π p = _
      rw [Pseudofunctor.mapComp'_eq_mapComp]
      change (pullbackLeftPullbackSndIso y.π p g).inv ≫
          pullback.fst (pullback.snd y.π p) g ≫ pullback.snd y.π p = _
      exact pullbackLeftPullbackSndIso_inv_fst_snd y.π p g
    refine ⟨y, ⟨Pseudofunctor.DescentData.isoMk (fun _ => e_obj) ?_⟩⟩
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    cases i₁; cases i₂
    apply QuotientStackHom.ext
    apply pullback.hom_ext
    · let Z : Over S := pullback (pullback.snd π₀ p) f₁
      let k₁ : Z ⟶ pullback π₀ p := pullback.fst (pullback.snd π₀ p) f₁
      let k₂ : Z ⟶ Y := pullback.snd (pullback.snd π₀ p) f₁
      have hk_cond : k₁ ≫ pullback.snd π₀ p = k₂ ≫ f₁ := pullback.condition
      let e_u : pullback π₀ p ⟶ x.E := e_obj.hom.u
      have he_u_overT : e_u ≫ x.π = pullback.snd π₀ p := e_obj.hom.overT
      have he_u_left : e_u.left = pbToP₀ ≫ fDD.hom.left := he_obj_left
      have hLHS :
          ((((quotientSlice G P).map f₁.op.toLoc).toFunctor.map e_obj.hom ≫
            D.hom q f₁ f₂ hf₁ hf₂).u ≫ pullback.fst x.π f₂).left =
          pullback.lift (k₁ ≫ pullback.fst π₀ p).left (k₂ ≫ f₂).left (by
            have h1 : (k₁ ≫ pullback.fst π₀ p) ≫ π₀ = (k₂ ≫ f₂) ≫ p := by
              rw [Category.assoc, pullback.condition, ← Category.assoc, hk_cond, Category.assoc,
                hf₁, ← hf₂, Category.assoc]
            simpa [y, π₀] using congrArg CommaMorphism.left h1) ≫ fDD.hom.left := by
        have hD_eq : D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) f₁ f₂ hf₁ hf₂ =
            dHom f₁ f₂ (hf₁.trans hf₂.symm) := by
          have hq : ∀ (q₁ q₂ : Y ⟶ T) (h₁ : f₁ ≫ p = q₁) (h₂ : f₂ ≫ p = q₁)
              (h₁' : f₁ ≫ p = q₂) (h₂' : f₂ ≫ p = q₂), q₁ = q₂ →
              D.hom q₁ (i₁ := PUnit.unit) (i₂ := PUnit.unit) f₁ f₂ h₁ h₂ =
              D.hom q₂ (i₁ := PUnit.unit) (i₂ := PUnit.unit) f₁ f₂ h₁' h₂' := by
            rintro _ _ _ _ _ _ rfl; rfl
          exact hq q (f₂ ≫ p) hf₁ hf₂ (hf₁.trans hf₂.symm) rfl hf₂.symm
        have hm : (((quotientSlice G P).map f₁.op.toLoc).toFunctor.map e_obj.hom).u =
            pullback.map (pullback.snd π₀ p) f₁ x.π f₁ e_u (𝟙 Y) (𝟙 T')
              (by simpa using he_u_overT.symm) (by simp) := rfl
        have hLHS_over :
            (((quotientSlice G P).map f₁.op.toLoc).toFunctor.map e_obj.hom ≫
              D.hom q f₁ f₂ hf₁ hf₂).u ≫ pullback.fst x.π f₂ =
            dAct (k₂ ≫ f₁) (k₂ ≫ f₂) (by rw [Category.assoc, Category.assoc, hf₁, hf₂])
              (k₁ ≫ e_u) (by rw [Category.assoc, he_u_overT, hk_cond]) := by
          have hlift : pullback.lift (k₁ ≫ e_u) (𝟙 Z)
              (by rw [Category.assoc, he_u_overT, hk_cond, Category.id_comp]) ≫
              pullback.map x.π (k₂ ≫ f₁) x.π f₁ (𝟙 x.E) k₂ (𝟙 T') (by simp) (by simp) =
              pullback.map (pullback.snd π₀ p) f₁ x.π f₁ e_u (𝟙 Y) (𝟙 T')
                (by simpa using he_u_overT.symm) (by simp) := by
            apply pullback.hom_ext <;> simp [k₁, k₂]
          have hph : Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P)
              (f₁ := f₁) (f₂ := f₂) (M₁ := D.obj PUnit.unit) (M₂ := D.obj PUnit.unit)
              (dHom f₁ f₂ (hf₁.trans hf₂.symm)) k₂ (k₂ ≫ f₁) (k₂ ≫ f₂) rfl rfl =
              dHom (k₂ ≫ f₁) (k₂ ≫ f₂) (by rw [Category.assoc, Category.assoc, hf₁, hf₂]) :=
            D.pullHom_hom k₂ (f₂ ≫ p) ((k₂ ≫ f₂) ≫ p) (by simp) f₁ f₂ (hf₁.trans hf₂.symm) rfl
              (k₂ ≫ f₁) (k₂ ≫ f₂) rfl rfl
          have hfst : dHomU (k₂ ≫ f₁) (k₂ ≫ f₂)
              (by rw [Category.assoc, Category.assoc, hf₁, hf₂]) ≫ pullback.fst x.π (k₂ ≫ f₂) =
              pullback.map x.π (k₂ ≫ f₁) x.π f₁ (𝟙 x.E) k₂ (𝟙 T') (by simp) (by simp) ≫
                dHomU f₁ f₂ (hf₁.trans hf₂.symm) ≫ pullback.fst x.π f₂ := by
            have h := hpullHom_fst k₂ (dHom f₁ f₂ (hf₁.trans hf₂.symm))
            rw [hph] at h
            exact h
          change (((quotientSlice G P).map f₁.op.toLoc).toFunctor.map e_obj.hom).u ≫
            (D.hom q f₁ f₂ hf₁ hf₂).u ≫ pullback.fst x.π f₂ =
            pullback.lift (k₁ ≫ e_u) (𝟙 Z) _ ≫
              dHomU (k₂ ≫ f₁) (k₂ ≫ f₂) _ ≫ pullback.fst x.π (k₂ ≫ f₂)
          rw [hD_eq, hm, hfst, ← Category.assoc (pullback.lift _ _ _), hlift]
          rfl
        rw [hLHS_over, dAct_eq_DD (k₂ ≫ f₁) (k₂ ≫ f₂)
          (by rw [Category.assoc, Category.assoc, hf₁, hf₂]) (k₁ ≫ e_u)
          (by rw [Category.assoc, he_u_overT, hk_cond])]
        have hc : (k₂ ≫ f₂).left ≫ p.left =
            ((k₁.left ≫ pbToP₀) ≫ fDD.hom.left) ≫ (Over.mk x.π.left).hom ≫ p.left := by
          dsimp only [Over.mk_hom]
          have h1 : k₁.left ≫ (pullback.snd π₀ p).left = (k₂ ≫ f₁).left := by
            rw [← Over.comp_left, hk_cond]
          rw [Category.assoc, Category.assoc, reassoc_of% hfDD_pi, ← Category.assoc pbToP₀,
            hpbToP₀_snd, ← Category.assoc k₁.left, h1, ← Over.comp_left, ← Over.comp_left,
            Category.assoc k₂, Category.assoc k₂, hf₁, hf₂]
        have hact := fDD.lift_comp_act (k₂ ≫ f₂).left (k₁.left ≫ pbToP₀) hc
        change pullback.lift (k₂ ≫ f₂).left (k₁ ≫ e_u).left _ ≫ DD.act =
          pullback.lift (k₁ ≫ pullback.fst π₀ p).left (k₂ ≫ f₂).left _ ≫ fDD.hom.left
        simpa only [Over.comp_left, he_u_left, Category.assoc, hpbToP₀_fst] using hact
      have hRHS :
          (((((quotientSlice G P).toDescentData (fun (_ : PUnit.{1}) => p)).obj y).hom q
              (i₁ := PUnit.unit) (i₂ := PUnit.unit) f₁ f₂ hf₁ hf₂ ≫
            ((quotientSlice G P).map f₂.op.toLoc).toFunctor.map e_obj.hom).u ≫
            pullback.fst x.π f₂).left =
          pullback.lift (k₁ ≫ pullback.fst π₀ p).left (k₂ ≫ f₂).left (by
            have h1 : (k₁ ≫ pullback.fst π₀ p) ≫ π₀ = (k₂ ≫ f₂) ≫ p := by
              rw [Category.assoc, pullback.condition, ← Category.assoc, hk_cond, Category.assoc,
                hf₁, ← hf₂, Category.assoc]
            simpa [y, π₀] using congrArg CommaMorphism.left h1) ≫ fDD.hom.left := by
        let u_inv : pullback (pullback.snd π₀ p) f₁ ⟶ pullback π₀ q :=
          (((quotientSlice G P).mapComp' p.op.toLoc f₁.op.toLoc q.op.toLoc
              (by rw [← hf₁]; rfl)).inv.toNatTrans.app y).u
        let u_hom : pullback π₀ q ⟶ pullback (pullback.snd π₀ p) f₂ :=
          (((quotientSlice G P).mapComp' p.op.toLoc f₂.op.toLoc q.op.toLoc
              (by rw [← hf₂]; rfl)).hom.toNatTrans.app y).u
        have hR1 :
            (((((quotientSlice G P).toDescentData (fun (_ : PUnit.{1}) => p)).obj y).hom q
                (i₁ := PUnit.unit) (i₂ := PUnit.unit) f₁ f₂ hf₁ hf₂ ≫
              ((quotientSlice G P).map f₂.op.toLoc).toFunctor.map e_obj.hom).u ≫
              pullback.fst x.π f₂) =
            u_inv ≫ u_hom ≫ pullback.fst (pullback.snd π₀ p) f₂ ≫ e_u := by
          change ((u_inv ≫ u_hom) ≫
            pullback.map (pullback.snd π₀ p) f₂ x.π f₂ e_u (𝟙 Y) (𝟙 T')
              (by simpa using he_u_overT.symm) (by simp)) ≫ pullback.fst x.π f₂ = _
          simp only [Category.assoc, pullback.lift_fst]
        rw [hR1]
        simp only [Over.comp_left, he_u_left, ← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · simp only [Category.assoc, hpbToP₀_fst, pullback.lift_fst]
          have h1 : (u_inv ≫ u_hom ≫ pullback.fst (pullback.snd π₀ p) f₂) ≫ pullback.fst π₀ p =
              k₁ ≫ pullback.fst π₀ p := by
            rw [Category.assoc u_inv, Category.assoc u_hom]
            exact (congrArg (u_inv ≫ ·) (hmapComp'_hom_fst_fst q f₂ hf₂)).trans
              (hmapComp'_inv_fst q f₁ hf₁)
          simpa [Category.assoc] using congrArg CommaMorphism.left h1
        · simp only [Category.assoc, hpbToP₀_snd, pullback.lift_snd]
          have h2 : (u_inv ≫ u_hom ≫ pullback.fst (pullback.snd π₀ p) f₂) ≫ pullback.snd π₀ p =
              k₂ ≫ f₂ := by
            rw [Category.assoc u_inv, Category.assoc u_hom]
            exact (congrArg (u_inv ≫ ·) (hmapComp'_hom_fst_snd q f₂ hf₂)).trans
              ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f₂) (hmapComp'_inv_snd q f₁ hf₁)))
          simpa [Category.assoc] using congrArg CommaMorphism.left h2
      ext
      exact hLHS.trans hRHS.symm
    · have h1 := (((quotientSlice G P).map f₁.op.toLoc).toFunctor.map e_obj.hom ≫
        D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) f₁ f₂ hf₁ hf₂).overT
      have h2 := (((((quotientSlice G P).toDescentData (fun (_ : PUnit.{1}) => p)).obj y).hom q
          (i₁ := PUnit.unit) (i₂ := PUnit.unit) f₁ f₂ hf₁ hf₂ ≫
        ((quotientSlice G P).map f₂.op.toLoc).toFunctor.map e_obj.hom)).overT
      exact h1.trans h2.symm
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end HodgeAtoms.Stack
