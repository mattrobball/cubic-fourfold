module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.torsor_extend
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorPullbackFst_isModHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.torsor_hom

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A torsor stays a torsor when its base is changed by an isomorphism. -/
theorem isFppfGTorsor_comp_iso {S : Scheme.{u}} {G E B C : Over S} [GrpObj G] [ModObj G E]
    (π : E ⟶ B) [h : IsFppfGTorsor (G := G) π] (β : B ⟶ C) [IsIso β] :
    IsFppfGTorsor (G := G) (π ≫ β) := by
  have act : γ[G, E] ≫ π ≫ β = snd G E ≫ π ≫ β := by
    rw [← Category.assoc, h.actOver, Category.assoc]
  have : IsIso β.left := inferInstanceAs (IsIso ((Over.forget S).map β))
  let c : pullback (π ≫ β).left (π ≫ β).left ⟶ pullback π.left π.left :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
      apply (cancel_mono β.left).mp
      rw [Category.assoc, Category.assoc]
      exact pullback.condition)
  let c' : pullback π.left π.left ⟶ pullback (π ≫ β).left (π ≫ β).left :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
      rw [Over.comp_left, ← Category.assoc, ← Category.assoc, pullback.condition])
  have hc : IsIso c := ⟨c', by
    constructor
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]⟩
  have hm : fppfTorsorMap (π ≫ β) act ≫ c = fppfTorsorMap π h.actOver := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, fppfTorsorMap_fst, fppfTorsorMap_fst]
    · rw [Category.assoc, pullback.lift_snd, fppfTorsorMap_snd, fppfTorsorMap_snd]
  have : IsIso (fppfTorsorMap (π ≫ β) act ≫ c) := by
    rw [hm]
    exact h.isTorsorIso
  exact { actOver := act
          isFlat := inferInstanceAs (Flat (π.left ≫ β.left))
          isSurjective := inferInstanceAs (Surjective (π.left ≫ β.left))
          locallyOfFinitePresentation := inferInstanceAs (LocallyOfFinitePresentation (π.left ≫ β.left))
          isTorsorIso := IsIso.of_isIso_comp_right _ c }

/-- An equivariant map of torsor total spaces over a map of bases comes from an arrow of the
category of torsors. -/
theorem exists_torsorArrow_of_total {S : Scheme.{u}} (G : Grp (Over S))
    {x y : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck} (b : x.base ⟶ y.base)
    (n : ((torsorTotalSpace G).obj x).X ⟶ ((torsorTotalSpace G).obj y).X)
    (hb : n ≫ y.fiber.π = x.fiber.π ≫ b)
    (hn : ((torsorTotalSpace G).obj x).mod.smul ≫ n =
      G.X ◁ n ≫ ((torsorTotalSpace G).obj y).mod.smul) :
    ∃ f : x ⟶ y, f.base = b ∧ ((torsorTotalSpace G).map f).hom = n := by
  let q : QuotientStackObj G.X (Over.mk (𝟙 S)) x.base := x.fiber
  let r : QuotientStackObj G.X (Over.mk (𝟙 S)) y.base := y.fiber
  let p := QuotientStack.pullbackObj b r
  let := q.act
  let := r.act
  let : ModObj G.X (pullback r.π b) := pullbackModObj r.π b r.isTorsor.actOver
  have hq : IsFppfGTorsor (G := G.X) q.π := q.isTorsor
  have hp : IsFppfGTorsor (G := G.X) (pullback.snd r.π b) := p.isTorsor
  have hf : IsModHom G.X (pullback.fst r.π b) := torsorPullbackFst_isModHom G r b
  let u : q.E ⟶ pullback r.π b := pullback.lift n q.π hb
  have hu₁ : u ≫ pullback.fst r.π b = n := pullback.lift_fst _ _ _
  have hu₂ : u ≫ pullback.snd r.π b = q.π := pullback.lift_snd _ _ _
  have hu : γ[G.X, q.E] ≫ u = G.X ◁ u ≫ γ[G.X, pullback r.π b] := by
    apply pullback.hom_ext
    · have hf' : γ[G.X, pullback r.π b] ≫ pullback.fst r.π b =
          G.X ◁ pullback.fst r.π b ≫ γ[G.X, r.E] := hf.smul_hom
      rw [Category.assoc, Category.assoc, hf', ← Category.assoc (G.X ◁ u),
        ← MonoidalCategory.whiskerLeft_comp]
      refine (congrArg (γ[G.X, q.E] ≫ ·) hu₁).trans (Eq.trans hn ?_)
      exact congrArg (fun k => G.X ◁ k ≫ γ[G.X, r.E]) hu₁.symm
    · rw [Category.assoc, hu₂, Category.assoc, hp.actOver, whiskerLeft_snd_assoc, hu₂]
      exact hq.actOver
  have hi : IsIso u := isIso_of_torsor_hom (G := G.X) q.π (pullback.snd r.π b) u hu₂ (by
    intro Z g l
    rw [Hom.smul_def, Hom.smul_def, Category.assoc, hu, ← Category.assoc]
    congr 1
    ext <;> simp)
  let m : q ⟶ p := { u := u, overT := hu₂, isIso := hi, equivariant := ⟨hu⟩,
                     commutes := Over.mkIdTerminal.hom_ext _ _ }
  exact ⟨⟨b, m⟩, rfl, hu₁⟩

/-- A natural family of equivariant maps from `H`-torsors to `G`-torsors on the same tests extends
every natural map from the `H`-torsors into one torsor, followed by an equivariant map to a
`G`-torsor, to a natural map of the `G`-torsors. -/
theorem exists_extendedTorsorMap {S : Scheme.{u}} (G H : Grp (Over S)) (p : H.X ⟶ G.X)
    {C : Type*} [Category* C]
    (RH : C ⥤ (quotientSlice H.X (Over.mk (𝟙 S))).CoGrothendieck)
    (RG : C ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (β : ∀ c, (RH.obj c).base.left ⟶ (RG.obj c).base.left) (hβ : ∀ c, IsIso (β c))
    (m : ∀ c, ((torsorTotalSpace H).obj (RH.obj c)).X ⟶ ((torsorTotalSpace G).obj (RG.obj c)).X)
    (hmβ : ∀ c, (m c).left ≫ (RG.obj c).fiber.π.left = (RH.obj c).fiber.π.left ≫ β c)
    (hma : ∀ c, (p ⊗ₘ m c) ≫ ((torsorTotalSpace G).obj (RG.obj c)).mod.smul =
      ((torsorTotalSpace H).obj (RH.obj c)).mod.smul ≫ m c)
    (hmn : ∀ {c d : C} (f : c ⟶ d), ((torsorTotalSpace H).map (RH.map f)).hom ≫ m d =
      m c ≫ ((torsorTotalSpace G).map (RG.map f)).hom)
    (tH : (quotientSlice H.X (Over.mk (𝟙 S))).CoGrothendieck)
    (tG : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (ρ : RH ⟶ (Functor.const _).obj tH)
    (l : ((torsorTotalSpace H).obj tH).X ⟶ ((torsorTotalSpace G).obj tG).X)
    (b₀ : tH.base.left ⟶ tG.base.left)
    (hl : l.left ≫ tG.fiber.π.left = tH.fiber.π.left ≫ b₀)
    (hla : (p ⊗ₘ l) ≫ ((torsorTotalSpace G).obj tG).mod.smul =
      ((torsorTotalSpace H).obj tH).mod.smul ≫ l) :
    ∃ σ : RG ⟶ (Functor.const _).obj tG, ∀ c,
      m c ≫ ((torsorTotalSpace G).map (σ.app c)).hom =
        ((torsorTotalSpace H).map (ρ.app c)).hom ≫ l ∧
      β c ≫ (σ.app c).base.left = (ρ.app c).base.left ≫ b₀ := by
  -- maps of bases are maps over `S`, because the torsor projections are epimorphisms
  have epi {V W : Over S} (π : V ⟶ W) [Flat π.left] [Surjective π.left]
      [LocallyOfFinitePresentation π.left] : Epi π.left :=
    Flat.epi_of_flat_of_surjective π.left
  have overS {V W W' V' : Over S} (π : V ⟶ W) (π' : V' ⟶ W') (e : Epi π.left) (n : V ⟶ V')
      (b : W.left ⟶ W'.left) (h : n.left ≫ π'.left = π.left ≫ b) :
      ∃ b' : W ⟶ W', b'.left = b ∧ n ≫ π' = π ≫ b' := by
    have w : b ≫ W'.hom = W.hom := by
      apply (cancel_epi π.left).mp
      rw [← Category.assoc, ← h, Category.assoc, Over.w π', Over.w n, Over.w π]
    exact ⟨Over.homMk b w, rfl, Over.OverMorphism.ext h⟩
  have ex (c : C) : ∃ s : RG.obj c ⟶ tG,
      m c ≫ ((torsorTotalSpace G).map s).hom = ((torsorTotalSpace H).map (ρ.app c)).hom ≫ l ∧
      β c ≫ s.base.left = (ρ.app c).base.left ≫ b₀ := by
    let q : QuotientStackObj H.X (Over.mk (𝟙 S)) (RH.obj c).base := (RH.obj c).fiber
    let r : QuotientStackObj G.X (Over.mk (𝟙 S)) (RG.obj c).base := (RG.obj c).fiber
    let tq : QuotientStackObj H.X (Over.mk (𝟙 S)) tH.base := tH.fiber
    let tr : QuotientStackObj G.X (Over.mk (𝟙 S)) tG.base := tG.fiber
    let := q.act
    let := r.act
    let := tr.act
    have hq : IsFppfGTorsor (G := H.X) q.π := q.isTorsor
    have hr : IsFppfGTorsor (G := G.X) r.π := r.isTorsor
    have htr : IsFppfGTorsor (G := G.X) tr.π := tr.isTorsor
    have htq := tq.isTorsor
    have e₁ : Epi q.π.left := by
      have := hq.isFlat; have := hq.isSurjective; have := hq.locallyOfFinitePresentation
      exact epi q.π
    have e₂ : Epi tq.π.left := by
      have := htq.isFlat; have := htq.isSurjective; have := htq.locallyOfFinitePresentation
      exact epi tq.π
    obtain ⟨β', hβ', hmβ'⟩ := overS q.π r.π e₁ (m c) (β c) (hmβ c)
    obtain ⟨b', hb', hlb'⟩ := overS tq.π tr.π e₂ l b₀ hl
    have : IsIso β' := by
      have : IsIso ((Over.forget S).map β') := by
        change IsIso β'.left
        rw [hβ']
        exact hβ c
      exact isIso_of_reflects_iso β' (Over.forget S)
    have := isFppfGTorsor_comp_iso (G := H.X) q.π β'
    let a := ((torsorTotalSpace H).map (ρ.app c)).hom
    have ha : a ≫ tq.π = q.π ≫ (ρ.app c).base := (torsorTotalSpaceCartesianSquare H (ρ.app c)).w
    have ham := ((torsorTotalSpace H).map (ρ.app c)).isModHom.smul_hom
    obtain ⟨n, ⟨hn₁, hn₂, hn₃⟩, -⟩ := torsor_extend_along_changeGroup (G := G.X) (H := H.X)
      (πU := q.π ≫ β') (πW := r.π) (πV := tr.π) p (m c) (a ≫ l) (inv β' ≫ (ρ.app c).base ≫ b')
      (hma c) (by
        have h : (p ⊗ₘ (a ≫ l)) = H.X ◁ a ≫ (p ⊗ₘ l) := by
          ext <;> simp
        rw [h, Category.assoc]
        refine (congrArg (H.X ◁ a ≫ ·) hla).trans ?_
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ l) ham.symm)
      hmβ' (by
        rw [Category.assoc]
        refine (congrArg (a ≫ ·) hlb').trans ?_
        rw [← Category.assoc, ha]
        simp only [Category.assoc, IsIso.hom_inv_id_assoc])
    obtain ⟨s, hs, hsn⟩ := exists_torsorArrow_of_total G (x := RG.obj c) (y := tG)
      (inv β' ≫ (ρ.app c).base ≫ b') n hn₂ hn₃
    refine ⟨s, (congrArg (m c ≫ ·) hsn).trans hn₁, ?_⟩
    rw [hs, ← hβ', ← hb']
    exact congrArg Over.Hom.left (IsIso.hom_inv_id_assoc β' ((ρ.app c).base ≫ b'))
  have uniq (c : C) (s s' : RG.obj c ⟶ tG) (hb : s.base = s'.base)
      (h : m c ≫ ((torsorTotalSpace G).map s).hom = m c ≫ ((torsorTotalSpace G).map s').hom) :
      s = s' := by
    let q : QuotientStackObj H.X (Over.mk (𝟙 S)) (RH.obj c).base := (RH.obj c).fiber
    let r : QuotientStackObj G.X (Over.mk (𝟙 S)) (RG.obj c).base := (RG.obj c).fiber
    let tr : QuotientStackObj G.X (Over.mk (𝟙 S)) tG.base := tG.fiber
    let := q.act
    let := r.act
    let := tr.act
    have hq : IsFppfGTorsor (G := H.X) q.π := q.isTorsor
    have hr : IsFppfGTorsor (G := G.X) r.π := r.isTorsor
    have htr : IsFppfGTorsor (G := G.X) tr.π := tr.isTorsor
    have e₁ : Epi q.π.left := by
      have := hq.isFlat; have := hq.isSurjective; have := hq.locallyOfFinitePresentation
      exact epi q.π
    obtain ⟨β', hβ', hmβ'⟩ := overS q.π r.π e₁ (m c) (β c) (hmβ c)
    have : IsIso β' := by
      have : IsIso ((Over.forget S).map β') := by
        change IsIso β'.left
        rw [hβ']
        exact hβ c
      exact isIso_of_reflects_iso β' (Over.forget S)
    have := isFppfGTorsor_comp_iso (G := H.X) q.π β'
    let a : r.E ⟶ tr.E := ((torsorTotalSpace G).map s).hom
    let a' : r.E ⟶ tr.E := ((torsorTotalSpace G).map s').hom
    have ha : a ≫ tr.π = r.π ≫ s.base := (torsorTotalSpaceCartesianSquare G s).w
    have ha' : a' ≫ tr.π = r.π ≫ s'.base := (torsorTotalSpaceCartesianSquare G s').w
    have am : γ[G.X, r.E] ≫ a = G.X ◁ a ≫ γ[G.X, tr.E] := ((torsorTotalSpace G).map s).isModHom.smul_hom
    have am' : γ[G.X, r.E] ≫ a' = G.X ◁ a' ≫ γ[G.X, tr.E] := ((torsorTotalSpace G).map s').isModHom.smul_hom
    have key := torsor_extend_along_changeGroup (G := G.X) (H := H.X)
      (πU := q.π ≫ β') (πW := r.π) (πV := tr.π) p (m c) (m c ≫ a) s.base (hma c) (by
        have h : (p ⊗ₘ (m c ≫ a)) = (p ⊗ₘ m c) ≫ G.X ◁ a := by
          ext <;> simp
        rw [h, Category.assoc, ← am, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ a) (hma c)) hmβ' (by
        rw [Category.assoc, ha, ← Category.assoc]
        exact congrArg (· ≫ s.base) hmβ')
    exact torsorTotalSpace_map_injective G hb
      (key.unique ⟨rfl, ha, am⟩ ⟨h.symm, ha'.trans (congrArg (r.π ≫ ·) hb.symm), am'⟩)
  choose σ hσ using ex
  refine ⟨{ app := σ, naturality := ?_ }, hσ⟩
  intro c d f
  change RG.map f ≫ σ d = σ c ≫ 𝟙 tG
  rw [Category.comp_id]
  have hρ : RH.map f ≫ ρ.app d = ρ.app c := (ρ.naturality f).trans (Category.comp_id _)
  have hβn : β c ≫ (RG.map f).base.left = (RH.map f).base.left ≫ β d := by
    let q : QuotientStackObj H.X (Over.mk (𝟙 S)) (RH.obj c).base := (RH.obj c).fiber
    have hq := q.isTorsor
    have := hq.isFlat
    have := hq.isSurjective
    have := hq.locallyOfFinitePresentation
    have := epi q.π
    apply (cancel_epi q.π.left).mp
    have h₁ := congrArg Over.Hom.left (torsorTotalSpaceCartesianSquare H (RH.map f)).w
    have h₂ := congrArg Over.Hom.left (torsorTotalSpaceCartesianSquare G (RG.map f)).w
    have h₃ := congrArg Over.Hom.left (hmn f)
    simp only [Over.comp_left] at h₁ h₂ h₃
    rw [← Category.assoc, ← Category.assoc]
    refine (congrArg (· ≫ (RG.map f).base.left) (hmβ c)).symm.trans ?_
    rw [Category.assoc]
    refine (congrArg ((m c).left ≫ ·) h₂).symm.trans ?_
    rw [← Category.assoc]
    refine (congrArg (· ≫ (RG.obj d).fiber.π.left) h₃).symm.trans ?_
    rw [Category.assoc]
    refine (congrArg (((torsorTotalSpace H).map (RH.map f)).hom.left ≫ ·) (hmβ d)).trans ?_
    rw [← Category.assoc]
    exact congrArg (· ≫ β d) h₁
  apply uniq c
  · apply Over.OverMorphism.ext
    have := hβ c
    apply (cancel_epi (β c)).mp
    change β c ≫ (RG.map f).base.left ≫ (σ d).base.left = _
    rw [← Category.assoc, hβn, Category.assoc, (hσ d).2, (hσ c).2, ← hρ]
    exact (Category.assoc _ _ _).symm
  · have h : ((torsorTotalSpace G).map (RG.map f ≫ σ d)).hom =
        ((torsorTotalSpace G).map (RG.map f)).hom ≫ ((torsorTotalSpace G).map (σ d)).hom := by
      rw [Functor.map_comp]
      rfl
    have h' : ((torsorTotalSpace H).map (RH.map f ≫ ρ.app d)).hom =
        ((torsorTotalSpace H).map (RH.map f)).hom ≫ ((torsorTotalSpace H).map (ρ.app d)).hom := by
      rw [Functor.map_comp]
      rfl
    rw [h, (hσ c).1, ← hρ, h', ← Category.assoc, ← hmn f, Category.assoc, Category.assoc]
    exact congrArg (((torsorTotalSpace H).map (RH.map f)).hom ≫ ·) (hσ d).1

end HodgeAtoms.Stack
