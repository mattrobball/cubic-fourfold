module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.section_family

public section
open CategoryTheory Opposite

universe w v u

namespace HodgeAtoms.Stack

variable {S : Type u} [Category.{v} S] {M U M₀ U₀ : Type*} [Category* M] [Category* U]
  [Category* M₀] [Category* U₀]

/-- A presentation of the objects with a section pulls back along a 2-pullback square of
categories, if arrows into the image of the base change can be lifted. -/
theorem SectionFamily.exists_pullback {P₀ : U₀ ⥤ M₀} {b₀ : M₀ ⥤ S} {Φ₀ : M₀ ⥤ Sᵒᵖ ⥤ Type v}
    {p₀ : Φ₀ ⟶ b₀ ⋙ yoneda} (F₀ : SectionFamily P₀ b₀ Φ₀ p₀) {P : U ⥤ M} (G : M ⥤ M₀)
    (H : U ⥤ U₀) (γ : P ⋙ G ≅ H ⋙ P₀)
    (inj : ∀ {x y : U} (m m' : x ⟶ y), P.map m = P.map m' → H.map m = H.map m' → m = m')
    (full : ∀ (x y : U) (g : P.obj x ⟶ P.obj y) (k : H.obj x ⟶ H.obj y),
      G.map g ≫ γ.hom.app y = γ.hom.app x ≫ P₀.map k → ∃ h : x ⟶ y, P.map h = g ∧ H.map h = k)
    (ess : ∀ (c : M) (t : U₀) (e : P₀.obj t ≅ G.obj c), ∃ (x : U) (a : P.obj x ≅ c)
      (k : H.obj x ≅ t), γ.hom.app x ≫ P₀.map k.hom ≫ e.hom = G.map a.hom)
    (cart : ∀ (z : M) (y : M₀) (c : y ⟶ G.obj z), ∃ (z' : M) (d : z' ⟶ z) (i : y ≅ G.obj z'),
      i.hom ≫ G.map d = c) :
    ∃ F : SectionFamily P (G ⋙ b₀) (G ⋙ Φ₀) (Functor.whiskerLeft G p₀), ∀ v,
      F.sec v ≫ Φ₀.map (γ.hom.app v) =
        yoneda.map (b₀.map (γ.hom.app v)) ≫ F₀.sec (H.obj v) := by
  have hγ1 : ∀ x : U, γ.hom.app x ≫ γ.inv.app x = 𝟙 (G.obj (P.obj x)) :=
    fun x => γ.hom_inv_id_app x
  have hγ2 : ∀ x : U, γ.inv.app x ≫ γ.hom.app x = 𝟙 (P₀.obj (H.obj x)) :=
    fun x => γ.inv_hom_id_app x
  have hγnat : ∀ {x y : U} (a : x ⟶ y),
      G.map (P.map a) ≫ γ.hom.app y = γ.hom.app x ≫ P₀.map (H.map a) :=
    fun a => γ.hom.naturality a
  have hγnatInv : ∀ {x y : U} (a : x ⟶ y),
      P₀.map (H.map a) ≫ γ.inv.app y = γ.inv.app x ≫ G.map (P.map a) :=
    fun a => γ.inv.naturality a
  -- The transported section, expanded.
  have hA : ∀ x : U, F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x) =
      yoneda.map (b₀.map (γ.inv.app x)) ≫
        (yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x)) := by
    intro x
    calc F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x)
        = yoneda.map (b₀.map (γ.inv.app x ≫ γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫
            Φ₀.map (γ.inv.app x) := by
          simp [hγ2 x]
      _ = yoneda.map (b₀.map (γ.inv.app x)) ≫ yoneda.map (b₀.map (γ.hom.app x)) ≫
            F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x) := by
          simp only [Functor.map_comp, Category.assoc]
      _ = yoneda.map (b₀.map (γ.inv.app x)) ≫
            (yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫
              Φ₀.map (γ.inv.app x)) := by
          simp only [Category.assoc]
  have hB : ∀ x : U,
      (yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x)) ≫
        Φ₀.map (γ.hom.app x) =
        yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) := by
    intro x
    calc (yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x)) ≫
          Φ₀.map (γ.hom.app x)
        = yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫
            Φ₀.map (γ.inv.app x ≫ γ.hom.app x) := by
          simp only [Category.assoc, ← Functor.map_comp]
      _ = yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫ Φ₀.map (𝟙 _) := by
          rw [hγ2 x]
      _ = yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫ 𝟙 _ := by
          rw [Functor.map_id]
      _ = yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) := by
          rw [Category.comp_id]
  refine ⟨{ sec := ?_, over := ?_, nat := ?_, lift := ?_, exist := ?_ }, ?_⟩
  · -- sec
    intro x
    exact yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x)
  · -- over
    intro x
    show (yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x)) ≫
        p₀.app (G.obj (P.obj x)) = 𝟙 (yoneda.obj (b₀.obj (G.obj (P.obj x))))
    have hnat0 : Φ₀.map (γ.inv.app x) ≫ p₀.app (G.obj (P.obj x)) =
        p₀.app (P₀.obj (H.obj x)) ≫ yoneda.map (b₀.map (γ.inv.app x)) :=
      p₀.naturality (γ.inv.app x)
    have step1 : F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x) ≫ p₀.app (G.obj (P.obj x)) =
        yoneda.map (b₀.map (γ.inv.app x)) := by
      calc F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x) ≫ p₀.app (G.obj (P.obj x))
          = F₀.sec (H.obj x) ≫ (p₀.app (P₀.obj (H.obj x)) ≫
              yoneda.map (b₀.map (γ.inv.app x))) := by
            rw [hnat0]
        _ = (F₀.sec (H.obj x) ≫ p₀.app (P₀.obj (H.obj x))) ≫
              yoneda.map (b₀.map (γ.inv.app x)) := by
            rw [Category.assoc]
        _ = yoneda.map (b₀.map (γ.inv.app x)) := by
            rw [F₀.over (H.obj x), Category.id_comp]
    calc (yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x)) ≫
          p₀.app (G.obj (P.obj x))
        = yoneda.map (b₀.map (γ.hom.app x)) ≫
            (F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x) ≫ p₀.app (G.obj (P.obj x))) := by
          simp only [Category.assoc]
      _ = yoneda.map (b₀.map (γ.hom.app x)) ≫ yoneda.map (b₀.map (γ.inv.app x)) := by
          rw [step1]
      _ = yoneda.map (b₀.map (γ.hom.app x ≫ γ.inv.app x)) := by
          rw [← Functor.map_comp, ← Functor.map_comp]
      _ = 𝟙 (yoneda.obj (b₀.obj (G.obj (P.obj x)))) := by
          simp [hγ1 x]
  · -- nat
    intro x y a
    show (yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x)) ≫
        Φ₀.map (G.map (P.map a)) =
      yoneda.map (b₀.map (G.map (P.map a))) ≫
        (yoneda.map (b₀.map (γ.hom.app y)) ≫ F₀.sec (H.obj y) ≫ Φ₀.map (γ.inv.app y))
    calc (yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x)) ≫
          Φ₀.map (G.map (P.map a))
        = yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫
            Φ₀.map (γ.inv.app x ≫ G.map (P.map a)) := by
          simp only [Category.assoc, ← Functor.map_comp]
      _ = yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫
            Φ₀.map (P₀.map (H.map a) ≫ γ.inv.app y) := by
          rw [← hγnatInv a]
      _ = yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫
            (Φ₀.map (P₀.map (H.map a)) ≫ Φ₀.map (γ.inv.app y)) := by
          rw [Functor.map_comp]
      _ = yoneda.map (b₀.map (γ.hom.app x)) ≫
            (F₀.sec (H.obj x) ≫ Φ₀.map (P₀.map (H.map a))) ≫ Φ₀.map (γ.inv.app y) := by
          simp only [Category.assoc]
      _ = yoneda.map (b₀.map (γ.hom.app x)) ≫
            (yoneda.map (b₀.map (P₀.map (H.map a))) ≫ F₀.sec (H.obj y)) ≫
            Φ₀.map (γ.inv.app y) := by
          rw [F₀.nat (H.map a)]
      _ = yoneda.map (b₀.map (G.map (P.map a) ≫ γ.hom.app y)) ≫ F₀.sec (H.obj y) ≫
            Φ₀.map (γ.inv.app y) := by
          simp only [← Category.assoc, ← Functor.map_comp]
          rw [← hγnat a]
      _ = yoneda.map (b₀.map (G.map (P.map a))) ≫ yoneda.map (b₀.map (γ.hom.app y)) ≫
            F₀.sec (H.obj y) ≫ Φ₀.map (γ.inv.app y) := by
          simp only [Functor.map_comp, Category.assoc]
      _ = yoneda.map (b₀.map (G.map (P.map a))) ≫
            (yoneda.map (b₀.map (γ.hom.app y)) ≫ F₀.sec (H.obj y) ≫
              Φ₀.map (γ.inv.app y)) := by
          simp only [Category.assoc]
  · -- lift
    intro x y t ht
    have ht' : (yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫
          Φ₀.map (γ.inv.app x)) ≫ Φ₀.map (G.map t) =
        yoneda.map (b₀.map (G.map t)) ≫
          (yoneda.map (b₀.map (γ.hom.app y)) ≫ F₀.sec (H.obj y) ≫ Φ₀.map (γ.inv.app y)) := ht
    set k := γ.inv.app x ≫ G.map t ≫ γ.hom.app y with hk_def
    have hk_respects : F₀.sec (H.obj x) ≫ Φ₀.map k =
        yoneda.map (b₀.map k) ≫ F₀.sec (H.obj y) := by
      calc F₀.sec (H.obj x) ≫ Φ₀.map k
          = F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x) ≫ Φ₀.map (G.map t) ≫
              Φ₀.map (γ.hom.app y) := by
            rw [hk_def]
            simp only [Functor.map_comp]
        _ = (F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x)) ≫ Φ₀.map (G.map t) ≫
              Φ₀.map (γ.hom.app y) := by
            simp only [Category.assoc]
        _ = (yoneda.map (b₀.map (γ.inv.app x)) ≫
              (yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫
                Φ₀.map (γ.inv.app x))) ≫ Φ₀.map (G.map t) ≫ Φ₀.map (γ.hom.app y) := by
            exact congrArg (fun f => f ≫ Φ₀.map (G.map t) ≫ Φ₀.map (γ.hom.app y)) (hA x)
        _ = yoneda.map (b₀.map (γ.inv.app x)) ≫
              ((yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫
                Φ₀.map (γ.inv.app x)) ≫ Φ₀.map (G.map t)) ≫ Φ₀.map (γ.hom.app y) := by
            simp only [Category.assoc]
        _ = yoneda.map (b₀.map (γ.inv.app x)) ≫
              (yoneda.map (b₀.map (G.map t)) ≫
                (yoneda.map (b₀.map (γ.hom.app y)) ≫ F₀.sec (H.obj y) ≫
                  Φ₀.map (γ.inv.app y))) ≫ Φ₀.map (γ.hom.app y) := by
            rw [ht']
        _ = yoneda.map (b₀.map (γ.inv.app x)) ≫ yoneda.map (b₀.map (G.map t)) ≫
              ((yoneda.map (b₀.map (γ.hom.app y)) ≫ F₀.sec (H.obj y) ≫
                Φ₀.map (γ.inv.app y)) ≫ Φ₀.map (γ.hom.app y)) := by
            simp only [Category.assoc]
        _ = yoneda.map (b₀.map (γ.inv.app x)) ≫ yoneda.map (b₀.map (G.map t)) ≫
              (yoneda.map (b₀.map (γ.hom.app y)) ≫ F₀.sec (H.obj y)) := by
            rw [hB y]
        _ = yoneda.map (b₀.map k) ≫ F₀.sec (H.obj y) := by
            rw [hk_def]
            simp only [← Category.assoc, ← Functor.map_comp]
    obtain ⟨h0, hh0, h0uniq⟩ := F₀.lift k hk_respects
    have hfullcond : G.map t ≫ γ.hom.app y = γ.hom.app x ≫ P₀.map h0 := by
      calc G.map t ≫ γ.hom.app y
          = γ.hom.app x ≫ k := by
            simp [hk_def]
        _ = γ.hom.app x ≫ P₀.map h0 := by
            rw [hh0]
    obtain ⟨h, hhP, hhH⟩ := full x y t h0 hfullcond
    refine ⟨h, hhP, ?_⟩
    intro h' hhP'
    apply inj h' h
    · rw [hhP', hhP]
    · rw [hhH]
      apply h0uniq
      have hnat := hγnat h'
      rw [hhP'] at hnat
      calc P₀.map (H.map h')
          = γ.inv.app x ≫ γ.hom.app x ≫ P₀.map (H.map h') := by
            simp
        _ = γ.inv.app x ≫ G.map t ≫ γ.hom.app y := by
            rw [← hnat]
        _ = k := hk_def.symm
  · -- exist
    intro z T q
    obtain ⟨v0, e0, c0, hc0⟩ := F₀.exist (G.obj z) q
    obtain ⟨z', d, i, hi⟩ := cart z (P₀.obj v0) c0
    obtain ⟨x, a, k, hkess⟩ := ess z' v0 i
    have hinside : P₀.map k.inv ≫ γ.inv.app x ≫ G.map (a.hom ≫ d) = c0 := by
      calc P₀.map k.inv ≫ γ.inv.app x ≫ G.map (a.hom ≫ d)
          = P₀.map k.inv ≫ γ.inv.app x ≫ (G.map a.hom ≫ G.map d) := by
            rw [G.map_comp]
        _ = P₀.map k.inv ≫ γ.inv.app x ≫
              ((γ.hom.app x ≫ P₀.map k.hom ≫ i.hom) ≫ G.map d) := by
            rw [← hkess]
        _ = P₀.map k.inv ≫ (γ.inv.app x ≫ γ.hom.app x) ≫ P₀.map k.hom ≫ i.hom ≫
              G.map d := by
            simp only [Category.assoc]
        _ = P₀.map k.inv ≫ P₀.map k.hom ≫ i.hom ≫ G.map d := by
            rw [hγ2 x]
            simp only [Category.id_comp]
        _ = P₀.map (k.inv ≫ k.hom) ≫ i.hom ≫ G.map d := by
            simp only [← Category.assoc, ← Functor.map_comp]
        _ = i.hom ≫ G.map d := by
            rw [k.inv_hom_id]
            simp only [Functor.map_id, Category.id_comp]
        _ = c0 := hi
    refine ⟨x, ⟨e0.hom ≫ b₀.map (P₀.map k.inv) ≫ b₀.map (γ.inv.app x),
      b₀.map (γ.hom.app x) ≫ b₀.map (P₀.map k.hom) ≫ e0.inv, ?_, ?_⟩, a.hom ≫ d, ?_⟩
    · calc (e0.hom ≫ b₀.map (P₀.map k.inv) ≫ b₀.map (γ.inv.app x)) ≫
            (b₀.map (γ.hom.app x) ≫ b₀.map (P₀.map k.hom) ≫ e0.inv)
          = e0.hom ≫ b₀.map (P₀.map k.inv) ≫
              (b₀.map (γ.inv.app x) ≫ b₀.map (γ.hom.app x)) ≫ b₀.map (P₀.map k.hom) ≫
              e0.inv := by
            simp only [Category.assoc]
        _ = e0.hom ≫ b₀.map (P₀.map k.inv) ≫ b₀.map (P₀.map k.hom) ≫ e0.inv := by
            have hmid : b₀.map (γ.inv.app x) ≫ b₀.map (γ.hom.app x) =
                𝟙 (b₀.obj (P₀.obj (H.obj x))) := by
              simp only [← Functor.map_comp, hγ2]
              exact b₀.map_id _
            rw [hmid, Category.id_comp]
        _ = e0.hom ≫ (b₀.map (P₀.map k.inv) ≫ b₀.map (P₀.map k.hom)) ≫ e0.inv := by
            simp only [Category.assoc]
        _ = e0.hom ≫ e0.inv := by
            have hmid2 : b₀.map (P₀.map k.inv) ≫ b₀.map (P₀.map k.hom) =
                𝟙 (b₀.obj (P₀.obj v0)) := by
              simp only [← Functor.map_comp, k.inv_hom_id, Functor.map_id]
            simp only [hmid2, Category.id_comp]
        _ = 𝟙 T := by rw [e0.hom_inv_id]
    · calc (b₀.map (γ.hom.app x) ≫ b₀.map (P₀.map k.hom) ≫ e0.inv) ≫
            (e0.hom ≫ b₀.map (P₀.map k.inv) ≫ b₀.map (γ.inv.app x))
          = b₀.map (γ.hom.app x) ≫ b₀.map (P₀.map k.hom) ≫ (e0.inv ≫ e0.hom) ≫
              b₀.map (P₀.map k.inv) ≫ b₀.map (γ.inv.app x) := by
            simp only [Category.assoc]
        _ = b₀.map (γ.hom.app x) ≫ b₀.map (P₀.map k.hom) ≫ b₀.map (P₀.map k.inv) ≫
              b₀.map (γ.inv.app x) := by
            rw [e0.inv_hom_id, Category.id_comp]
        _ = b₀.map (γ.hom.app x) ≫ (b₀.map (P₀.map k.hom) ≫ b₀.map (P₀.map k.inv)) ≫
              b₀.map (γ.inv.app x) := by
            simp only [Category.assoc]
        _ = b₀.map (γ.hom.app x) ≫ b₀.map (γ.inv.app x) := by
            have hmid : b₀.map (P₀.map k.hom) ≫ b₀.map (P₀.map k.inv) =
                𝟙 (b₀.obj (P₀.obj (H.obj x))) := by
              simp only [← Functor.map_comp, k.hom_inv_id, Functor.map_id]
            rw [hmid]
            exact congrArg (fun f => b₀.map (γ.hom.app x) ≫ f) (Category.id_comp _)
        _ = 𝟙 (b₀.obj (G.obj (P.obj x))) := by
            simp only [← Functor.map_comp, hγ1]
            exact b₀.map_id _
    · show yoneda.map (e0.hom ≫ b₀.map (P₀.map k.inv) ≫ b₀.map (γ.inv.app x)) ≫
          (yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x)) ≫
          Φ₀.map (G.map (a.hom ≫ d)) = q
      calc yoneda.map (e0.hom ≫ b₀.map (P₀.map k.inv) ≫ b₀.map (γ.inv.app x)) ≫
            (yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x)) ≫
            Φ₀.map (G.map (a.hom ≫ d))
          = yoneda.map e0.hom ≫ yoneda.map (b₀.map (P₀.map k.inv)) ≫
              yoneda.map (b₀.map (γ.inv.app x)) ≫
              (yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫
                Φ₀.map (γ.inv.app x)) ≫ Φ₀.map (G.map (a.hom ≫ d)) := by
            simp only [Functor.map_comp, Category.assoc]
        _ = yoneda.map e0.hom ≫ yoneda.map (b₀.map (P₀.map k.inv)) ≫
              (yoneda.map (b₀.map (γ.inv.app x)) ≫
                (yoneda.map (b₀.map (γ.hom.app x)) ≫ F₀.sec (H.obj x) ≫
                  Φ₀.map (γ.inv.app x))) ≫ Φ₀.map (G.map (a.hom ≫ d)) := by
            simp only [Category.assoc]
        _ = yoneda.map e0.hom ≫ yoneda.map (b₀.map (P₀.map k.inv)) ≫
              (F₀.sec (H.obj x) ≫ Φ₀.map (γ.inv.app x)) ≫
              Φ₀.map (G.map (a.hom ≫ d)) := by
            rw [← hA x]
        _ = yoneda.map e0.hom ≫ (yoneda.map (b₀.map (P₀.map k.inv)) ≫ F₀.sec (H.obj x)) ≫
              Φ₀.map (γ.inv.app x) ≫ Φ₀.map (G.map (a.hom ≫ d)) := by
            simp only [Category.assoc]
        _ = yoneda.map e0.hom ≫ (F₀.sec v0 ≫ Φ₀.map (P₀.map k.inv)) ≫
              Φ₀.map (γ.inv.app x) ≫ Φ₀.map (G.map (a.hom ≫ d)) := by
            rw [← F₀.nat k.inv]
        _ = yoneda.map e0.hom ≫ F₀.sec v0 ≫
              Φ₀.map (P₀.map k.inv ≫ γ.inv.app x ≫ G.map (a.hom ≫ d)) := by
            simp only [Category.assoc, ← Functor.map_comp]
        _ = yoneda.map e0.hom ≫ F₀.sec v0 ≫ Φ₀.map c0 := by
            rw [hinside]
        _ = q := hc0
  · -- the identifying equation
    intro x
    exact hB x
