module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

private theorem cellAt_natural {X Y : SchPseudofunctor.{0}} {a b : X ⟶ Y} (eq0 : a ≅ b)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) {x y : X.obj V} (m : x ⟶ y) :
    (a.app V).toFunctor.map m ≫ cellAt eq0.hom V y =
      cellAt eq0.hom V x ≫ (b.app V).toFunctor.map m :=
  (eq0.hom.as.app V).toNatTrans.naturality m

private theorem cellAt_hom_inv {X Y : SchPseudofunctor.{0}} {a b : X ⟶ Y} (eq0 : a ≅ b)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X.obj V) :
    cellAt eq0.hom V x ≫ cellAt eq0.inv V x = 𝟙 _ :=
  congrArg (fun m => (m.as.app V).toNatTrans.app x) eq0.hom_inv_id

private theorem cellAt_inv_hom {X Y : SchPseudofunctor.{0}} {a b : X ⟶ Y} (eq0 : a ≅ b)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X.obj V) :
    cellAt eq0.inv V x ≫ cellAt eq0.hom V x = 𝟙 _ :=
  congrArg (fun m => (m.as.app V).toNatTrans.app x) eq0.inv_hom_id

/-- The pullback of a cover to a common space is the base change, along the map
of the common space to its base, of the cover of that base pulled back from the
same scheme map. -/
theorem exists_commonCoverSquare {W Z P Z₁ D V U : StackInGroupoids.{0}} {B : Scheme.{0}}
    {π : St W ⟶ St Z} {u : St W ⟶ St P} {g : St Z ⟶ St Z₁} {cov : St P ⟶ St Z₁}
    {z : St Z₁ ⟶ St (schemeStack B)} {w : St P ⟶ St U} {π₀ : St U ⟶ St (schemeStack B)}
    {t : St Z ⟶ St D} {b : St D ⟶ St (schemeStack B)} {b' : St V ⟶ St D} {ρ : St V ⟶ St U}
    {σ : π ≫ g ≅ u ≫ cov} {c : cov ≫ z ≅ w ≫ π₀} {y : b' ≫ b ≅ ρ ≫ π₀}
    (h₁ : IsTwoCartesianWithCell (F := Z) (X := Z₁) (F' := W) (X' := P) g cov π u σ)
    (h₂ : IsTwoCartesianWithCell (F := Z₁) (X := schemeStack B) (F' := P) (X' := U) z π₀ cov w c)
    (h₃ : IsTwoCartesianWithCell (F := D) (X := schemeStack B) (F' := V) (X' := U) b π₀ b' ρ y)
    (e : g ≫ z ≅ t ≫ b) :
    ∃ (h : St W ⟶ St V) (cell : π ≫ t ≅ h ≫ b'),
      IsTwoCartesianWithCell (F := Z) (X := D) (F' := W) (X' := V) t b' π h cell ∧
        Nonempty (u ≫ w ≅ h ≫ ρ) := by
  have hZg := Z.isGroupoid
  have hZ₁g := Z₁.isGroupoid
  have hDg := D.isGroupoid
  have hVg := V.isGroupoid
  have hWg := W.isGroupoid
  have hPg := P.isGroupoid
  have hUg := U.isGroupoid
  have hBg := (schemeStack B).isGroupoid
  have p₁ := isTwoCartesianWithCell_iff_points.1 h₁
  have p₂ := isTwoCartesianWithCell_iff_points.1 h₂
  have p₃ := isTwoCartesianWithCell_iff_points.1 h₃
  let θ : (π ≫ t) ≫ b ≅ (u ≫ w) ≫ π₀ :=
    Bicategory.associator π t b ≪≫ Bicategory.whiskerLeftIso π e.symm ≪≫
      (Bicategory.associator π g z).symm ≪≫ Bicategory.whiskerRightIso σ z ≪≫
      Bicategory.associator u cov z ≪≫ Bicategory.whiskerLeftIso u c ≪≫
      (Bicategory.associator u w π₀).symm
  have hθ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : W.toSchPseudofunctor.obj T) :
      cellAt θ.hom T x = cellAt e.inv T ((π.app T).toFunctor.obj x) ≫
        (z.app T).toFunctor.map (cellAt σ.hom T x) ≫
        cellAt c.hom T ((u.app T).toFunctor.obj x) := by
    have h : 𝟙 _ ≫ cellAt e.inv T ((π.app T).toFunctor.obj x) ≫ 𝟙 _ ≫
        (z.app T).toFunctor.map (cellAt σ.hom T x) ≫ 𝟙 _ ≫
        cellAt c.hom T ((u.app T).toFunctor.obj x) ≫ 𝟙 _ =
        cellAt e.inv T ((π.app T).toFunctor.obj x) ≫
          (z.app T).toFunctor.map (cellAt σ.hom T x) ≫
          cellAt c.hom T ((u.app T).toFunctor.obj x) := by
      simp only [Category.id_comp, Category.comp_id]
    exact h
  obtain ⟨h, α, β, hlift⟩ := exists_lift_of_withCell (B := D) (D := schemeStack B) (C := U)
    (A := V) (top := b') (left := ρ) (right := b) (bottom := π₀) (cell := y) h₃
    (π ≫ t) (u ≫ w) θ
  have nσ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) {x x' : W.toSchPseudofunctor.obj T} (f : x ⟶ x') :
      (g.app T).toFunctor.map ((π.app T).toFunctor.map f) ≫ cellAt σ.hom T x' =
        cellAt σ.hom T x ≫ (cov.app T).toFunctor.map ((u.app T).toFunctor.map f) :=
    cellAt_natural σ T f
  have nβ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) {x x' : W.toSchPseudofunctor.obj T} (f : x ⟶ x') :
      (ρ.app T).toFunctor.map ((h.app T).toFunctor.map f) ≫ cellAt β.hom T x' =
        cellAt β.hom T x ≫ (w.app T).toFunctor.map ((u.app T).toFunctor.map f) :=
    cellAt_natural β T f
  have nα (T : LocallyDiscrete Scheme.{0}ᵒᵖ) {x x' : W.toSchPseudofunctor.obj T} (f : x ⟶ x') :
      (t.app T).toFunctor.map ((π.app T).toFunctor.map f) ≫ cellAt α.inv T x' =
        cellAt α.inv T x ≫ (b'.app T).toFunctor.map ((h.app T).toFunctor.map f) :=
    cellAt_natural α.symm T f
  have ne (T : LocallyDiscrete Scheme.{0}ᵒᵖ) {x x' : Z.toSchPseudofunctor.obj T} (f : x ⟶ x') :
      (z.app T).toFunctor.map ((g.app T).toFunctor.map f) ≫ cellAt e.hom T x' =
        cellAt e.hom T x ≫ (b.app T).toFunctor.map ((t.app T).toFunctor.map f) :=
    cellAt_natural e T f
  have ny (T : LocallyDiscrete Scheme.{0}ᵒᵖ) {x x' : V.toSchPseudofunctor.obj T} (f : x ⟶ x') :
      (b.app T).toFunctor.map ((b'.app T).toFunctor.map f) ≫ cellAt y.hom T x' =
        cellAt y.hom T x ≫ (π₀.app T).toFunctor.map ((ρ.app T).toFunctor.map f) :=
    cellAt_natural y T f
  have nc (T : LocallyDiscrete Scheme.{0}ᵒᵖ) {x x' : P.toSchPseudofunctor.obj T} (f : x ⟶ x') :
      (z.app T).toFunctor.map ((cov.app T).toFunctor.map f) ≫ cellAt c.hom T x' =
        cellAt c.hom T x ≫ (π₀.app T).toFunctor.map ((w.app T).toFunctor.map f) :=
    cellAt_natural c T f
  have hl (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : W.toSchPseudofunctor.obj T) :
      (b.app T).toFunctor.map (cellAt α.hom T x) ≫ cellAt e.inv T ((π.app T).toFunctor.obj x) ≫
        (z.app T).toFunctor.map (cellAt σ.hom T x) ≫ cellAt c.hom T ((u.app T).toFunctor.obj x) =
      cellAt y.hom T ((h.app T).toFunctor.obj x) ≫
        (π₀.app T).toFunctor.map (cellAt β.hom T x) := by
    have l := hlift T x
    rw [hθ] at l
    exact l
  have ei (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : Z.toSchPseudofunctor.obj T) :
      cellAt e.hom T x ≫ cellAt e.inv T x = 𝟙 _ := cellAt_hom_inv e T x
  have αi (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : W.toSchPseudofunctor.obj T) :
      cellAt α.inv T x ≫ cellAt α.hom T x = 𝟙 _ := cellAt_inv_hom α T x
  have hc (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : W.toSchPseudofunctor.obj T) :
      (z.app T).toFunctor.map (cellAt σ.hom T x) ≫ cellAt c.hom T ((u.app T).toFunctor.obj x) =
        cellAt e.hom T ((π.app T).toFunctor.obj x) ≫
          (b.app T).toFunctor.map (cellAt α.inv T x) ≫
          cellAt y.hom T ((h.app T).toFunctor.obj x) ≫
          (π₀.app T).toFunctor.map (cellAt β.hom T x) := by
    rw [← hl T x]
    symm
    erw [← (b.app T).toFunctor.map_comp_assoc, αi T x, (b.app T).toFunctor.map_id,
      Category.id_comp, reassoc_of% (ei T)]
  refine ⟨h, α.symm, isTwoCartesianWithCell_iff_points.2 ⟨?_, ?_, ?_⟩, ⟨β.symm⟩⟩
  · intro T x x' f f' hπ hh
    have hu : (u.app T).toFunctor.map f = (u.app T).toFunctor.map f' := by
      refine p₂.1 T _ _ _ _ ?_ ?_
      · have n₁ := nσ T f
        rw [hπ] at n₁
        exact (cancel_epi _).1 (n₁.symm.trans (nσ T f'))
      · have n₁ := nβ T f
        rw [hh] at n₁
        exact (cancel_epi _).1 (n₁.symm.trans (nβ T f'))
    exact p₁.1 T x x' f f' hπ hu
  · intro T x x' a m ham
    change (t.app T).toFunctor.map a ≫ cellAt α.inv T x' =
      cellAt α.inv T x ≫ (b'.app T).toFunctor.map m at ham
    let a₁ := cellAt σ.inv T x ≫ (g.app T).toFunctor.map a ≫ cellAt σ.hom T x'
    let a₂ := cellAt β.inv T x ≫ (ρ.app T).toFunctor.map m ≫ cellAt β.hom T x'
    have σi : cellAt σ.hom T x ≫ a₁ = (g.app T).toFunctor.map a ≫ cellAt σ.hom T x' := by
      dsimp only [a₁]
      erw [reassoc_of% (cellAt_hom_inv σ T x)]
    have βi : cellAt β.hom T x ≫ a₂ = (ρ.app T).toFunctor.map m ≫ cellAt β.hom T x' := by
      dsimp only [a₂]
      erw [reassoc_of% (cellAt_hom_inv β T x)]
    have compat : (z.app T).toFunctor.map a₁ ≫ cellAt c.hom T ((u.app T).toFunctor.obj x') =
        cellAt c.hom T ((u.app T).toFunctor.obj x) ≫ (π₀.app T).toFunctor.map a₂ := by
      refine (cancel_epi ((z.app T).toFunctor.map (cellAt σ.hom T x))).1 ?_
      erw [← (z.app T).toFunctor.map_comp_assoc, σi, (z.app T).toFunctor.map_comp_assoc, hc T x',
        reassoc_of% (ne T a), ← (b.app T).toFunctor.map_comp_assoc, ham,
        (b.app T).toFunctor.map_comp_assoc, reassoc_of% (ny T m)]
    obtain ⟨k, hk₁, hk₂⟩ := p₂.2.1 T _ _ a₁ a₂ compat
    obtain ⟨f, hf₁, hf₂⟩ := p₁.2.1 T x x' a k (by erw [hk₁, σi])
    refine ⟨f, hf₁, p₃.1 T _ _ _ _ ?_ ?_⟩
    · have n₁ := nα T f
      rw [hf₁] at n₁
      exact (cancel_epi _).1 (n₁.symm.trans ham)
    · have n₁ := nβ T f
      rw [hf₂, hk₂, βi] at n₁
      exact (cancel_mono _).1 n₁
  · intro T a v φ
    let θ₂ := cellAt e.hom T a ≫ (b.app T).toFunctor.map φ ≫ cellAt y.hom T v
    obtain ⟨q, f₁, g₁, hq⟩ := p₂.2.2 T ((g.app T).toFunctor.obj a) ((ρ.app T).toFunctor.obj v) θ₂
    obtain ⟨x, f₂, g₂, hx⟩ := p₁.2.2 T a q (inv f₁)
    let m₁ := cellAt α.hom T x ≫ (t.app T).toFunctor.map f₂ ≫ φ
    let m₂ := cellAt β.hom T x ≫ (w.app T).toFunctor.map g₂ ≫ g₁
    have compat : (b.app T).toFunctor.map m₁ ≫ cellAt y.hom T v =
        cellAt y.hom T ((h.app T).toFunctor.obj x) ≫ (π₀.app T).toFunctor.map m₂ := by
      have hx' : (g.app T).toFunctor.map f₂ =
          (cellAt σ.hom T x ≫ (cov.app T).toFunctor.map g₂) ≫ f₁ :=
        (IsIso.comp_inv_eq f₁).1 hx
      dsimp only [m₁, m₂]
      symm
      erw [(π₀.app T).toFunctor.map_comp, (π₀.app T).toFunctor.map_comp,
        ← reassoc_of% (hl T x), ← reassoc_of% (nc T g₂), ← hq,
        ← (z.app T).toFunctor.map_comp_assoc, ← (z.app T).toFunctor.map_comp_assoc, ← hx',
        reassoc_of% (ne T f₂), reassoc_of% (cellAt_inv_hom e T),
        (b.app T).toFunctor.map_comp, (b.app T).toFunctor.map_comp]
      simp only [Category.assoc]
    obtain ⟨k, hk₁, hk₂⟩ := p₃.2.1 T _ _ m₁ m₂ compat
    refine ⟨x, f₂, k, ?_⟩
    change (t.app T).toFunctor.map f₂ ≫ φ = cellAt α.inv T x ≫ (b'.app T).toFunctor.map k
    erw [hk₁, reassoc_of% (αi T x)]

end HodgeAtoms
