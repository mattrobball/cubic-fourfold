module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.AlgebraicGeometry.Sites.QuasiCompact
import Mathlib.CategoryTheory.Sites.Descent.Precoverage
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Bicategory

universe v w u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Effective descent is transitive under composition of covering families: if `F` is a `J`-prestack,
satisfies effective descent for a `J`-covering family `p : U k ⟶ T`, and satisfies effective descent
for a `J`-covering family `q k : V k i ⟶ U k` over each `U k`, then `F` satisfies effective descent
for the composite family `q k i ≫ p k : V k i ⟶ T`. -/
theorem isStackFor_bind {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}) [F.IsPrestack J]
    {T : C} {κ : Type t₁} {U : κ → C} (p : ∀ k, U k ⟶ T)
    (hp_mem : Sieve.ofArrows U p ∈ J T) (hp_stack : F.IsStackFor (Presieve.ofArrows U p))
    {ι : κ → Type t₂} {V : ∀ k, ι k → C} (q : ∀ k, ∀ i, V k i ⟶ U k)
    (hq_mem : ∀ k, Sieve.ofArrows (V k) (q k) ∈ J (U k))
    (hq_stack : ∀ k, F.IsStackFor (Presieve.ofArrows (V k) (q k))) :
    F.IsStackFor (Presieve.ofArrows (fun ki : Σ k, ι k ↦ V ki.1 ki.2)
      (fun ki ↦ q ki.1 ki.2 ≫ p ki.1)) := by
  let pq : ∀ ki : Σ k, ι k, V ki.1 ki.2 ⟶ T := fun ki ↦ q ki.1 ki.2 ≫ p ki.1
  have hpq_mem : Sieve.ofArrows (fun ki : Σ k, ι k ↦ V ki.1 ki.2) pq ∈ J T := by
    refine J.transitive hp_mem _ fun Y g hg ↦ ?_
    rcases hg with ⟨_, a, _, ⟨k⟩, rfl⟩
    refine J.superset_covering ?_ (J.pullback_stable a (hq_mem k))
    rintro Z h ⟨_, b, _, ⟨i⟩, hb⟩
    exact ⟨V k i, b, pq ⟨k, i⟩, Presieve.ofArrows.mk (⟨k, i⟩ : Σ k, ι k),
      by rw [← Category.assoc, hb, Category.assoc]⟩
  rw [Pseudofunctor.isStackFor_ofArrows_iff]
  have hff := F.fullyFaithfulToDescentData pq hpq_mem
  have := hff.faithful
  have := hff.full
  have : (F.toDescentData pq).EssSurj := ⟨fun D ↦ by
    -- Restrict D to each k : κ.
    let Dk : ∀ k : κ, F.DescentData (q k) := fun k ↦
      { obj i := D.obj ⟨k, i⟩
        hom Y r i₁ i₂ f₁ f₂ hf₁ hf₂ :=
          D.hom (i₁ := ⟨k, i₁⟩) (i₂ := ⟨k, i₂⟩) (r ≫ p k) f₁ f₂
            (by rw [← Category.assoc, hf₁]) (by rw [← Category.assoc, hf₂])
        pullHom_hom Y' Y g r r' hr i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
          D.pullHom_hom (i₁ := ⟨k, i₁⟩) (i₂ := ⟨k, i₂⟩) g (r ≫ p k) (r' ≫ p k)
            (by rw [reassoc_of% hr]) f₁ f₂
            (by rw [← Category.assoc, hf₁]) (by rw [← Category.assoc, hf₂])
            gf₁ gf₂ hgf₁ hgf₂
        hom_self Y r i g hg :=
          D.hom_self (i := ⟨k, i⟩) (r ≫ p k) g (by rw [← Category.assoc, hg])
        hom_comp Y r i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ :=
          D.hom_comp (i₁ := ⟨k, i₁⟩) (i₂ := ⟨k, i₂⟩) (i₃ := ⟨k, i₃⟩) (r ≫ p k) f₁ f₂ f₃
            (by rw [← Category.assoc, hf₁]) (by rw [← Category.assoc, hf₂])
            (by rw [← Category.assoc, hf₃]) }
    -- Descend Dk k along q k (opaque Mk and ek via obtain).
    have hMk_ex : ∀ k : κ, ∃ (X : F.obj (.mk (op (U k)))),
        Nonempty ((F.toDescentData (q k)).obj X ≅ Dk k) := fun k ↦ by
      have : (F.toDescentData (q k)).IsEquivalence :=
        (F.isStackFor_ofArrows_iff (q k)).mp (hq_stack k)
      exact ⟨(F.toDescentData (q k)).objPreimage (Dk k),
        ⟨(F.toDescentData (q k)).objObjPreimageIso (Dk k)⟩⟩
    choose Mk hek using hMk_ex
    let ek : ∀ k, (F.toDescentData (q k)).obj (Mk k) ≅ Dk k := fun k ↦ (hek k).some
    -- Canonical comparison iso r^* (Mk k) ≅ b^* (D.obj ⟨k, i⟩) for b ≫ q k i = r.
    have hisoAt_ex : ∃ (isoAt : ∀ {k : κ} {Z : C} (r : Z ⟶ U k) {i : ι k} (b : Z ⟶ V k i)
        (_ : b ≫ q k i = r),
        (F.map r.op.toLoc).toFunctor.obj (Mk k) ≅
          (F.map b.op.toLoc).toFunctor.obj (D.obj ⟨k, i⟩)),
        (∀ {k : κ} {Z : C} (r : Z ⟶ U k) {i : ι k} (b : Z ⟶ V k i) (hb : b ≫ q k i = r),
          (isoAt r b hb).hom =
            (F.mapComp' (q k i).op.toLoc b.op.toLoc r.op.toLoc
              (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hb])).hom.toNatTrans.app (Mk k) ≫
            (F.map b.op.toLoc).toFunctor.map ((ek k).hom.hom i)) ∧
        (∀ {k : κ} {Z : C} (r : Z ⟶ U k) {i₁ i₂ : ι k}
          (b₁ : Z ⟶ V k i₁) (b₂ : Z ⟶ V k i₂) (hb₁ : b₁ ≫ q k i₁ = r) (hb₂ : b₂ ≫ q k i₂ = r),
          (isoAt r b₁ hb₁).hom ≫
            D.hom (i₁ := ⟨k, i₁⟩) (i₂ := ⟨k, i₂⟩) (r ≫ p k) b₁ b₂
              (by rw [← Category.assoc, hb₁]) (by rw [← Category.assoc, hb₂]) =
            (isoAt r b₂ hb₂).hom) ∧
        (∀ {k : κ} {Z Z' : C} (g : Z' ⟶ Z) (r : Z ⟶ U k) (r' : Z' ⟶ U k)
          (hr : g ≫ r = r') {i : ι k} (b : Z ⟶ V k i) (b' : Z' ⟶ V k i)
          (hb : b ≫ q k i = r) (hgb : g ≫ b = b') (hb' : b' ≫ q k i = r'),
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom (isoAt r b hb).hom g r' b' hr hgb =
            (isoAt r' b' hb').hom) ∧
        (∀ {k : κ} {Z Z' : C} (g : Z' ⟶ Z) (r : Z ⟶ U k) (r' : Z' ⟶ U k)
          (hr : g ≫ r = r') {i : ι k} (b : Z ⟶ V k i) (b' : Z' ⟶ V k i)
          (hb : b ≫ q k i = r) (hgb : g ≫ b = b') (hb' : b' ≫ q k i = r'),
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom (isoAt r b hb).inv g b' r' hgb hr =
            (isoAt r' b' hb').inv) := by
      let isoAt₀ : ∀ {k : κ} {Z : C} (r : Z ⟶ U k) {i : ι k} (b : Z ⟶ V k i)
          (_ : b ≫ q k i = r),
          (F.map r.op.toLoc).toFunctor.obj (Mk k) ≅
            (F.map b.op.toLoc).toFunctor.obj (D.obj ⟨k, i⟩) :=
        fun {k Z} r {i} b hb ↦
          (Cat.Hom.toNatIso (F.mapComp' (q k i).op.toLoc b.op.toLoc r.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hb]))).app (Mk k) ≪≫
          (F.map b.op.toLoc).toFunctor.mapIso
            { hom := (ek k).hom.hom i
              inv := (ek k).inv.hom i
              hom_inv_id := congrArg (fun φ ↦ φ.hom i) (ek k).hom_inv_id
              inv_hom_id := congrArg (fun φ ↦ φ.hom i) (ek k).inv_hom_id }
      refine ⟨@isoAt₀, fun {k Z} r {i} b hb ↦ rfl, ?_, ?_, ?_⟩
      · intro k Z r i₁ i₂ b₁ b₂ hb₁ hb₂
        have hcomm := (ek k).hom.comm r b₁ b₂ hb₁ hb₂
        dsimp [isoAt₀, Dk, Pseudofunctor.toDescentData,
          Pseudofunctor.DescentData.ofObj] at hcomm ⊢
        rw [Category.assoc, hcomm]
        simp
      · intro k Z Z' g r r' hr i b b' hb hgb hb'
        dsimp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, isoAt₀, Cat.Hom.toNatIso]
        rw [Functor.map_comp, Category.assoc,
          F.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app_assoc (q k i).op.toLoc b.op.toLoc
            g.op.toLoc r.op.toLoc b'.op.toLoc r'.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hb])
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hgb])
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hr])]
        have hnat := F.mapComp'_naturality_2 b.op.toLoc g.op.toLoc b'.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hgb]) ((ek k).hom.hom i)
        dsimp [Dk, Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj] at hnat
        rw [hnat]
      · intro k Z Z' g r r' hr i b b' hb hgb hb'
        dsimp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, isoAt₀, Cat.Hom.toNatIso]
        rw [Functor.map_comp, Category.assoc,
          F.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv_app (q k i).op.toLoc b.op.toLoc
            g.op.toLoc r.op.toLoc b'.op.toLoc r'.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hb])
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hgb])
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hr])]
        have hnat := F.mapComp'_naturality_2_assoc b.op.toLoc g.op.toLoc b'.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hgb]) ((ek k).inv.hom i)
          ((F.mapComp' (q k i).op.toLoc b'.op.toLoc r'.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hb'])).inv.toNatTrans.app (Mk k))
        dsimp [Dk, Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj] at hnat
        exact hnat
    obtain ⟨isoAt, hisoAt_hom, hisoAt_change, hisoAt_pullHom, hisoAt_inv_pullHom⟩ := hisoAt_ex
    have hisoAt_inv_change : ∀ {k : κ} {Z : C} (r : Z ⟶ U k) {i₁ i₂ : ι k}
        (b₁ : Z ⟶ V k i₁) (b₂ : Z ⟶ V k i₂) (hb₁ : b₁ ≫ q k i₁ = r) (hb₂ : b₂ ≫ q k i₂ = r),
        D.hom (i₁ := ⟨k, i₁⟩) (i₂ := ⟨k, i₂⟩) (r ≫ p k) b₁ b₂
          (by rw [← Category.assoc, hb₁]) (by rw [← Category.assoc, hb₂]) ≫
          (isoAt r b₂ hb₂).inv = (isoAt r b₁ hb₁).inv := by
      intro k Z r i₁ i₂ b₁ b₂ hb₁ hb₂
      rw [← cancel_epi (isoAt r b₁ hb₁).hom, ← Category.assoc, hisoAt_change r b₁ b₂ hb₁ hb₂]
      simp
    -- Local gluing morphism on a common lift (b₁, b₂) over g : Z ⟶ W.
    let mor : ∀ {W : C} (r : W ⟶ T) {k₁ k₂ : κ} (a₁ : W ⟶ U k₁) (a₂ : W ⟶ U k₂)
        (_ : a₁ ≫ p k₁ = r) (_ : a₂ ≫ p k₂ = r) {Z : C} (g : Z ⟶ W)
        {i₁ : ι k₁} {i₂ : ι k₂} (b₁ : Z ⟶ V k₁ i₁) (b₂ : Z ⟶ V k₂ i₂)
        (_ : b₁ ≫ q k₁ i₁ = g ≫ a₁) (_ : b₂ ≫ q k₂ i₂ = g ≫ a₂),
        (F.presheafHom ((F.map a₁.op.toLoc).toFunctor.obj (Mk k₁))
          ((F.map a₂.op.toLoc).toFunctor.obj (Mk k₂))).obj (op (Over.mk g)) :=
      fun {W} r {k₁ k₂} a₁ a₂ ha₁ ha₂ {Z} g {i₁ i₂} b₁ b₂ hb₁ hb₂ ↦
        (F.mapComp' a₁.op.toLoc g.op.toLoc (g ≫ a₁).op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).inv.toNatTrans.app (Mk k₁) ≫
        (isoAt (g ≫ a₁) b₁ hb₁).hom ≫
        D.hom (i₁ := ⟨k₁, i₁⟩) (i₂ := ⟨k₂, i₂⟩) (g ≫ r) b₁ b₂
          (by rw [← Category.assoc, hb₁, Category.assoc, ha₁])
          (by rw [← Category.assoc, hb₂, Category.assoc, ha₂]) ≫
        (isoAt (g ≫ a₂) b₂ hb₂).inv ≫
        (F.mapComp' a₂.op.toLoc g.op.toLoc (g ≫ a₂).op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app (Mk k₂)
    have hmor_unique : ∀ {W : C} (r : W ⟶ T) {k₁ k₂ : κ} (a₁ : W ⟶ U k₁) (a₂ : W ⟶ U k₂)
        (ha₁ : a₁ ≫ p k₁ = r) (ha₂ : a₂ ≫ p k₂ = r) {Z : C} (g : Z ⟶ W)
        {i₁ i₁' : ι k₁} {i₂ i₂' : ι k₂}
        (b₁ : Z ⟶ V k₁ i₁) (b₁' : Z ⟶ V k₁ i₁') (b₂ : Z ⟶ V k₂ i₂) (b₂' : Z ⟶ V k₂ i₂')
        (hb₁ : b₁ ≫ q k₁ i₁ = g ≫ a₁) (hb₁' : b₁' ≫ q k₁ i₁' = g ≫ a₁)
        (hb₂ : b₂ ≫ q k₂ i₂ = g ≫ a₂) (hb₂' : b₂' ≫ q k₂ i₂' = g ≫ a₂),
        mor r a₁ a₂ ha₁ ha₂ g b₁ b₂ hb₁ hb₂ = mor r a₁ a₂ ha₁ ha₂ g b₁' b₂' hb₁' hb₂' := by
      intro W r k₁ k₂ a₁ a₂ ha₁ ha₂ Z g i₁ i₁' i₂ i₂' b₁ b₁' b₂ b₂' hb₁ hb₁' hb₂ hb₂'
      dsimp only [mor]
      congr 1
      have h1 : (isoAt (g ≫ a₁) b₁ hb₁).hom ≫
          D.hom (i₁ := ⟨k₁, i₁⟩) (i₂ := ⟨k₁, i₁'⟩) (g ≫ r) b₁ b₁'
            (by rw [← Category.assoc, hb₁, Category.assoc, ha₁])
            (by rw [← Category.assoc, hb₁', Category.assoc, ha₁]) =
          (isoAt (g ≫ a₁) b₁' hb₁').hom := by
        simpa [Category.assoc, ha₁] using hisoAt_change (g ≫ a₁) b₁ b₁' hb₁ hb₁'
      have h2 : D.hom (i₁ := ⟨k₂, i₂'⟩) (i₂ := ⟨k₂, i₂⟩) (g ≫ r) b₂' b₂
          (by rw [← Category.assoc, hb₂', Category.assoc, ha₂])
          (by rw [← Category.assoc, hb₂, Category.assoc, ha₂]) ≫ (isoAt (g ≫ a₂) b₂ hb₂).inv =
          (isoAt (g ≫ a₂) b₂' hb₂').inv := by
        simpa [Category.assoc, ha₂] using hisoAt_inv_change (g ≫ a₂) b₂' b₂ hb₂' hb₂
      rw [← D.hom_comp (i₁ := ⟨k₁, i₁⟩) (i₂ := ⟨k₁, i₁'⟩) (i₃ := ⟨k₂, i₂⟩) (g ≫ r) b₁ b₁' b₂
          (by rw [← Category.assoc, hb₁, Category.assoc, ha₁])
          (by rw [← Category.assoc, hb₁', Category.assoc, ha₁])
          (by rw [← Category.assoc, hb₂, Category.assoc, ha₂]),
        ← D.hom_comp (i₁ := ⟨k₁, i₁'⟩) (i₂ := ⟨k₂, i₂'⟩) (i₃ := ⟨k₂, i₂⟩) (g ≫ r) b₁' b₂' b₂
          (by rw [← Category.assoc, hb₁', Category.assoc, ha₁])
          (by rw [← Category.assoc, hb₂', Category.assoc, ha₂])
          (by rw [← Category.assoc, hb₂, Category.assoc, ha₂])]
      simp only [← Category.assoc]
      rw [h1]
      simp only [Category.assoc]
      rw [reassoc_of% h2]
    have hmor_precomp : ∀ {W : C} (r : W ⟶ T) {k₁ k₂ : κ} (a₁ : W ⟶ U k₁) (a₂ : W ⟶ U k₂)
        (ha₁ : a₁ ≫ p k₁ = r) (ha₂ : a₂ ≫ p k₂ = r) {Z Z' : C} (g : Z ⟶ W) (h : Z' ⟶ Z)
        (hg : Z' ⟶ W) (hhg : h ≫ g = hg)
        {i₁ : ι k₁} {i₂ : ι k₂} (b₁ : Z ⟶ V k₁ i₁) (b₂ : Z ⟶ V k₂ i₂)
        (hb₁ : b₁ ≫ q k₁ i₁ = g ≫ a₁) (hb₂ : b₂ ≫ q k₂ i₂ = g ≫ a₂),
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (mor r a₁ a₂ ha₁ ha₂ g b₁ b₂ hb₁ hb₂)
          h hg hg hhg hhg =
        mor r a₁ a₂ ha₁ ha₂ hg (h ≫ b₁) (h ≫ b₂)
          (by rw [Category.assoc, hb₁, reassoc_of% hhg])
          (by rw [Category.assoc, hb₂, reassoc_of% hhg]) := by
      intro W r k₁ k₂ a₁ a₂ ha₁ ha₂ Z Z' g h hg hhg i₁ i₂ b₁ b₂ hb₁ hb₂
      subst hhg
      dsimp only [mor, Pseudofunctor.LocallyDiscreteOpToCat.pullHom, Over.mk_hom]
      simp only [Functor.map_comp, Category.assoc]
      rw [← F.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom_app_assoc a₁.op.toLoc g.op.toLoc h.op.toLoc
          (g ≫ a₁).op.toLoc (h ≫ g).op.toLoc ((h ≫ g) ≫ a₁).op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Category.assoc]),
        ← F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app a₂.op.toLoc g.op.toLoc h.op.toLoc
          (g ≫ a₂).op.toLoc (h ≫ g).op.toLoc ((h ≫ g) ≫ a₂).op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Category.assoc])]
      have hpull1 := hisoAt_pullHom h (g ≫ a₁) ((h ≫ g) ≫ a₁) (by simp) b₁ (h ≫ b₁) hb₁ rfl
        (by rw [Category.assoc, hb₁, Category.assoc])
      have hpullD := D.pullHom_hom (i₁ := ⟨k₁, i₁⟩) (i₂ := ⟨k₂, i₂⟩) h (g ≫ r) ((h ≫ g) ≫ r)
        (by simp) b₁ b₂
        (by rw [← Category.assoc, hb₁, Category.assoc, ha₁])
        (by rw [← Category.assoc, hb₂, Category.assoc, ha₂])
        (h ≫ b₁) (h ≫ b₂) rfl rfl
      have hpull2 := hisoAt_inv_pullHom h (g ≫ a₂) ((h ≫ g) ≫ a₂) (by simp) b₂ (h ≫ b₂) hb₂ rfl
        (by rw [Category.assoc, hb₂, Category.assoc])
      dsimp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom] at hpull1 hpullD hpull2
      simp only [Category.assoc] at hpull1 hpullD hpull2 ⊢
      rw [← hpull1, ← hpullD, ← hpull2]
      simp [Cat.Hom.inv_hom_id_toNatTrans_app_assoc, Category.assoc]
    -- Construct the glued transition morphism DM.hom using F.IsPrestack J.
    let commonSieve : ∀ {W : C} {k₁ k₂ : κ} (a₁ : W ⟶ U k₁) (a₂ : W ⟶ U k₂),
        Sieve (Over.mk (𝟙 W)) := fun {W k₁ k₂} a₁ a₂ ↦
      (Sieve.overEquiv (Over.mk (𝟙 W))).symm
        (Sieve.pullback a₁ (Sieve.ofArrows (V k₁) (q k₁)) ⊓
          Sieve.pullback a₂ (Sieve.ofArrows (V k₂) (q k₂)))
    have hcommonSieve_mem : ∀ {W : C} {k₁ k₂ : κ} (a₁ : W ⟶ U k₁) (a₂ : W ⟶ U k₂),
        commonSieve a₁ a₂ ∈ J.over W (Over.mk (𝟙 W)) := fun {W k₁ k₂} a₁ a₂ ↦ by
      rw [GrothendieckTopology.mem_over_iff, OrderIso.apply_symm_apply]
      exact J.intersection_covering
        (J.pullback_stable a₁ (hq_mem k₁)) (J.pullback_stable a₂ (hq_mem k₂))
    have hpresheaf_eval : ∀ {W : C} {X Y : F.obj (.mk (op W))} (φ : X ⟶ Y)
        {Z : Over W} (f : Z ⟶ Over.mk (𝟙 W)),
        (F.presheafHom X Y).map f.op (F.presheafHomObjHomEquiv φ) =
          (F.map Z.hom.op.toLoc).toFunctor.map φ := by
      intro W X Y φ Z f
      obtain ⟨Z, g, rfl⟩ := Z.mk_surjective
      obtain rfl : f = Over.homMk g (by simp) := by ext; simpa using Over.w f
      change Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F.presheafHomObjHomEquiv φ) g g g (Category.comp_id g) (Category.comp_id g) = _
      simp [Pseudofunctor.presheafHomObjHomEquiv, Pseudofunctor.LocallyDiscreteOpToCat.pullHom,
        Pseudofunctor.mapComp'_id_comp_hom_app, Pseudofunctor.mapComp'_id_comp_inv_app,
        ← Functor.map_comp]
    have hDM_hom_ex : ∃ (DM_hom : ∀ {W : C} (r : W ⟶ T) {k₁ k₂ : κ} (a₁ : W ⟶ U k₁)
        (a₂ : W ⟶ U k₂) (_ : a₁ ≫ p k₁ = r) (_ : a₂ ≫ p k₂ = r),
        (F.map a₁.op.toLoc).toFunctor.obj (Mk k₁) ⟶
          (F.map a₂.op.toLoc).toFunctor.obj (Mk k₂)),
        ∀ {W : C} (r : W ⟶ T) {k₁ k₂ : κ} (a₁ : W ⟶ U k₁) (a₂ : W ⟶ U k₂)
          (ha₁ : a₁ ≫ p k₁ = r) (ha₂ : a₂ ≫ p k₂ = r) {Z : C} (g : Z ⟶ W)
          {i₁ : ι k₁} {i₂ : ι k₂} (b₁ : Z ⟶ V k₁ i₁) (b₂ : Z ⟶ V k₂ i₂)
          (hb₁ : b₁ ≫ q k₁ i₁ = g ≫ a₁) (hb₂ : b₂ ≫ q k₂ i₂ = g ≫ a₂),
          (F.map g.op.toLoc).toFunctor.map (DM_hom r a₁ a₂ ha₁ ha₂) =
            mor r a₁ a₂ ha₁ ha₂ g b₁ b₂ hb₁ hb₂ := by
      let fam : ∀ {W : C} (r : W ⟶ T) {k₁ k₂ : κ} (a₁ : W ⟶ U k₁) (a₂ : W ⟶ U k₂)
          (_ : a₁ ≫ p k₁ = r) (_ : a₂ ≫ p k₂ = r),
          Presieve.FamilyOfElements
            (F.presheafHom ((F.map a₁.op.toLoc).toFunctor.obj (Mk k₁))
              ((F.map a₂.op.toLoc).toFunctor.obj (Mk k₂)))
            (commonSieve a₁ a₂).arrows :=
        fun {W} r {k₁ k₂} a₁ a₂ ha₁ ha₂ Z g hg ↦
          have hg' : (Sieve.pullback a₁ (Sieve.ofArrows (V k₁) (q k₁)) ⊓
              Sieve.pullback a₂ (Sieve.ofArrows (V k₂) (q k₂))) Z.hom := by
            have h1 : g.left = Z.hom := by simpa using Over.w g
            rw [← h1]
            exact hg
          have h1 : ∃ (i₁ : ι k₁) (b₁ : Z.left ⟶ V k₁ i₁), b₁ ≫ q k₁ i₁ = Z.hom ≫ a₁ := by
            rcases hg'.1 with ⟨_, b₁, _, ⟨i₁⟩, hb₁⟩; exact ⟨i₁, b₁, hb₁⟩
          have h2 : ∃ (i₂ : ι k₂) (b₂ : Z.left ⟶ V k₂ i₂), b₂ ≫ q k₂ i₂ = Z.hom ≫ a₂ := by
            rcases hg'.2 with ⟨_, b₂, _, ⟨i₂⟩, hb₂⟩; exact ⟨i₂, b₂, hb₂⟩
          mor r a₁ a₂ ha₁ ha₂ Z.hom h1.choose_spec.choose h2.choose_spec.choose
            h1.choose_spec.choose_spec h2.choose_spec.choose_spec
      have hcompat : ∀ {W : C} (r : W ⟶ T) {k₁ k₂ : κ} (a₁ : W ⟶ U k₁) (a₂ : W ⟶ U k₂)
          (ha₁ : a₁ ≫ p k₁ = r) (ha₂ : a₂ ≫ p k₂ = r), (fam r a₁ a₂ ha₁ ha₂).Compatible := by
        intro W r k₁ k₂ a₁ a₂ ha₁ ha₂ Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ fac
        have hZ1 : g₁.left ≫ Y₁.hom = Z.hom := by simp [Over.w g₁]
        have hZ2 : g₂.left ≫ Y₂.hom = Z.hom := by simp [Over.w g₂]
        dsimp [fam]
        rw [hmor_precomp r a₁ a₂ ha₁ ha₂ Y₁.hom g₁.left Z.hom hZ1,
          hmor_precomp r a₁ a₂ ha₁ ha₂ Y₂.hom g₂.left Z.hom hZ2]
        exact hmor_unique r a₁ a₂ ha₁ ha₂ Z.hom _ _ _ _ _ _ _ _
      let DM_hom₀ : ∀ {W : C} (r : W ⟶ T) {k₁ k₂ : κ} (a₁ : W ⟶ U k₁) (a₂ : W ⟶ U k₂)
          (_ : a₁ ≫ p k₁ = r) (_ : a₂ ≫ p k₂ = r),
          (F.map a₁.op.toLoc).toFunctor.obj (Mk k₁) ⟶
            (F.map a₂.op.toLoc).toFunctor.obj (Mk k₂) :=
        fun {W} r {k₁ k₂} a₁ a₂ ha₁ ha₂ ↦
          F.presheafHomObjHomEquiv.symm
            ((((isSheaf_iff_isSheaf_of_type _ _).mp
              (Pseudofunctor.IsPrestack.isSheaf J _ _)).isSheafFor
                (commonSieve a₁ a₂).arrows (by simpa using hcommonSieve_mem a₁ a₂)).amalgamate
              (fam r a₁ a₂ ha₁ ha₂) (hcompat r a₁ a₂ ha₁ ha₂))
      refine ⟨@DM_hom₀, fun {W} r {k₁ k₂} a₁ a₂ ha₁ ha₂ {Z} g {i₁ i₂} b₁ b₂ hb₁ hb₂ ↦ ?_⟩
      let fg : Over.mk g ⟶ Over.mk (𝟙 W) := Over.homMk g (by simp)
      have hmem : commonSieve a₁ a₂ fg := by
        refine ⟨⟨V k₁ i₁, b₁, q k₁ i₁, ⟨i₁⟩, hb₁⟩, ⟨V k₂ i₂, b₂, q k₂ i₂, ⟨i₂⟩, hb₂⟩⟩
      have hspec := Presieve.IsSheafFor.isAmalgamation
        (((isSheaf_iff_isSheaf_of_type _ _).mp
          (Pseudofunctor.IsPrestack.isSheaf J
            ((F.map a₁.op.toLoc).toFunctor.obj (Mk k₁))
            ((F.map a₂.op.toLoc).toFunctor.obj (Mk k₂)))).isSheafFor
          (commonSieve a₁ a₂).arrows (by simpa using hcommonSieve_mem a₁ a₂))
        (hcompat r a₁ a₂ ha₁ ha₂) fg hmem
      have hfam_eq : fam r a₁ a₂ ha₁ ha₂ fg hmem =
          mor r a₁ a₂ ha₁ ha₂ g b₁ b₂ hb₁ hb₂ :=
        hmor_unique r a₁ a₂ ha₁ ha₂ g _ b₁ _ b₂ _ hb₁ _ hb₂
      rw [hfam_eq] at hspec
      have hev := hpresheaf_eval (DM_hom₀ r a₁ a₂ ha₁ ha₂) fg
      dsimp only [Over.mk_hom] at hev
      rw [← hev]
      dsimp only [DM_hom₀]
      rw [Equiv.apply_symm_apply]
      exact hspec
    obtain ⟨DM_hom, hmap_DM_hom⟩ := hDM_hom_ex
    -- Assemble DM : F.DescentData p.
    let DM : F.DescentData p :=
      { obj := Mk
        hom W r k₁ k₂ a₁ a₂ ha₁ ha₂ := DM_hom r a₁ a₂ ha₁ ha₂
        pullHom_hom W' W g r r' hr k₁ k₂ a₁ a₂ ha₁ ha₂ ga₁ ga₂ hga₁ hga₂ := by
          refine F.presheafHomObjHomEquiv.injective ?_
          refine (((isSheaf_iff_isSheaf_of_type _ _).mp
            (Pseudofunctor.IsPrestack.isSheaf J
              ((F.map ga₁.op.toLoc).toFunctor.obj (Mk k₁))
              ((F.map ga₂.op.toLoc).toFunctor.obj (Mk k₂)))).isSeparated _
            (hcommonSieve_mem ga₁ ga₂)).ext ?_
          rintro Z f ⟨⟨_, b₁, _, ⟨i₁⟩, hb₁⟩, ⟨_, b₂, _, ⟨i₂⟩, hb₂⟩⟩
          have hf : f.left = Z.hom := by simpa using Over.w f
          rw [hpresheaf_eval, hpresheaf_eval,
            hmap_DM_hom r' ga₁ ga₂ _ _ Z.hom b₁ b₂
              (by simpa [hf] using hb₁) (by simpa [hf] using hb₂)]
          have hmain : ∀ (c₁ : Z.left ⟶ U k₁) (c₂ : Z.left ⟶ U k₂) (cr : Z.left ⟶ T)
              (hc₁ : (Z.hom ≫ g) ≫ a₁ = c₁) (hc₂ : (Z.hom ≫ g) ≫ a₂ = c₂)
              (hcr : (Z.hom ≫ g) ≫ r = cr)
              (hb₁' : b₁ ≫ q k₁ i₁ = c₁) (hb₂' : b₂ ≫ q k₂ i₂ = c₂),
              (F.map Z.hom.op.toLoc).toFunctor.map
                (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (DM_hom r a₁ a₂ ha₁ ha₂)
                  g ga₁ ga₂ hga₁ hga₂) =
              (F.mapComp' ga₁.op.toLoc Z.hom.op.toLoc c₁.op.toLoc
                (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← hga₁, ← Category.assoc, hc₁])).inv.toNatTrans.app (Mk k₁) ≫
              (isoAt c₁ b₁ hb₁').hom ≫
              D.hom (i₁ := ⟨k₁, i₁⟩) (i₂ := ⟨k₂, i₂⟩) cr b₁ b₂
                (by rw [← Category.assoc, hb₁', ← hc₁, Category.assoc, ha₁, hcr])
                (by rw [← Category.assoc, hb₂', ← hc₂, Category.assoc, ha₂, hcr]) ≫
              (isoAt c₂ b₂ hb₂').inv ≫
              (F.mapComp' ga₂.op.toLoc Z.hom.op.toLoc c₂.op.toLoc
                (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← hga₂, ← Category.assoc, hc₂])).hom.toNatTrans.app (Mk k₂) := by
            rintro _ _ _ rfl rfl rfl hb₁' hb₂'
            dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
            rw [Functor.map_comp, Functor.map_comp,
              ← F.mapComp'_naturality_1 g.op.toLoc Z.hom.op.toLoc (Z.hom ≫ g).op.toLoc
                (by rw [← Quiver.Hom.comp_toLoc, ← op_comp]) (DM_hom r a₁ a₂ ha₁ ha₂),
              hmap_DM_hom r a₁ a₂ ha₁ ha₂ (Z.hom ≫ g) b₁ b₂ hb₁' hb₂']
            dsimp only [mor]
            simp only [Category.assoc]
            rw [← F.mapComp'₀₂₃_inv_app_assoc a₁.op.toLoc g.op.toLoc Z.hom.op.toLoc
                ga₁.op.toLoc (Z.hom ≫ g).op.toLoc ((Z.hom ≫ g) ≫ a₁).op.toLoc
                (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hga₁])
                (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])
                (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← hga₁, Category.assoc]),
              ← F.mapComp'₀₂₃_hom_app a₂.op.toLoc g.op.toLoc Z.hom.op.toLoc
                ga₂.op.toLoc (Z.hom ≫ g).op.toLoc ((Z.hom ≫ g) ≫ a₂).op.toLoc
                (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hga₂])
                (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])
                (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← hga₂, Category.assoc])]
          exact hmain (Z.hom ≫ ga₁) (Z.hom ≫ ga₂) (Z.hom ≫ r')
            (by rw [Category.assoc, hga₁]) (by rw [Category.assoc, hga₂])
            (by rw [Category.assoc, hr]) (by simpa [hf] using hb₁) (by simpa [hf] using hb₂)
        hom_self W r k a ha := by
          refine F.presheafHomObjHomEquiv.injective ?_
          refine (((isSheaf_iff_isSheaf_of_type _ _).mp
            (Pseudofunctor.IsPrestack.isSheaf J
              ((F.map a.op.toLoc).toFunctor.obj (Mk k))
              ((F.map a.op.toLoc).toFunctor.obj (Mk k)))).isSeparated _
            (hcommonSieve_mem a a)).ext ?_
          rintro Z f ⟨⟨_, b, _, ⟨i⟩, hb⟩, _⟩
          have hf : f.left = Z.hom := by simpa using Over.w f
          have hb' : b ≫ q k i = Z.hom ≫ a := by simpa [hf] using hb
          rw [hpresheaf_eval, hpresheaf_eval, CategoryTheory.Functor.map_id,
            hmap_DM_hom r a a ha ha Z.hom b b hb' hb']
          dsimp [mor]
          rw [D.hom_self (i := ⟨k, i⟩) (Z.hom ≫ r) b (by rw [← Category.assoc, hb', Category.assoc, ha])]
          simp
        hom_comp W r k₁ k₂ k₃ a₁ a₂ a₃ ha₁ ha₂ ha₃ := by
          refine F.presheafHomObjHomEquiv.injective ?_
          have hmem3 : (Sieve.overEquiv (Over.mk (𝟙 W))).symm
              (Sieve.pullback a₁ (Sieve.ofArrows (V k₁) (q k₁)) ⊓
                Sieve.pullback a₂ (Sieve.ofArrows (V k₂) (q k₂)) ⊓
                Sieve.pullback a₃ (Sieve.ofArrows (V k₃) (q k₃))) ∈
              J.over W (Over.mk (𝟙 W)) := by
            rw [GrothendieckTopology.mem_over_iff, OrderIso.apply_symm_apply]
            exact J.intersection_covering
              (J.intersection_covering (J.pullback_stable a₁ (hq_mem k₁))
                (J.pullback_stable a₂ (hq_mem k₂)))
              (J.pullback_stable a₃ (hq_mem k₃))
          refine (((isSheaf_iff_isSheaf_of_type _ _).mp
            (Pseudofunctor.IsPrestack.isSheaf J
              ((F.map a₁.op.toLoc).toFunctor.obj (Mk k₁))
              ((F.map a₃.op.toLoc).toFunctor.obj (Mk k₃)))).isSeparated _ hmem3).ext ?_
          rintro Z f ⟨⟨⟨_, b₁, _, ⟨i₁⟩, hb₁⟩, ⟨_, b₂, _, ⟨i₂⟩, hb₂⟩⟩, ⟨_, b₃, _, ⟨i₃⟩, hb₃⟩⟩
          have hf : f.left = Z.hom := by simpa using Over.w f
          rw [hpresheaf_eval, hpresheaf_eval, Functor.map_comp,
            hmap_DM_hom r a₁ a₂ ha₁ ha₂ Z.hom b₁ b₂
              (by simpa [hf] using hb₁) (by simpa [hf] using hb₂),
            hmap_DM_hom r a₂ a₃ ha₂ ha₃ Z.hom b₂ b₃
              (by simpa [hf] using hb₂) (by simpa [hf] using hb₃),
            hmap_DM_hom r a₁ a₃ ha₁ ha₃ Z.hom b₁ b₃
              (by simpa [hf] using hb₁) (by simpa [hf] using hb₃)]
          dsimp [mor]
          simp [Cat.Hom.hom_inv_id_toNatTrans_app_assoc, Category.assoc] }
    -- Descend DM along p.
    have hp_eq : (F.toDescentData p).IsEquivalence :=
      (F.isStackFor_ofArrows_iff p).mp hp_stack
    let M : F.obj (.mk (op T)) := (F.toDescentData p).objPreimage DM
    let e : (F.toDescentData p).obj M ≅ DM := (F.toDescentData p).objObjPreimageIso DM
    refine ⟨M, ⟨Pseudofunctor.DescentData.isoMk (fun ki ↦ ?_) ?_⟩⟩
    · exact (Cat.Hom.toNatIso (F.mapComp' (p ki.1).op.toLoc (q ki.1 ki.2).op.toLoc
          (pq ki).op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp]))).app M ≪≫
        (F.map (q ki.1 ki.2).op.toLoc).toFunctor.mapIso
          { hom := e.hom.hom ki.1
            inv := e.inv.hom ki.1
            hom_inv_id := congrArg (fun φ ↦ φ.hom ki.1) e.hom_inv_id
            inv_hom_id := congrArg (fun φ ↦ φ.hom ki.1) e.inv_hom_id } ≪≫
        { hom := (ek ki.1).hom.hom ki.2
          inv := (ek ki.1).inv.hom ki.2
          hom_inv_id := congrArg (fun φ ↦ φ.hom ki.2) (ek ki.1).hom_inv_id
          inv_hom_id := congrArg (fun φ ↦ φ.hom ki.2) (ek ki.1).inv_hom_id }
    · intro W r ki₁ ki₂ f₁ f₂ hf₁ hf₂
      rcases ki₁ with ⟨k₁, i₁⟩
      rcases ki₂ with ⟨k₂, i₂⟩
      let a₁ : W ⟶ U k₁ := f₁ ≫ q k₁ i₁
      let a₂ : W ⟶ U k₂ := f₂ ≫ q k₂ i₂
      have ha₁ : a₁ ≫ p k₁ = r := by simpa [a₁, pq, Category.assoc] using hf₁
      have ha₂ : a₂ ≫ p k₂ = r := by simpa [a₂, pq, Category.assoc] using hf₂
      have he_comm := e.hom.comm r a₁ a₂ ha₁ ha₂
      have hDM_eq : DM.hom r a₁ a₂ ha₁ ha₂ =
          (isoAt a₁ f₁ rfl).hom ≫ D.hom (i₁ := ⟨k₁, i₁⟩) (i₂ := ⟨k₂, i₂⟩) r f₁ f₂ hf₁ hf₂ ≫
            (isoAt a₂ f₂ rfl).inv := by
        have h1 := hmap_DM_hom r a₁ a₂ ha₁ ha₂ (𝟙 W) f₁ f₂ (by simp [a₁]) (by simp [a₂])
        have hpull1 := hisoAt_pullHom (𝟙 W) a₁ (𝟙 W ≫ a₁) rfl f₁ f₁ rfl (Category.id_comp f₁)
          (by simp [a₁])
        have hpull2 := hisoAt_inv_pullHom (𝟙 W) a₂ (𝟙 W ≫ a₂) rfl f₂ f₂ rfl (Category.id_comp f₂)
          (by simp [a₂])
        have hpullD := D.pullHom_hom (i₁ := ⟨k₁, i₁⟩) (i₂ := ⟨k₂, i₂⟩) (𝟙 W) r (𝟙 W ≫ r) rfl
          f₁ f₂ hf₁ hf₂ f₁ f₂ (Category.id_comp f₁) (Category.id_comp f₂)
        dsimp [DM, mor] at h1 ⊢
        rw [← hpull1, ← hpull2, ← hpullD] at h1
        dsimp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom] at h1
        simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc] at h1
        have hid := congrArg (fun x ↦
          (F.mapId (.mk (op W))).inv.toNatTrans.app _ ≫ x ≫
          (F.mapId (.mk (op W))).hom.toNatTrans.app _) h1
        simpa [Category.assoc] using hid
      have hDM_mul : DM.hom r a₁ a₂ ha₁ ha₂ ≫
          (F.mapComp' (q k₂ i₂).op.toLoc f₂.op.toLoc a₂.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app (Mk k₂) ≫
          (F.map f₂.op.toLoc).toFunctor.map ((ek k₂).hom.hom i₂) =
          (F.mapComp' (q k₁ i₁).op.toLoc f₁.op.toLoc a₁.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app (Mk k₁) ≫
          (F.map f₁.op.toLoc).toFunctor.map ((ek k₁).hom.hom i₁) ≫
          D.hom (i₁ := ⟨k₁, i₁⟩) (i₂ := ⟨k₂, i₂⟩) r f₁ f₂ hf₁ hf₂ := by
        have h0 : DM.hom r a₁ a₂ ha₁ ha₂ ≫ (isoAt a₂ f₂ rfl).hom =
            (isoAt a₁ f₁ rfl).hom ≫ D.hom (i₁ := ⟨k₁, i₁⟩) (i₂ := ⟨k₂, i₂⟩) r f₁ f₂ hf₁ hf₂ := by
          rw [hDM_eq]
          simp [Category.assoc]
        simpa only [hisoAt_hom, Category.assoc] using h0
      dsimp only [Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj] at he_comm ⊢
      have hcomp1 : (F.map f₁.op.toLoc).toFunctor.map
          ((F.mapComp' (p k₁).op.toLoc (q k₁ i₁).op.toLoc (pq ⟨k₁, i₁⟩).op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app M) ≫
          (F.map f₁.op.toLoc).toFunctor.map
            ((F.map (q k₁ i₁).op.toLoc).toFunctor.map (e.hom.hom k₁)) =
          (F.mapComp' (pq ⟨k₁, i₁⟩).op.toLoc f₁.op.toLoc r.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).inv.toNatTrans.app M ≫
          (F.mapComp' (p k₁).op.toLoc a₁.op.toLoc r.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ha₁])).hom.toNatTrans.app M ≫
          (F.map a₁.op.toLoc).toFunctor.map (e.hom.hom k₁) ≫
          (F.mapComp' (q k₁ i₁).op.toLoc f₁.op.toLoc a₁.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app (Mk k₁) := by
        have hnat1 := F.mapComp'_naturality_1 (q k₁ i₁).op.toLoc f₁.op.toLoc a₁.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp]) (e.hom.hom k₁)
        dsimp [DM, Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj] at hnat1
        rw [← hnat1,
          ← F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app_assoc (p k₁).op.toLoc (q k₁ i₁).op.toLoc
            f₁.op.toLoc (pq ⟨k₁, i₁⟩).op.toLoc a₁.op.toLoc r.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])]
      have hcomp2 : (F.map f₂.op.toLoc).toFunctor.map
          ((F.mapComp' (p k₂).op.toLoc (q k₂ i₂).op.toLoc (pq ⟨k₂, i₂⟩).op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app M) ≫
          (F.map f₂.op.toLoc).toFunctor.map
            ((F.map (q k₂ i₂).op.toLoc).toFunctor.map (e.hom.hom k₂)) =
          (F.mapComp' (pq ⟨k₂, i₂⟩).op.toLoc f₂.op.toLoc r.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₂])).inv.toNatTrans.app M ≫
          (F.mapComp' (p k₂).op.toLoc a₂.op.toLoc r.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ha₂])).hom.toNatTrans.app M ≫
          (F.map a₂.op.toLoc).toFunctor.map (e.hom.hom k₂) ≫
          (F.mapComp' (q k₂ i₂).op.toLoc f₂.op.toLoc a₂.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app (Mk k₂) := by
        have hnat2 := F.mapComp'_naturality_1 (q k₂ i₂).op.toLoc f₂.op.toLoc a₂.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp]) (e.hom.hom k₂)
        dsimp [DM, Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj] at hnat2
        rw [← hnat2,
          ← F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app_assoc (p k₂).op.toLoc (q k₂ i₂).op.toLoc
            f₂.op.toLoc (pq ⟨k₂, i₂⟩).op.toLoc a₂.op.toLoc r.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₂])]
      dsimp only [Iso.trans_hom, Iso.app, Functor.mapIso_hom, Cat.Hom.toNatIso]
      simp only [Functor.map_comp, Category.assoc]
      rw [← Category.assoc ((F.map f₁.op.toLoc).toFunctor.map _), hcomp1]
      rw [← Category.assoc ((F.map f₂.op.toLoc).toFunctor.map _), hcomp2]
      simp only [Category.assoc]
      rw [← hDM_mul, reassoc_of% he_comm]
      simp [Cat.Hom.hom_inv_id_toNatTrans_app_assoc]⟩
  exact { }

/-- A pseudofunctor `F` on `Sch/S` is a stack for the `P`-qc topology induced on `Over S`
whenever it is a prestack for that topology, a stack for the Zariski topology on `Over S`, and
satisfies effective descent for single surjective quasi-compact `P`-morphisms in `Over S`. -/
@[blueprint "def.stack_layer.is_stack_prop_qc_over"]
theorem isStack_propQCTopology_over
    {S : Scheme.{u}} {P : MorphismProperty Scheme.{u}}
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] [IsZariskiLocalAtSource P]
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w})
    [F.IsPrestack ((Scheme.propQCTopology P).over S)]
    [F.IsStack (Scheme.zariskiTopology.over S)]
    (hsingle : ∀ {T T' : Over S} (p : T' ⟶ T)
      (_ : P p.left) [Surjective p.left] [QuasiCompact p.left],
      F.IsStackFor (Presieve.singleton p)) :
    F.IsStack ((Scheme.propQCTopology P).over S) := by
  let J : GrothendieckTopology (Over S) := (Scheme.propQCTopology P).over S
  have hzar_le : Scheme.zariskiTopology.over S ≤ J := by
    intro T R hR
    rw [GrothendieckTopology.mem_over_iff] at hR ⊢
    exact Scheme.zariskiTopology_le_propQCTopology _ hR
  -- Helper: membership of `Sieve.ofArrows` in `K.over S` via the underlying morphisms in `Scheme`.
  have hmem_over_ofArrows : ∀ {K : GrothendieckTopology Scheme.{u}} {T : Over S}
      {ι : Type u} {X : ι → Over S} (f : ∀ i, X i ⟶ T),
      Sieve.ofArrows (fun i ↦ (X i).left) (fun i ↦ (f i).left) ∈ K T.left →
      Sieve.ofArrows X f ∈ K.over S T := by
    intro K T ι X f hf
    rw [GrothendieckTopology.mem_over_iff]
    convert hf using 1
    ext Y g
    constructor
    · rintro ⟨Z, h, k, ⟨W, a, _, ⟨i⟩, rfl⟩, rfl⟩
      exact ⟨(X i).left, k ≫ a.left, (f i).left, ⟨i⟩, by simp⟩
    · rintro ⟨_, h, _, ⟨i⟩, rfl⟩
      exact ⟨X i, f i, h, Sieve.ofArrows_mk X f i, rfl⟩
  -- Helper: transitivity of covering `Sieve.ofArrows` in `J`.
  have hmem_bind : ∀ {T : Over S} {κ : Type u} {U : κ → Over S} (p : ∀ k, U k ⟶ T)
      (_ : Sieve.ofArrows U p ∈ J T)
      {ι : κ → Type u} {V : ∀ k, ι k → Over S} (q : ∀ k, ∀ i, V k i ⟶ U k)
      (_ : ∀ k, Sieve.ofArrows (V k) (q k) ∈ J (U k)),
      Sieve.ofArrows (fun ki : Σ k, ι k ↦ V ki.1 ki.2)
        (fun ki ↦ q ki.1 ki.2 ≫ p ki.1) ∈ J T := by
    intro T κ U p hp ι V q hq
    refine J.transitive hp _ fun Y g hg ↦ ?_
    rcases hg with ⟨_, a, _, ⟨k⟩, rfl⟩
    refine J.superset_covering ?_ (J.pullback_stable a (hq k))
    rintro Z h ⟨_, b, _, ⟨i⟩, hb⟩
    exact ⟨V k i, b, q k i ≫ p k, Presieve.ofArrows.mk (⟨k, i⟩ : Σ k, ι k),
      by rw [← Category.assoc, hb, Category.assoc]⟩
  -- Step 0: Composition of effective descent for a J-prestack F.
  have hbind := @isStackFor_bind _ _ J F _
  -- Step 1: Reduction to coverings in the comap precoverage.
  change F.IsStack J
  rw [show J = ((Scheme.propQCPrecoverage P).comap (Over.forget S)).toGrothendieck from
    over_toGrothendieck_eq_toGrothendieck_comap_forget (Scheme.propQCPrecoverage P) S]
  refine Pseudofunctor.IsStack.of_precoverage fun T R hR ↦ ?_
  -- Step 2: Unpack R into a quasi-compact P-cover of T.left and shrink to universe u.
  rw [Precoverage.mem_comap_iff,
    Scheme.mem_propQCPrecoverage_iff_exists_quasiCompactCover] at hR
  obtain ⟨𝒰₀, h𝒰₀qc, hR_eq⟩ := hR
  have : QuasiCompactCover 𝒰₀.toPreZeroHypercover := h𝒰₀qc
  let 𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) T.left := 𝒰₀.qculift
  have h𝒰_mem : ∀ i : 𝒰.I₀, 𝒰₀.presieve₀ (𝒰.f i) := by
    rintro (x | y)
    · exact Presieve.ofArrows.mk _
    · exact Presieve.ofArrows.mk _
  -- Step 3: Localize on T via T.left.affineCover.
  let 𝒜 := T.left.affineCover
  let U : 𝒜.I₀ → Over S := fun k ↦ Over.mk (𝒜.f k ≫ T.hom)
  let u : ∀ k, U k ⟶ T := fun k ↦ Over.homMk (𝒜.f k) rfl
  have hu_zar : Sieve.ofArrows U u ∈ Scheme.zariskiTopology.over S T :=
    hmem_over_ofArrows u (Scheme.Cover.mem_grothendieckTopology 𝒜)
  have hu_mem : Sieve.ofArrows U u ∈ J T := hzar_le _ hu_zar
  have hu_stack : F.IsStackFor (Presieve.ofArrows U u) :=
    F.isStackFor _ (by simpa using hu_zar)
  -- Step 4: Over each affine chart U k, refine the pullback of 𝒰 to a finite affine P-cover 𝒱 k.
  have h𝒰qc : QuasiCompactCover 𝒰.toPreZeroHypercover :=
    inferInstanceAs (QuasiCompactCover 𝒰₀.qculift.toPreZeroHypercover)
  have hex : ∀ k : 𝒜.I₀, ∃ (𝒱 : Scheme.AffineCover.{u} P (𝒜.X k))
      (_ : 𝒱.cover ⟶ 𝒰.pullback₂ (𝒜.f k)), Finite 𝒱.I₀ := fun k ↦ by
    have : QuasiCompactCover (𝒰.pullback₂ (𝒜.f k)).toPreZeroHypercover :=
      inferInstanceAs (QuasiCompactCover (𝒰.toPreZeroHypercover.pullback₂ (𝒜.f k)))
    obtain ⟨𝒱, ref, hfin, _⟩ := QuasiCompactCover.exists_hom.{u} (𝒰.pullback₂ (𝒜.f k))
    exact ⟨𝒱, ref, hfin⟩
  choose 𝒱 ref hfin using hex
  let V : ∀ k, (𝒱 k).I₀ → Over S := fun k j ↦ Over.mk ((𝒱 k).f j ≫ (U k).hom)
  let q : ∀ k, ∀ j, V k j ⟶ U k := fun k j ↦ Over.homMk ((𝒱 k).f j) rfl
  have hq_mem : ∀ k, Sieve.ofArrows (V k) (q k) ∈ J (U k) := fun k ↦ by
    have : Finite (𝒱 k).I₀ := hfin k
    exact hmem_over_ofArrows (q k) (Scheme.Cover.mem_propQCTopology (𝒱 k).cover)
  -- Step 5: Effective descent for each finite affine P-cover 𝒱 k via coproduct + hsingle + hbind.
  have hq_stack : ∀ k, F.IsStackFor (Presieve.ofArrows (V k) (q k)) := fun k ↦ by
    have : Finite (𝒱 k).I₀ := hfin k
    let Wk : Scheme.{u} := ∐ fun j : (𝒱 k).I₀ ↦ Spec ((𝒱 k).X j)
    let p_left : Wk ⟶ (U k).left := Sigma.desc (𝒱 k).f
    let Wk_over : Over S := Over.mk (p_left ≫ (U k).hom)
    let pk : Wk_over ⟶ U k := Over.homMk p_left rfl
    have hp_P : P pk.left := by
      rw [IsZariskiLocalAtSource.iff_of_openCover (P := P)
        (sigmaOpenCover (fun j : (𝒱 k).I₀ ↦ Spec ((𝒱 k).X j)))]
      intro j
      change P (Sigma.ι (fun j : (𝒱 k).I₀ ↦ Spec ((𝒱 k).X j)) j ≫ Sigma.desc (𝒱 k).f)
      rw [colimit.ι_desc]
      exact (𝒱 k).map_prop j
    have hp_surj : Surjective pk.left := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨y, hy⟩ := (𝒱 k).covers x
      refine ⟨(Sigma.ι (fun j : (𝒱 k).I₀ ↦ Spec ((𝒱 k).X j)) ((𝒱 k).idx x)).base y, ?_⟩
      rw [← Scheme.Hom.comp_apply]
      simpa [pk, p_left] using hy
    have hp_qc : QuasiCompact pk.left := by
      have : IsAffine Wk := inferInstance
      have : IsAffine (U k).left := inferInstanceAs (IsAffine (𝒜.X k))
      change QuasiCompact p_left
      infer_instance
    have hp_single : F.IsStackFor (Presieve.singleton pk) := hsingle pk hp_P
    let U1 : PUnit.{u + 1} → Over S := fun _ ↦ Wk_over
    let p1 : ∀ _ : PUnit.{u + 1}, U1 default ⟶ U k := fun _ ↦ pk
    have hp1_sieve : Sieve.generate (Presieve.ofArrows U1 p1) =
        Sieve.generate (Presieve.singleton pk) := by
      congr 1
      funext Z g
      exact propext ⟨by rintro ⟨_⟩; exact Presieve.singleton.mk,
        by rintro ⟨⟩; exact Presieve.ofArrows.mk PUnit.unit⟩
    have hp1_mem : Sieve.ofArrows U1 p1 ∈ J (U k) := by
      refine hmem_over_ofArrows p1 ?_
      have hgen := Scheme.Hom.generate_singleton_mem_propQCTopology (P := P) pk.left hp_P
      convert hgen using 2
      funext Z g
      exact propext ⟨by rintro ⟨_⟩; exact Presieve.singleton.mk,
        by rintro ⟨⟩; exact Presieve.ofArrows.mk PUnit.unit⟩
    have hp1_stack : F.IsStackFor (Presieve.ofArrows U1 p1) :=
      (F.isStackFor_iff_of_sieve_eq hp1_sieve).mpr hp_single
    let ι_over : ∀ j : (𝒱 k).I₀, V k j ⟶ Wk_over := fun j ↦
      Over.homMk (Sigma.ι (fun j : (𝒱 k).I₀ ↦ Spec ((𝒱 k).X j)) j) (by simp [Wk_over, V, p_left])
    have hι_zar : Sieve.ofArrows (V k) ι_over ∈ Scheme.zariskiTopology.over S Wk_over :=
      hmem_over_ofArrows ι_over
        (Scheme.Cover.mem_grothendieckTopology (sigmaOpenCover (fun j : (𝒱 k).I₀ ↦ Spec ((𝒱 k).X j))))
    have hι_mem : Sieve.ofArrows (V k) ι_over ∈ J Wk_over := hzar_le _ hι_zar
    have hι_stack : F.IsStackFor (Presieve.ofArrows (V k) ι_over) :=
      F.isStackFor _ (by simpa using hι_zar)
    have hcomp := hbind p1 hp1_mem hp1_stack (fun _ ↦ ι_over) (fun _ ↦ hι_mem) (fun _ ↦ hι_stack)
    refine (F.isStackFor_iff_of_sieve_eq ?_).mp hcomp
    congr 1
    funext Z g
    exact propext ⟨by
      rintro ⟨⟨_, j⟩⟩
      have heq : ι_over j ≫ pk = q k j := by ext; simp [ι_over, pk, p_left, q]
      rw [heq]
      exact Presieve.ofArrows.mk j, by
      rintro ⟨j⟩
      have heq : ι_over j ≫ pk = q k j := by ext; simp [ι_over, pk, p_left, q]
      rw [← heq]
      exact Presieve.ofArrows.mk (⟨PUnit.unit, j⟩ : Σ _ : PUnit.{u + 1}, (𝒱 k).I₀)⟩
  -- Step 6: Combine {u} and {q} via hbind, then compare sieves via IsStackFor.of_le'.
  have hcomb_stack := hbind u hu_mem hu_stack q hq_mem hq_stack
  have hcomb_mem := hmem_bind u hu_mem q hq_mem
  rw [← F.IsStackFor_generate_iff]
  refine Pseudofunctor.IsStackFor.of_le' F ((F.IsStackFor_generate_iff _).mpr hcomb_stack)
    (J := J) hcomb_mem ?_
  refine (Sieve.overEquiv T).le_iff_le.mp ?_
  have hgen_le : Sieve.generate (R.map (Over.forget S)) ≤
      Sieve.overEquiv T (Sieve.generate R) := by
    rintro Y g ⟨Z, h, f, hf, rfl⟩
    cases hf with
    | of hu => exact ⟨_, _, h, Sieve.le_generate R _ _ hu, rfl⟩
  refine le_trans ?_ hgen_le
  rintro Y g ⟨Z, fZ, hY, ⟨_, a, _, ⟨⟨k, j⟩⟩, rfl⟩, rfl⟩
  let h0 : (V k j).left ⟶ pullback (𝒰.f ((ref k).s₀ j)) (𝒜.f k) := (ref k).h₀ j
  have hfac : (h0 ≫ pullback.fst (𝒰.f ((ref k).s₀ j)) (𝒜.f k)) ≫ 𝒰.f ((ref k).s₀ j) =
      (𝒱 k).f j ≫ 𝒜.f k := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hw : h0 ≫ pullback.snd (𝒰.f ((ref k).s₀ j)) (𝒜.f k) = (𝒱 k).f j := (ref k).w₀ j
    rw [hw]
  refine ⟨𝒰.X ((ref k).s₀ j),
    hY ≫ a.left ≫ h0 ≫ pullback.fst (𝒰.f ((ref k).s₀ j)) (𝒜.f k),
    𝒰.f ((ref k).s₀ j), ?_, ?_⟩
  · rw [hR_eq]
    exact h𝒰_mem ((ref k).s₀ j)
  · simp only [Category.assoc, Over.forget_map, q, u]
    rw [← Category.assoc h0, hfac]
    rfl

end HodgeAtoms.Stack
