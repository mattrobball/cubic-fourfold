module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

/-! ### Facts about arbitrary categories -/

/-- Restriction law for an intertwiner built from a scaling isomorphism and a comparison. -/
lemma natural_gen {B B' D D' : Type*} [Category B] [Category B'] [Category D] [Category D']
    (F : B ⥤ D) (F' : B' ⥤ D') (Qf : B ⥤ B') (u : D ⥤ D') (M : D ⥤ D) (M' : D' ⥤ D')
    (SQ : B ⥤ B) (SQ' : B' ⥤ B')
    (h : ∀ y, u.obj (F.obj y) = F'.obj (Qf.obj y))
    (hj : ∀ {y z : B} (g : y ⟶ z),
      u.map (F.map g) = eqToHom (h y) ≫ F'.map (Qf.map g) ≫ eqToHom (h z).symm)
    (κ : F ⋙ M ≅ SQ ⋙ F) (κ' : F' ⋙ M' ≅ SQ' ⋙ F')
    (ρ : ∀ y, SQ'.obj (Qf.obj y) ⟶ Qf.obj (SQ.obj y))
    (pb : ∀ z : D, M'.obj (u.obj z) ⟶ u.obj (M.obj z))
    (hqR : ∀ y, pb (F.obj y) ≫ u.map (κ.hom.app y) ≫ eqToHom (h (SQ.obj y)) =
      M'.map (eqToHom (h y)) ≫ κ'.hom.app (Qf.obj y) ≫ F'.map (ρ y))
    (x y : B) (σ : SQ.obj x ≅ y) (x' y' : B') (σ' : SQ'.obj x' ≅ y')
    (τ : x' ⟶ Qf.obj x) (τ₂ : y' ⟶ Qf.obj y)
    (hs : SQ'.map τ ≫ ρ x ≫ Qf.map σ.hom = σ'.hom ≫ τ₂)
    {a w : D} (ha : F.obj x = a) (hw : w = F.obj y)
    {a1 w1 w2 : D'} (ha1 : F'.obj x' = a1) (hw1 : w1 = F'.obj y')
    (n : a1 ⟶ u.obj a) (e₂ : F'.obj (Qf.obj x) = u.obj a)
    (hn : eqToHom ha1 ≫ n = F'.map τ ≫ eqToHom e₂)
    (p : w1 ⟶ w2) (nw : w2 ⟶ u.obj w) (e₃ : F'.obj (Qf.obj y) = u.obj w)
    (hnw : p ≫ nw = eqToHom hw1 ≫ F'.map τ₂ ≫ eqToHom e₃)
    (θ' : w1 ⟶ M'.obj a1)
    (hθ' : θ' = eqToHom hw1 ≫ F'.map σ'.inv ≫ κ'.inv.app x' ≫ M'.map (eqToHom ha1))
    (θ : w ⟶ M.obj a)
    (hθ : θ = eqToHom hw ≫ F.map σ.inv ≫ κ.inv.app x ≫ M.map (eqToHom ha)) :
    θ' ≫ M'.map n ≫ pb a = p ≫ nw ≫ u.map θ := by
  subst hθ hθ' ha hw ha1 hw1
  dsimp only [Functor.comp_obj]
  simp only [eqToHom_refl, Category.id_comp] at hn
  rw [← Category.assoc p, hnw, hn]
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Category.assoc]
  have huκ : u.map (κ.hom.app x) ≫ u.map (κ.inv.app x) = 𝟙 _ := by
    rw [← u.map_comp, κ.hom_inv_id_app]
    exact u.map_id _
  have h1 : M'.map (eqToHom (h x).symm) ≫ pb (F.obj x) =
      κ'.hom.app (Qf.obj x) ≫ F'.map (ρ x) ≫ eqToHom (h (SQ.obj x)).symm ≫
        u.map (κ.inv.app x) := by
    have hpb : pb (F.obj x) = (M'.map (eqToHom (h x)) ≫ κ'.hom.app (Qf.obj x) ≫ F'.map (ρ x)) ≫
        eqToHom (h (SQ.obj x)).symm ≫ u.map (κ.inv.app x) := by
      rw [← hqR x]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact ((congrArg (pb (F.obj x) ≫ ·) huκ).trans (Category.comp_id _)).symm
    rw [hpb]
    simp only [Category.assoc]
    rw [← M'.map_comp_assoc, eqToHom_trans, eqToHom_refl, M'.map_id, Category.id_comp]
  have h2 : σ'.inv ≫ SQ'.map τ ≫ ρ x = τ₂ ≫ Qf.map σ.inv := by
    have h3 : SQ'.map τ ≫ ρ x = σ'.hom ≫ τ₂ ≫ Qf.map σ.inv := by
      rw [← Category.assoc σ'.hom, ← hs]
      simp only [Category.assoc, ← Qf.map_comp, Iso.hom_inv_id, Qf.map_id, Category.comp_id]
    rw [h3, Iso.inv_hom_id_assoc]
  have h4 : κ'.inv.app x' ≫ M'.map (F'.map τ) = F'.map (SQ'.map τ) ≫ κ'.inv.app (Qf.obj x) :=
    (κ'.inv.naturality τ).symm
  have h5 : u.map (F.map σ.inv) = eqToHom (h y) ≫ F'.map (Qf.map σ.inv) ≫
      eqToHom (h (SQ.obj x)).symm := hj σ.inv
  have h6 : κ'.inv.app (Qf.obj x) ≫ κ'.hom.app (Qf.obj x) = 𝟙 _ := κ'.inv_hom_id_app _
  calc F'.map σ'.inv ≫ κ'.inv.app x' ≫ M'.map (F'.map τ ≫ eqToHom (h x).symm) ≫ pb (F.obj x)
      = F'.map σ'.inv ≫ (κ'.inv.app x' ≫ M'.map (F'.map τ)) ≫
          (M'.map (eqToHom (h x).symm) ≫ pb (F.obj x)) := by
        simp only [M'.map_comp, Category.assoc]
    _ = F'.map σ'.inv ≫ F'.map (SQ'.map τ) ≫ (κ'.inv.app (Qf.obj x) ≫ κ'.hom.app (Qf.obj x)) ≫
          F'.map (ρ x) ≫ eqToHom (h (SQ.obj x)).symm ≫ u.map (κ.inv.app x) := by
        rw [h4, h1]
        simp only [Category.assoc]
    _ = F'.map (σ'.inv ≫ SQ'.map τ ≫ ρ x) ≫ eqToHom (h (SQ.obj x)).symm ≫
          u.map (κ.inv.app x) := by
        rw [h6]
        erw [Category.id_comp]
        simp only [F'.map_comp, Category.assoc]
    _ = _ := by
        rw [h2, F'.map_comp, u.map_comp, h5]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Zero law for an intertwiner built from a scaling isomorphism and a comparison. -/
lemma zero_clause_gen {B D : Type*} [Category B] [Category D] (F : B ⥤ D) (M G : D ⥤ D)
    (SQ : B ⥤ B) (κ : F ⋙ M ≅ SQ ⋙ F) (ζ : M ⟶ G) (x y z : B) (σ : SQ.obj x ≅ y)
    (ζ₀ : SQ.obj x ⟶ z) (e : F.obj z = G.obj (F.obj x))
    (hζ : ζ.app (F.obj x) = κ.hom.app x ≫ F.map ζ₀ ≫ eqToHom e) (hzy : z = y)
    (hσ : σ.hom = ζ₀ ≫ eqToHom hzy) {a w : D} (ha : F.obj x = a) (hw : w = F.obj y)
    (θ : w ⟶ M.obj a)
    (hθ : θ = eqToHom hw ≫ F.map σ.inv ≫ κ.inv.app x ≫ M.map (eqToHom ha))
    (h : w = G.obj a) : θ ≫ ζ.app a = eqToHom h := by
  subst hθ ha hw
  have h1 : σ.inv ≫ ζ₀ = eqToHom hzy.symm := by
    rw [Iso.inv_comp_eq, hσ, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  dsimp only [Functor.comp_obj]
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Category.assoc]
  have h2 : κ.inv.app x ≫ κ.hom.app x = 𝟙 _ := κ.inv_hom_id_app x
  rw [hζ, ← Category.assoc (κ.inv.app x), h2]
  erw [Category.id_comp]
  rw [← F.map_comp_assoc, h1, eqToHom_map, eqToHom_trans]

/-- Associativity law for intertwiners built from scaling isomorphisms and comparisons. -/
lemma assoc_clause_gen {B D : Type*} [Category B] [Category D] (F : B ⥤ D)
    (Mr Mt Mrt : D ⥤ D) (Pr Pt Prt : B ⥤ B) (κr : F ⋙ Mr ≅ Pr ⋙ F) (κt : F ⋙ Mt ≅ Pt ⋙ F)
    (κrt : F ⋙ Mrt ≅ Prt ⋙ F) (α : Mrt ⟶ Mt ⋙ Mr) (x yt z w' : B)
    (μ : Prt.obj x ⟶ Pr.obj (Pt.obj x))
    (hα : α.app (F.obj x) ≫ Mr.map (κt.hom.app x) ≫ κr.hom.app (Pt.obj x) =
      κrt.hom.app x ≫ F.map μ)
    (σt : Pt.obj x ≅ yt) (σr : Pr.obj yt ≅ z) (σrt : Prt.obj x ≅ w') (h : w' = z)
    (hmul : μ ≫ Pr.map σt.hom ≫ σr.hom = σrt.hom ≫ eqToHom h)
    {a b w1 wr : D} (ha : F.obj x = a) (hb : F.obj yt = b) (h1 : w1 = F.obj w') (h3 : wr = F.obj z)
    (θrt : w1 ⟶ Mrt.obj a)
    (hθrt : θrt = eqToHom h1 ≫ F.map σrt.inv ≫ κrt.inv.app x ≫ Mrt.map (eqToHom ha))
    (θr : wr ⟶ Mr.obj b)
    (hθr : θr = eqToHom h3 ≫ F.map σr.inv ≫ κr.inv.app yt ≫ Mr.map (eqToHom hb))
    (θt : b ⟶ Mt.obj a)
    (hθt : θt = eqToHom hb.symm ≫ F.map σt.inv ≫ κt.inv.app x ≫ Mt.map (eqToHom ha))
    (hφ : w1 = wr) :
    θrt ≫ α.app a = eqToHom hφ ≫ θr ≫ Mr.map θt := by
  subst hθrt hθr hθt ha hb h1 h3
  dsimp only [Functor.comp_obj]
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Category.assoc]
  have h2 : κr.hom.app (Pt.obj x) ≫ κr.inv.app (Pt.obj x) = 𝟙 _ := κr.hom_inv_id_app _
  have h4 : κt.hom.app x ≫ κt.inv.app x = 𝟙 _ := κt.hom_inv_id_app _
  have h5 : κrt.inv.app x ≫ κrt.hom.app x = 𝟙 _ := κrt.inv_hom_id_app _
  have e : α.app (F.obj x) = κrt.hom.app x ≫ F.map μ ≫ κr.inv.app (Pt.obj x) ≫
      Mr.map (κt.inv.app x) := by
    rw [← Category.assoc (κrt.hom.app x), ← hα]
    simp only [Category.assoc]
    erw [← Category.assoc (κr.hom.app (Pt.obj x)), h2, Category.id_comp, ← Mr.map_comp, h4,
      Mr.map_id, Category.comp_id]
  have hσ : σrt.inv ≫ μ = eqToHom h ≫ σr.inv ≫ Pr.map σt.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc σrt.hom, ← hmul]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Pr.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have h6 : F.map (Pr.map σt.inv) ≫ κr.inv.app (Pt.obj x) = κr.inv.app yt ≫ Mr.map (F.map σt.inv) :=
    κr.inv.naturality σt.inv
  calc F.map σrt.inv ≫ κrt.inv.app x ≫ α.app (F.obj x)
      = F.map σrt.inv ≫ (κrt.inv.app x ≫ κrt.hom.app x) ≫ F.map μ ≫ κr.inv.app (Pt.obj x) ≫
          Mr.map (κt.inv.app x) := by
        rw [e]; simp only [Category.assoc]
    _ = F.map (σrt.inv ≫ μ) ≫ κr.inv.app (Pt.obj x) ≫ Mr.map (κt.inv.app x) := by
        rw [h5]
        erw [Category.id_comp]
        rw [F.map_comp, Category.assoc]
    _ = eqToHom (congrArg F.obj h) ≫ F.map σr.inv ≫ (F.map (Pr.map σt.inv) ≫
          κr.inv.app (Pt.obj x)) ≫ Mr.map (κt.inv.app x) := by
        rw [hσ]
        simp only [F.map_comp, eqToHom_map, Category.assoc]
    _ = _ := by
        rw [h6, Mr.map_comp]
        simp only [Category.assoc]

lemma move_inv {C : Type*} [Category C] {a b c d e f : C} (p : a ⟶ b) (q : b ⟶ c)
    (r : c ⟶ d) (i : d ≅ e) (s : a ⟶ f) (t : f ⟶ e) (h : p ≫ q ≫ r ≫ i.hom = s ≫ t) :
    p ≫ q ≫ r = s ≫ t ≫ i.inv := by
  rw [← Category.assoc s t, ← h]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-! ### Facts about points of a scheme stack -/

/-- Objects of a scheme-stack discrete fibre related by an arrow are equal. -/
theorem atom_obj_eq {Y : Scheme.{0}} {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    {a b : (schemeStack Y).toSchPseudofunctor.obj V} (u : a ⟶ b) : a = b :=
  ULift.ext (Discrete.ext (Discrete.eq_of_hom (ULift.downFunctor.map u)))

/-- A functor out of a fibre of a scheme stack sends every arrow to an equality. -/
theorem map_point_hom {Y : Scheme.{0}} {V : LocallyDiscrete Scheme.{0}ᵒᵖ} {D : Type*}
    [Category D] (E : (schemeStack Y).toSchPseudofunctor.obj V ⥤ D)
    {a b : (schemeStack Y).toSchPseudofunctor.obj V} (u : a ⟶ b) :
    E.map u = eqToHom (congrArg E.obj (atom_obj_eq u)) := by
  have hu : u = eqToHom (atom_obj_eq u) :=
    HodgeAtoms.Stack.schemeStack_hom_subsingleton V _ _ _ _
  exact (congrArg E.map hu).trans (eqToHom_map E _)

/-- The component of `eqToIso h ≪≫ W ≪≫ eqToIso h'`. -/
theorem eqToIso_trans_app {Y : Scheme.{0}}
    {G : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {α β γ δ : (schemeStack Y).toSchPseudofunctor ⟶ G} (h : α = β) (W : β ≅ γ) (h' : γ = δ)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (y : (schemeStack Y).toSchPseudofunctor.obj V) :
    ((eqToIso h ≪≫ W ≪≫ eqToIso h').hom.as.app V).toNatTrans.app y =
      eqToHom (by rw [h]) ≫ (W.hom.as.app V).toNatTrans.app y ≫ eqToHom (by rw [h']) := by
  subst h h'
  rw [eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.trans_refl, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-! ### The four laws, in the shape of the fields of an equivariant morphism

The components of the intertwiners are given by hypotheses. Stating these lemmas about arbitrary
functors keeps Lean from comparing `(F ⋙ G).obj x` with `G.obj (F.obj x)` on the atlas itself,
which is very slow. -/

/-- Restriction law. -/
lemma natural_law {C C' B B' D D' : Type*} [Category C] [Category C'] [Category B] [Category B']
    [Category D] [Category D'] (φ : C ⥤ D) (φ' : C' ⥤ D') (uC : C ⥤ C') (m : C ⥤ C)
    (m' : C' ⥤ C') (F : B ⥤ D) (F' : B' ⥤ D') (Qf : B ⥤ B') (u : D ⥤ D') (M : D ⥤ D)
    (M' : D' ⥤ D') (SQ : B ⥤ B) (SQ' : B' ⥤ B')
    (h : ∀ y, u.obj (F.obj y) = F'.obj (Qf.obj y))
    (hj : ∀ {y z : B} (g : y ⟶ z),
      u.map (F.map g) = eqToHom (h y) ≫ F'.map (Qf.map g) ≫ eqToHom (h z).symm)
    (κ : F ⋙ M ≅ SQ ⋙ F) (κ' : F' ⋙ M' ≅ SQ' ⋙ F')
    (ρ : ∀ y, SQ'.obj (Qf.obj y) ⟶ Qf.obj (SQ.obj y))
    (pb : ∀ z : D, M'.obj (u.obj z) ⟶ u.obj (M.obj z))
    (hqR : ∀ y, pb (F.obj y) ≫ u.map (κ.hom.app y) ≫ eqToHom (h (SQ.obj y)) =
      M'.map (eqToHom (h y)) ≫ κ'.hom.app (Qf.obj y) ≫ F'.map (ρ y))
    (x y : B) (σ : SQ.obj x ≅ y) (x' y' : B') (σ' : SQ'.obj x' ≅ y')
    (τ : x' ⟶ Qf.obj x) (τ₂ : y' ⟶ Qf.obj y)
    (hs : SQ'.map τ ≫ ρ x ≫ Qf.map σ.hom = σ'.hom ≫ τ₂)
    (θ : m ⋙ φ ≅ φ ⋙ M) (θ' : m' ⋙ φ' ≅ φ' ⋙ M') (φf : uC ⋙ φ' ⟶ φ ⋙ u) (c : C)
    (p : m'.obj (uC.obj c) ⟶ uC.obj (m.obj c))
    (ha : F.obj x = φ.obj c) (hw : φ.obj (m.obj c) = F.obj y)
    (ha1 : F'.obj x' = φ'.obj (uC.obj c)) (hw1 : φ'.obj (m'.obj (uC.obj c)) = F'.obj y')
    (e₂ : F'.obj (Qf.obj x) = u.obj (φ.obj c))
    (hn : eqToHom ha1 ≫ φf.app c = F'.map τ ≫ eqToHom e₂)
    (e₃ : F'.obj (Qf.obj y) = u.obj (φ.obj (m.obj c)))
    (hnw : φ'.map p ≫ φf.app (m.obj c) = eqToHom hw1 ≫ F'.map τ₂ ≫ eqToHom e₃)
    (hθ' : θ'.hom.app (uC.obj c) =
      eqToHom hw1 ≫ F'.map σ'.inv ≫ κ'.inv.app x' ≫ M'.map (eqToHom ha1))
    (hθ : θ.hom.app c = eqToHom hw ≫ F.map σ.inv ≫ κ.inv.app x ≫ M.map (eqToHom ha)) :
    θ'.hom.app (uC.obj c) ≫ M'.map (φf.app c) ≫ pb (φ.obj c) =
      φ'.map p ≫ φf.app (m.obj c) ≫ u.map (θ.hom.app c) :=
  natural_gen F F' Qf u M M' SQ SQ' h hj κ κ' ρ pb hqR x y σ x' y' σ' τ τ₂ hs ha hw ha1 hw1
    (φf.app c) e₂ hn (φ'.map p) (φf.app (m.obj c)) e₃ hnw (θ'.hom.app (uC.obj c)) hθ'
    (θ.hom.app c) hθ

/-- Zero law. -/
lemma zero_law {C B D E : Type*} [Category C] [Category B] [Category D] [Category E]
    (φ : C ⥤ D) (m : C ⥤ C) (F : B ⥤ D) (M : D ⥤ D) (πA : C ⥤ E) (sA : E ⥤ C) (πB : D ⥤ E)
    (sB : E ⥤ D) (SQ : B ⥤ B) (κ : F ⋙ M ≅ SQ ⋙ F) (ζ : M ⟶ πB ⋙ sB) (x y z : B)
    (σ : SQ.obj x ≅ y) (ζ₀ : SQ.obj x ⟶ z) (e : F.obj z = (πB ⋙ sB).obj (F.obj x))
    (hζ : ζ.app (F.obj x) = κ.hom.app x ≫ F.map ζ₀ ≫ eqToHom e) (hzy : z = y)
    (hσ : σ.hom = ζ₀ ≫ eqToHom hzy) (θ : m ⋙ φ ≅ φ ⋙ M) (za : m ⟶ πA ⋙ sA)
    (W : sA ⋙ φ ⟶ sB) (ov : φ ⋙ πB ⟶ πA) (c : C)
    (ha : F.obj x = φ.obj c) (hw : φ.obj (m.obj c) = F.obj y)
    (hθ : θ.hom.app c = eqToHom hw ≫ F.map σ.inv ≫ κ.inv.app x ≫ M.map (eqToHom ha))
    (h : φ.obj (m.obj c) = sB.obj (πB.obj (φ.obj c)))
    (h1 : φ.obj (m.obj c) = φ.obj (sA.obj (πA.obj c))) (hza : φ.map (za.app c) = eqToHom h1)
    (h2 : φ.obj (sA.obj (πA.obj c)) = sB.obj (πA.obj c)) (hW : W.app (πA.obj c) = eqToHom h2)
    (h4 : sB.obj (πB.obj (φ.obj c)) = sB.obj (πA.obj c))
    (hov : sB.map (ov.app c) = eqToHom h4) :
    φ.map (za.app c) ≫ W.app (πA.obj c) =
      θ.hom.app c ≫ ζ.app (φ.obj c) ≫ sB.map (ov.app c) := by
  have hθζ : θ.hom.app c ≫ ζ.app (φ.obj c) = eqToHom h :=
    zero_clause_gen F M (πB ⋙ sB) SQ κ ζ x y z σ ζ₀ e hζ hzy hσ ha hw (θ.hom.app c) hθ h
  have l : φ.map (za.app c) ≫ W.app (πA.obj c) = eqToHom (h1.trans h2) := by
    rw [hza, hW]
    exact eqToHom_trans _ _
  have r : (θ.hom.app c ≫ ζ.app (φ.obj c)) ≫ sB.map (ov.app c) = eqToHom (h.trans h4) := by
    rw [hθζ, hov]
    exact eqToHom_trans _ _
  exact l.trans (r.symm.trans (Category.assoc _ _ _))

/-- Associativity law. -/
lemma assoc_law {C B D : Type*} [Category C] [Category B] [Category D] (φ : C ⥤ D)
    (mr mt mrt : C ⥤ C) (F : B ⥤ D) (Mr Mt Mrt : D ⥤ D) (Pr Pt Prt : B ⥤ B)
    (κr : F ⋙ Mr ≅ Pr ⋙ F) (κt : F ⋙ Mt ≅ Pt ⋙ F) (κrt : F ⋙ Mrt ≅ Prt ⋙ F)
    (α : Mrt ⟶ Mt ⋙ Mr) (x yt z w' : B) (μ : Prt.obj x ⟶ Pr.obj (Pt.obj x))
    (hα : α.app (F.obj x) ≫ Mr.map (κt.hom.app x) ≫ κr.hom.app (Pt.obj x) =
      κrt.hom.app x ≫ F.map μ)
    (σt : Pt.obj x ≅ yt) (σr : Pr.obj yt ≅ z) (σrt : Prt.obj x ≅ w') (h : w' = z)
    (hmul : μ ≫ Pr.map σt.hom ≫ σr.hom = σrt.hom ≫ eqToHom h)
    (θr : mr ⋙ φ ≅ φ ⋙ Mr) (θt : mt ⋙ φ ≅ φ ⋙ Mt) (θrt : mrt ⋙ φ ≅ φ ⋙ Mrt)
    (β : mrt ⟶ mt ⋙ mr) (c : C)
    (ha : F.obj x = φ.obj c) (hb : F.obj yt = φ.obj (mt.obj c))
    (h1 : φ.obj (mrt.obj c) = F.obj w') (h3 : φ.obj (mr.obj (mt.obj c)) = F.obj z)
    (hθrt : θrt.hom.app c =
      eqToHom h1 ≫ F.map σrt.inv ≫ κrt.inv.app x ≫ Mrt.map (eqToHom ha))
    (hθr : θr.hom.app (mt.obj c) =
      eqToHom h3 ≫ F.map σr.inv ≫ κr.inv.app yt ≫ Mr.map (eqToHom hb))
    (hθt : θt.hom.app c = eqToHom hb.symm ≫ F.map σt.inv ≫ κt.inv.app x ≫ Mt.map (eqToHom ha))
    (hφ : φ.obj (mrt.obj c) = φ.obj (mr.obj (mt.obj c)))
    (hβ : φ.map (β.app c) = eqToHom hφ) :
    θrt.hom.app c ≫ α.app (φ.obj c) =
      φ.map (β.app c) ≫ θr.hom.app (mt.obj c) ≫ Mr.map (θt.hom.app c) := by
  rw [hβ]
  exact assoc_clause_gen F Mr Mt Mrt Pr Pt Prt κr κt κrt α x yt z w' μ hα σt σr σrt h hmul
    ha hb h1 h3 (θrt.hom.app c) hθrt (θr.hom.app (mt.obj c)) hθr (θt.hom.app c) hθt hφ

/-- Unit law. -/
lemma unit_law {C D : Type*} [Category C] [Category D] (φ : C ⥤ D) (m : C ⥤ C) (N : D ⥤ D)
    (υ₁ : 𝟭 C ⟶ m) (υ : 𝟭 D ⟶ N) (θ : m ⋙ φ ≅ φ ⋙ N) (c : C)
    (e : φ.obj (m.obj c) ⟶ N.obj (φ.obj c)) (hθ : θ.hom.app c = e)
    (h : φ.obj c = φ.obj (m.obj c)) (hA : φ.map (υ₁.app c) = eqToHom h)
    (he : eqToHom h ≫ e = υ.app (φ.obj c)) :
    φ.map (υ₁.app c) ≫ θ.hom.app c = υ.app (φ.obj c) := by
  rw [hA, hθ]
  exact he

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
