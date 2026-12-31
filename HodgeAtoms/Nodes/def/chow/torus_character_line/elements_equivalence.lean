module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Elements

/-! # Recognising a category of elements from a presentation by marked objects -/

public section

open CategoryTheory Opposite

namespace HodgeAtoms

universe v

/-- A category `C` lying over `D` is the opposite of the category of elements of a presheaf on `D`,
compatibly with the projections, if `C` is equivalent to a category of objects of `B ≌ D` marked
with a map `M t ⟶ p`, and the presheaf is identified with these markings. -/
theorem exists_elements_equivalence_of_markings {C D B Tot N : Type*} [Category C] [Category D]
    [Category B] [Category Tot] [Category N] (G : C ⥤ D) (Ω : D ⥤ B) (hΩ : Ω.IsEquivalence)
    (Ψ : C ⥤ Tot) (hΨ : Ψ.IsEquivalence) (Fb : Tot ⥤ B) (hFb : Fb.Faithful) (θ : G ⋙ Ω ≅ Ψ ⋙ Fb)
    (M : B ⥤ N) (p : N) (ev : ∀ a : Tot, M.obj (Fb.obj a) ⟶ p)
    (ev_hom : ∀ {a b : Tot} (φ : a ⟶ b), ev a = M.map (Fb.map φ) ≫ ev b)
    (lift : ∀ {a b : Tot} (k : Fb.obj a ⟶ Fb.obj b), ev a = M.map k ≫ ev b →
      ∃ φ : a ⟶ b, Fb.map φ = k)
    (mk : ∀ (t : B) (e : M.obj t ⟶ p), ∃ (a : Tot) (i : Fb.obj a ≅ t), ev a = M.map i.hom ≫ e)
    (Sec : Dᵒᵖ ⥤ Type v) (ε : ∀ y : D, Sec.obj (op y) → (M.obj (Ω.obj y) ⟶ p))
    (hε : ∀ y, Function.Bijective (ε y))
    (hnat : ∀ {y' y : D} (f : y' ⟶ y) (s : Sec.obj (op y)),
      ε y' (Sec.map f.op s) = M.map (Ω.map f) ≫ ε y s) :
    ∃ e : Cᵒᵖ ≌ Sec.Elements, e.functor ⋙ Functor.Elements.π Sec = G.op := by
  have mc : ∀ {t₁ t₂ t₃ : B} (a : t₁ ⟶ t₂) (b : t₂ ⟶ t₃) (c : M.obj t₃ ⟶ p),
      M.map a ≫ M.map b ≫ c = M.map (a ≫ b) ≫ c := fun a b c => by
    rw [Functor.map_comp, Category.assoc]
  have mi : ∀ {t : B} (c : M.obj t ⟶ p), M.map (𝟙 t) ≫ c = c := fun c => by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  have θnat : ∀ {w w' : C} (f : w ⟶ w'),
      Ω.map (G.map f) ≫ θ.hom.app w' = θ.hom.app w ≫ Fb.map (Ψ.map f) :=
    fun f => θ.hom.naturality f
  have θ₁ : ∀ w : C, θ.hom.app w ≫ θ.inv.app w = 𝟙 (Ω.obj (G.obj w)) :=
    fun w => θ.hom_inv_id_app w
  have θ₂ : ∀ w : C, θ.inv.app w ≫ θ.hom.app w = 𝟙 (Fb.obj (Ψ.obj w)) :=
    fun w => θ.inv_hom_id_app w
  let σ := fun w : C => (Equiv.ofBijective _ (hε (G.obj w))).symm
    (M.map (θ.hom.app w) ≫ ev (Ψ.obj w))
  have hσ : ∀ w, ε (G.obj w) (σ w) = M.map (θ.hom.app w) ≫ ev (Ψ.obj w) :=
    fun w => (Equiv.ofBijective _ (hε (G.obj w))).apply_symm_apply _
  have σnat : ∀ {w w' : C} (f : w ⟶ w'), Sec.map (G.map f).op (σ w') = σ w := by
    intro w w' f
    apply (hε (G.obj w)).injective
    have h1 : M.map (θ.hom.app w) ≫ ev (Ψ.obj w) =
        M.map (θ.hom.app w ≫ Fb.map (Ψ.map f)) ≫ ev (Ψ.obj w') :=
      (congrArg (M.map (θ.hom.app w) ≫ ·) (ev_hom (Ψ.map f))).trans (mc _ _ _)
    rw [hnat, hσ, hσ, h1, mc, θnat]
  let Φ : Cᵒᵖ ⥤ Sec.Elements :=
    { obj := fun w => Sec.elementsMk (op (G.obj w.unop)) (σ w.unop)
      map := fun {w w'} f => Functor.Elements.homMk (x := Sec.elementsMk _ _)
        (y := Sec.elementsMk _ _) (G.map f.unop).op (σnat f.unop)
      map_id := fun w => Functor.Elements.Hom.ext (congrArg Quiver.Hom.op (G.map_id w.unop))
      map_comp := fun f g => Functor.Elements.Hom.ext
        (congrArg Quiver.Hom.op (G.map_comp g.unop f.unop)) }
  have : Φ.Faithful := by
    refine ⟨fun {w w'} f g h => Quiver.Hom.unop_inj ?_⟩
    have h' : G.map f.unop = G.map g.unop :=
      Quiver.Hom.op_inj (congrArg Functor.Elements.Hom.hom h)
    refine Ψ.map_injective (Fb.map_injective ?_)
    rw [← cancel_epi (θ.hom.app w'.unop), ← θnat, ← θnat, h']
  have : Φ.Full := by
    refine ⟨fun {w w'} g => ?_⟩
    let h : G.obj w'.unop ⟶ G.obj w.unop := g.hom.unop
    have hg : Sec.map h.op (σ w.unop) = σ w'.unop := g.map_val
    let k : Fb.obj (Ψ.obj w'.unop) ⟶ Fb.obj (Ψ.obj w.unop) :=
      θ.inv.app w'.unop ≫ Ω.map h ≫ θ.hom.app w.unop
    have h1 : M.map (θ.hom.app w'.unop) ≫ ev (Ψ.obj w'.unop) =
        M.map (Ω.map h ≫ θ.hom.app w.unop) ≫ ev (Ψ.obj w.unop) :=
      (hσ w'.unop).symm.trans ((congrArg (ε _) hg.symm).trans ((hnat h (σ w.unop)).trans
        ((congrArg (M.map (Ω.map h) ≫ ·) (hσ w.unop)).trans (mc _ _ _))))
    have h2 : ev (Ψ.obj w'.unop) = M.map k ≫ ev (Ψ.obj w.unop) :=
      ((mc _ _ _).symm.trans ((congrArg (M.map (θ.inv.app w'.unop) ≫ ·) h1.symm).trans
        ((mc _ _ _).trans ((congrArg (fun m => M.map m ≫ ev (Ψ.obj w'.unop)) (θ₂ w'.unop)).trans
          (mi _))))).symm
    obtain ⟨φ, hφ⟩ := lift k h2
    refine ⟨(Ψ.preimage φ).op, Functor.Elements.Hom.ext (congrArg Quiver.Hom.op ?_)⟩
    change G.map (Ψ.preimage φ) = h
    apply Ω.map_injective
    rw [← cancel_mono (θ.hom.app w.unop), θnat, Ψ.map_preimage, hφ]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Ω.map h ≫ θ.hom.app w.unop)
      (θ₁ w'.unop)).trans (Category.id_comp _))
  have : Φ.EssSurj := by
    refine ⟨fun z => ?_⟩
    let y : D := z.obj.unop
    let s : Sec.obj (op y) := z.val
    obtain ⟨a, i, ha⟩ := mk (Ω.obj y) (ε y s)
    let w := Ψ.objPreimage a
    let iw : Ψ.obj w ≅ a := Ψ.objObjPreimageIso a
    let j : G.obj w ≅ y := Ω.preimageIso (θ.app w ≪≫ Fb.mapIso iw ≪≫ i)
    have hj : Ω.map j.hom = θ.hom.app w ≫ Fb.map iw.hom ≫ i.hom := Ω.map_preimage _
    have hj' : Ω.map j.inv ≫ θ.hom.app w ≫ Fb.map iw.hom ≫ i.hom = 𝟙 (Ω.obj y) := by
      rw [← hj, ← Functor.map_comp, j.inv_hom_id, CategoryTheory.Functor.map_id]
    refine ⟨op w, ⟨Functor.Elements.isoMk (x := Φ.obj (op w)) (y := z) j.op.symm ?_⟩⟩
    change Sec.map j.inv.op (σ w) = s
    apply (hε y).injective
    have h1 : ev (Ψ.obj w) = M.map (Fb.map iw.hom ≫ i.hom) ≫ ε y s :=
      (ev_hom iw.hom).trans ((congrArg (M.map (Fb.map iw.hom) ≫ ·) ha).trans (mc _ _ _))
    exact (hnat j.inv (σ w)).trans ((congrArg (M.map (Ω.map j.inv) ≫ ·)
      ((hσ w).trans ((congrArg (M.map (θ.hom.app w) ≫ ·) h1).trans (mc _ _ _)))).trans
      ((mc _ _ _).trans ((congrArg (fun m => M.map m ≫ ε y s) hj').trans (mi _))))
  have : Φ.IsEquivalence := {}
  exact ⟨Φ.asEquivalence, rfl⟩

end HodgeAtoms
