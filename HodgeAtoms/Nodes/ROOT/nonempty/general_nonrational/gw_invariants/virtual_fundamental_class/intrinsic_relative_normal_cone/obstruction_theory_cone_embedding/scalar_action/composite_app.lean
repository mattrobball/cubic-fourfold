module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.total_iso

/-! Components of comparisons built by composing maps of contravariant Grothendieck
constructions, stated for arbitrary pseudofunctors. -/

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe w v u w₂ v₁ u₁ v₂ u₂

variable {C : Type u} [Category.{v} C]
  {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w₂}}

/-- A map of pseudofunctors sends a fibre arrow to the image fibre arrow. -/
theorem coGrothendieckMap_map_ι (γ : F ⟶ G) (T : C) {a b : F.obj ⟨op T⟩} (x : a ⟶ b) :
    (Pseudofunctor.CoGrothendieck.map γ).map ((Pseudofunctor.CoGrothendieck.ι F T).map x) =
      (Pseudofunctor.CoGrothendieck.ι G T).map ((γ.app ⟨op T⟩).toFunctor.map x) := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext
  case hfg₁ => simp [Pseudofunctor.CoGrothendieck.map, Pseudofunctor.CoGrothendieck.ι]
  case hfg₂ =>
    have h : (γ.app ⟨op T⟩).toFunctor.map (x ≫ (F.mapId ⟨op T⟩).inv.toNatTrans.app b) ≫
          (γ.naturality (𝟙 ⟨op T⟩)).hom.toNatTrans.app b =
        (γ.app ⟨op T⟩).toFunctor.map x ≫
          (G.mapId ⟨op T⟩).inv.toNatTrans.app ((γ.app ⟨op T⟩).toFunctor.obj b) := by
      refine (congrArg (_ ≫ ·)
        (Pseudofunctor.StrongTrans.naturality_id_hom_app γ ⟨op T⟩ b)).trans ?_
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      refine ((γ.app ⟨op T⟩).toFunctor.map_comp _ _).symm.trans (congrArg _ ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) ?_).trans (Category.comp_id _))
      exact Cat.Hom.inv_hom_id_toNatTrans_app _ _
    exact h.trans (Category.comp_id _).symm

/-- The comparison induced by a modification, at a fibre object. -/
theorem coGrothendieckMapIsoOfIso_hom_app_ι {α β : F ⟶ G} (θ : α ≅ β) (T : C)
    (q : F.obj ⟨op T⟩) :
    (coGrothendieckMapIsoOfIso θ).hom.app ((Pseudofunctor.CoGrothendieck.ι F T).obj q) =
      (Pseudofunctor.CoGrothendieck.ι G T).map ((θ.hom.as.app ⟨op T⟩).toNatTrans.app q) :=
  coGrothendieckMapIsoOfIso_hom_app θ _

/-- A comparison of two composite maps induces a comparison of the composite functors, with the
expected components at fibre objects. -/
theorem exists_mapComp_comparison {H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w₂}}
    (m i : F ⟶ G) (a : G ⟶ H) (e : m ≫ a ≅ i ≫ a) :
    ∃ θ : Pseudofunctor.CoGrothendieck.map m ⋙ Pseudofunctor.CoGrothendieck.map a ≅
        Pseudofunctor.CoGrothendieck.map i ⋙ Pseudofunctor.CoGrothendieck.map a,
      ∀ (U : C) (y : F.obj ⟨op U⟩),
        HEq (θ.hom.app ((Pseudofunctor.CoGrothendieck.ι F U).obj y))
          ((Pseudofunctor.CoGrothendieck.ι H U).map ((e.hom.as.app ⟨op U⟩).toNatTrans.app y)) := by
  refine ⟨(Pseudofunctor.CoGrothendieck.mapCompIso _ _).symm ≪≫ coGrothendieckMapIsoOfIso e ≪≫
    Pseudofunctor.CoGrothendieck.mapCompIso _ _, fun U y => ?_⟩
  refine HEq.trans (heq_of_eq ?_) (heq_of_eq (coGrothendieckMapIsoOfIso_hom_app_ι e U y))
  change 𝟙 _ ≫ (coGrothendieckMapIsoOfIso e).hom.app _ ≫ 𝟙 _ = _
  exact (Category.id_comp _).trans (Category.comp_id _)

variable {K K' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w₂}}
  {E : Type u₁} [Category.{v₁} E]

/-- Components of a comparison moving one composite of maps to another. -/
theorem whisker_compositeSquare_hom_app (α : F ⟶ K) (β : K ⟶ G) (γ : F ⟶ K') (δ : K' ⟶ G)
    (θ : α ≫ β ≅ γ ≫ δ) (m : G.CoGrothendieck ⥤ E) {Q : K'.CoGrothendieck ⥤ E}
    (κ : Pseudofunctor.CoGrothendieck.map δ ⋙ m ≅ Q) (x : F.CoGrothendieck) :
    (Functor.isoWhiskerRight ((Pseudofunctor.CoGrothendieck.mapCompIso α β).symm ≪≫
          coGrothendieckMapIsoOfIso θ ≪≫ Pseudofunctor.CoGrothendieck.mapCompIso γ δ) m ≪≫
        Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map γ) κ).hom.app x =
      m.map ((coGrothendieckMapIsoOfIso θ).hom.app x) ≫
        κ.hom.app ((Pseudofunctor.CoGrothendieck.map γ).obj x) := by
  change m.map (𝟙 _ ≫ (coGrothendieckMapIsoOfIso θ).hom.app x ≫ 𝟙 _) ≫ _ = _
  exact congrArg (fun f => m.map f ≫ _) ((Category.id_comp _).trans (Category.comp_id _))

/-- Components of a comparison replacing a composite of maps by a single map. -/
theorem whisker_compositeSource_hom_app (α : F ⟶ K) (β : K ⟶ G) (γ : F ⟶ G)
    (θ : α ≫ β ≅ γ) (m : G.CoGrothendieck ⥤ E) {Q : F.CoGrothendieck ⥤ E}
    (κ : Pseudofunctor.CoGrothendieck.map γ ⋙ m ≅ Q) (x : F.CoGrothendieck) :
    (Functor.isoWhiskerRight ((Pseudofunctor.CoGrothendieck.mapCompIso α β).symm ≪≫
          coGrothendieckMapIsoOfIso θ) m ≪≫ κ).hom.app x =
      m.map ((coGrothendieckMapIsoOfIso θ).hom.app x) ≫ κ.hom.app x := by
  change m.map (𝟙 _ ≫ (coGrothendieckMapIsoOfIso θ).hom.app x) ≫ _ = _
  exact congrArg (fun f => m.map f ≫ _) (Category.id_comp _)

/-- Components of a comparison replacing a single map by a composite of maps. -/
theorem whisker_compositeTarget_hom_app (γ : F ⟶ G) (α : F ⟶ K) (β : K ⟶ G)
    (θ : γ ≅ α ≫ β) (m : G.CoGrothendieck ⥤ E) {Q : K.CoGrothendieck ⥤ E}
    (κ : Pseudofunctor.CoGrothendieck.map β ⋙ m ≅ Q) (x : F.CoGrothendieck) :
    (Functor.isoWhiskerRight (coGrothendieckMapIsoOfIso θ ≪≫
          Pseudofunctor.CoGrothendieck.mapCompIso α β) m ≪≫
        Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map α) κ).hom.app x =
      m.map ((coGrothendieckMapIsoOfIso θ).hom.app x) ≫
        κ.hom.app ((Pseudofunctor.CoGrothendieck.map α).obj x) := by
  change m.map ((coGrothendieckMapIsoOfIso θ).hom.app x ≫ 𝟙 _) ≫ _ = _
  exact congrArg (fun f => m.map f ≫ _) (Category.comp_id _)

/-- Composing a square of maps with a comparison of the pulled-back functor gives a transported
comparison, described on fibre points. -/
theorem exists_transported_comparison {C : Type u} [Category.{v} C]
    {D₂ D₁ M₂ M₁ : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w₂}}
    {E : Type u₁} [Category.{v₁} E] {E' : Type u₂} [Category.{v₂} E']
    (a₂ : D₂ ⟶ M₂) (a₁ : D₁ ⟶ M₁) (δ : D₂ ⟶ D₁) (ψ : M₂ ⟶ M₁) (θ : a₂ ≫ ψ ≅ δ ≫ a₁)
    (m : M₁.CoGrothendieck ⥤ E) (d : D₁.CoGrothendieck ⥤ E') (q : E' ⥤ E)
    (κ : Pseudofunctor.CoGrothendieck.map a₁ ⋙ m ≅ d ⋙ q) :
    ∃ act : Pseudofunctor.CoGrothendieck.map a₂ ⋙ (Pseudofunctor.CoGrothendieck.map ψ ⋙ m) ≅
        (Pseudofunctor.CoGrothendieck.map δ ⋙ d) ⋙ q,
      ∀ (T : C) (x : D₂.obj ⟨op T⟩) (y : D₁.obj ⟨op T⟩)
        (σ : (δ.app ⟨op T⟩).toFunctor.obj x ⟶ y)
        (h : (ψ.app ⟨op T⟩).toFunctor.obj ((a₂.app ⟨op T⟩).toFunctor.obj x) ⟶
          (a₁.app ⟨op T⟩).toFunctor.obj y),
        (θ.hom.as.app ⟨op T⟩).toNatTrans.app x ≫ (a₁.app ⟨op T⟩).toFunctor.map σ = h →
        act.hom.app ((Pseudofunctor.CoGrothendieck.ι D₂ T).obj x) ≫
            q.map (d.map ((Pseudofunctor.CoGrothendieck.ι D₁ T).map σ)) =
          m.map ((Pseudofunctor.CoGrothendieck.ι M₁ T).map h) ≫
            κ.hom.app ((Pseudofunctor.CoGrothendieck.ι D₁ T).obj y) := by
  refine ⟨Functor.isoWhiskerRight ((Pseudofunctor.CoGrothendieck.mapCompIso a₂ ψ).symm ≪≫
      coGrothendieckMapIsoOfIso θ ≪≫ Pseudofunctor.CoGrothendieck.mapCompIso δ a₁) m ≪≫
      Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map δ) κ, ?_⟩
  intro T x y σ h hh
  subst hh
  have hC := (whisker_compositeSquare_hom_app a₂ ψ δ a₁ θ m κ
      ((Pseudofunctor.CoGrothendieck.ι D₂ T).obj x)).trans
    (congrArg (fun f => m.map f ≫ κ.hom.app ((Pseudofunctor.CoGrothendieck.map δ).obj
      ((Pseudofunctor.CoGrothendieck.ι D₂ T).obj x))) (coGrothendieckMapIsoOfIso_hom_app_ι θ T x))
  have hnat := κ.hom.naturality ((Pseudofunctor.CoGrothendieck.ι D₁ T).map σ)
  simp only [Functor.comp_map, coGrothendieckMap_map_ι] at hnat
  refine (congrArg (· ≫ _) hC).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hnat.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (m.map_comp _ _).symm.trans (congrArg m.map
    ((Pseudofunctor.CoGrothendieck.ι M₁ T).map_comp _ _).symm)

end HodgeAtoms
