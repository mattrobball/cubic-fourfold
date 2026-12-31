module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.extension_splitting

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- The property that local lifts of a map of algebras give local splittings of a map of
modules is carried along isomorphisms of the source algebra and of its base. -/
theorem traceKernel_transport_projected_evaluation
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {A₀ B₀ A B S R : Sheaf J CommRingCat.{w}} [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (a₀ : A₀ ⟶ B₀) (a : A ⟶ B) (g : B ⟶ R) (r : S ⟶ R) (α : A ⟶ S)
    (b : B₀ ≅ B) (c : A₀ ≅ A) (hbc : a₀ ≫ b.hom = c.hom ≫ a)
    {M U V : SheafOfModules.{w} (ringCatSheaf R)} (i' : M ⟶ U) (q : U ⟶ V)
    (ι : ∀ L : Cᵒᵖ, M.val.obj L → S.obj.obj L)
    (E : ∀ L : Cᵒᵖ, B.obj.obj L → V.val.obj L)
    (hd : ∃ d : ∀ L : Cᵒᵖ, B.obj.obj L → S.obj.obj L → U.val.obj L,
      ∀ (V₀ : C) [HasWeakSheafify (J.over V₀) AddCommGrpCat.{w}]
        [(J.over V₀).WEqualsLocallyBijective AddCommGrpCat.{w}]
        [(J.over V₀).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})],
        let F := J.overPullback CommRingCat.{w} V₀
        ∀ (l : F.obj B ⟶ F.obj S),
        l ≫ F.map r = F.map g → F.map a ≫ l = F.map α →
        ∃ t : V.over V₀ ⟶ U.over V₀, t ≫ q.over V₀ = 𝟙 _ ∧
          ∀ (T : (Over V₀)ᵒᵖ) (x : B.obj.obj ((Over.forget V₀).op.obj T)),
            let L := (Over.forget V₀).op.obj T
            (t.val.app T).hom (E L x) = d L x (l.hom.app T x) ∧
            ∀ (y : S.obj.obj L) (m : M.val.obj L),
              @Sub.sub (S.obj.obj L) _ y (l.hom.app T x) = ι L m →
              d L x y - d L x (l.hom.app T x) = (i'.val.app L).hom m) :
    ∃ d : ∀ L : Cᵒᵖ, B₀.obj.obj L → S.obj.obj L → U.val.obj L,
      ∀ (V₀ : C) [HasWeakSheafify (J.over V₀) AddCommGrpCat.{w}]
        [(J.over V₀).WEqualsLocallyBijective AddCommGrpCat.{w}]
        [(J.over V₀).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})],
        let F := J.overPullback CommRingCat.{w} V₀
        ∀ (l : F.obj B₀ ⟶ F.obj S),
        l ≫ F.map r = F.map (b.hom ≫ g) → F.map a₀ ≫ l = F.map (c.hom ≫ α) →
        ∃ t : V.over V₀ ⟶ U.over V₀, t ≫ q.over V₀ = 𝟙 _ ∧
          ∀ (T : (Over V₀)ᵒᵖ) (x : B₀.obj.obj ((Over.forget V₀).op.obj T)),
            let L := (Over.forget V₀).op.obj T
            (t.val.app T).hom (E L (b.hom.hom.app L x)) = d L x (l.hom.app T x) ∧
            ∀ (y : S.obj.obj L) (m : M.val.obj L),
              @Sub.sub (S.obj.obj L) _ y (l.hom.app T x) = ι L m →
              d L x y - d L x (l.hom.app T x) = (i'.val.app L).hom m := by
  obtain ⟨d, hd⟩ := hd
  refine ⟨fun L x y => d L (b.hom.hom.app L x) y, ?_⟩
  dsimp only at hd ⊢
  intro V₀ _ _ _ l hl hal
  have h₁ : ((J.overPullback CommRingCat.{w} V₀).map b.inv ≫ l) ≫
      (J.overPullback CommRingCat.{w} V₀).map r =
        (J.overPullback CommRingCat.{w} V₀).map g := by
    rw [Category.assoc, hl, ← Functor.map_comp, Iso.inv_hom_id_assoc]
  have h₂ : (J.overPullback CommRingCat.{w} V₀).map a ≫
      (J.overPullback CommRingCat.{w} V₀).map b.inv ≫ l =
        (J.overPullback CommRingCat.{w} V₀).map α := by
    have hab : a ≫ b.inv = c.inv ≫ a₀ := by
      rw [Iso.comp_inv_eq, Category.assoc, hbc, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp_assoc, hab, Functor.map_comp_assoc, hal, ← Functor.map_comp,
      Iso.inv_hom_id_assoc]
  obtain ⟨t, ht, hT⟩ := hd V₀ _ h₁ h₂
  refine ⟨t, ht, fun T x => ?_⟩
  have hx : b.inv.hom.app ((Over.forget V₀).op.obj T)
      (b.hom.hom.app ((Over.forget V₀).op.obj T) x) = x :=
    congrArg (fun k : B₀ ⟶ B₀ => k.hom.app ((Over.forget V₀).op.obj T) x) b.hom_inv_id
  have hlx : ((J.overPullback CommRingCat.{w} V₀).map b.inv ≫ l).hom.app T
      (b.hom.hom.app ((Over.forget V₀).op.obj T) x) = l.hom.app T x :=
    congrArg (l.hom.app T) hx
  have h := hT T (b.hom.hom.app ((Over.forget V₀).op.obj T) x)
  rw [hlx] at h
  exact h

end HodgeAtoms.Stack
