module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic

public section

open CategoryTheory

namespace HodgeAtoms

universe v u

/-- The triangle identity for the adjoint of a map. -/
theorem adjunction_homEquiv_counit
    {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {X : C} {Y : D} (f : L.obj X ⟶ Y) :
    L.map (adj.homEquiv X Y f) ≫ adj.counit.app Y = f := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  have hnat := adj.counit.naturality f
  have hnat' : L.map (R.map f) ≫ adj.counit.app Y =
      adj.counit.app (L.obj X) ≫ f := by
    simpa only [Functor.comp_map, Functor.id_map] using hnat
  rw [hnat']
  exact adj.left_triangle_components_assoc X f

/-- Purely categorical identity comparing the composite square with the square for the composite
morphism. -/
theorem squareReindex_identity
    {A B C D E : Type*} [Category* A] [Category* B] [Category* C] [Category* D] [Category* E]
    {Lσ : A ⥤ B} {La : A ⥤ C} {Lj : C ⥤ D} {Lw : D ⥤ E}
    {Lk : B ⥤ D} {Lj' : C ⥤ E} {Lk' : B ⥤ E}
    {Lja : A ⥤ D} {Lkσ : A ⥤ D} {Lj'a : A ⥤ E} {Lwkσ : A ⥤ E}
    (γ : Lj ⋙ Lw ≅ Lj') (γk : Lk ⋙ Lw ≅ Lk')
    (α₁ : La ⋙ Lj ≅ Lσ ⋙ Lk) (α₂ : La ⋙ Lj' ≅ Lσ ⋙ Lk')
    (δja : La ⋙ Lj ≅ Lja) (δkσ : Lσ ⋙ Lk ≅ Lkσ)
    (δj'a : La ⋙ Lj' ≅ Lj'a) (δk'σ : Lσ ⋙ Lk' ≅ Lwkσ)
    (δw_ja : Lja ⋙ Lw ≅ Lj'a) (δw_kσ : Lkσ ⋙ Lw ≅ Lwkσ)
    (e1 : Lja ≅ Lkσ) (e2 : Lj'a ≅ Lwkσ)
    (hα₁ : ∀ X, α₁.hom.app X ≫ δkσ.hom.app X = δja.hom.app X ≫ e1.hom.app X)
    (hα₂ : ∀ X, α₂.hom.app X ≫ δk'σ.hom.app X = δj'a.hom.app X ≫ e2.hom.app X)
    (hassocK : ∀ X, γk.hom.app (Lσ.obj X) ≫ δk'σ.hom.app X =
      Lw.map (δkσ.hom.app X) ≫ δw_kσ.hom.app X)
    (hassocJ : ∀ X, γ.hom.app (La.obj X) ≫ δj'a.hom.app X =
      Lw.map (δja.hom.app X) ≫ δw_ja.hom.app X)
    (htrans : ∀ X, δw_ja.hom.app X ≫ e2.hom.app X =
      Lw.map (e1.hom.app X) ≫ δw_kσ.hom.app X)
    (X : A) :
    γ.inv.app (La.obj X) ≫ Lw.map (α₁.hom.app X) ≫ γk.hom.app (Lσ.obj X) =
      α₂.hom.app X := by
  apply (cancel_mono (δk'σ.hom.app X)).mp
  have hgroup :
      Lw.map (α₁.hom.app X) ≫ Lw.map (δkσ.hom.app X) ≫ δw_kσ.hom.app X =
        Lw.map (α₁.hom.app X ≫ δkσ.hom.app X) ≫ δw_kσ.hom.app X := by
    rw [show Lw.map (α₁.hom.app X) ≫ Lw.map (δkσ.hom.app X) ≫ δw_kσ.hom.app X =
        (Lw.map (α₁.hom.app X) ≫ Lw.map (δkσ.hom.app X)) ≫ δw_kσ.hom.app X by
      rw [Category.assoc]]
    rw [show Lw.map (α₁.hom.app X) ≫ Lw.map (δkσ.hom.app X) =
        Lw.map (α₁.hom.app X ≫ δkσ.hom.app X) by rw [← Functor.map_comp]]
  calc
    (γ.inv.app (La.obj X) ≫ Lw.map (α₁.hom.app X) ≫ γk.hom.app (Lσ.obj X)) ≫
        δk'σ.hom.app X
      = γ.inv.app (La.obj X) ≫ Lw.map (α₁.hom.app X) ≫
          (γk.hom.app (Lσ.obj X) ≫ δk'σ.hom.app X) := by
        simp only [Category.assoc]
    _ = γ.inv.app (La.obj X) ≫ Lw.map (α₁.hom.app X) ≫
          Lw.map (δkσ.hom.app X) ≫ δw_kσ.hom.app X := by
        rw [hassocK X]
    _ = γ.inv.app (La.obj X) ≫
          Lw.map (α₁.hom.app X ≫ δkσ.hom.app X) ≫ δw_kσ.hom.app X := by
        rw [hgroup]
    _ = γ.inv.app (La.obj X) ≫
          Lw.map (δja.hom.app X ≫ e1.hom.app X) ≫ δw_kσ.hom.app X := by
        rw [hα₁ X]
    _ = γ.inv.app (La.obj X) ≫ Lw.map (δja.hom.app X) ≫
          Lw.map (e1.hom.app X) ≫ δw_kσ.hom.app X := by
        rw [Functor.map_comp]
        simp only [Category.assoc]
    _ = γ.inv.app (La.obj X) ≫ Lw.map (δja.hom.app X) ≫
          δw_ja.hom.app X ≫ e2.hom.app X := by
        rw [show Lw.map (e1.hom.app X) ≫ δw_kσ.hom.app X =
          δw_ja.hom.app X ≫ e2.hom.app X from (htrans X).symm]
    _ = (γ.inv.app (La.obj X) ≫ Lw.map (δja.hom.app X) ≫ δw_ja.hom.app X) ≫
          e2.hom.app X := by
        simp only [Category.assoc]
    _ = δj'a.hom.app X ≫ e2.hom.app X := by
        rw [show γ.inv.app (La.obj X) ≫ Lw.map (δja.hom.app X) ≫ δw_ja.hom.app X =
          γ.inv.app (La.obj X) ≫ (Lw.map (δja.hom.app X) ≫ δw_ja.hom.app X) by
          simp only [Category.assoc]]
        rw [← hassocJ X]
        rw [show γ.inv.app (La.obj X) ≫ (γ.hom.app (La.obj X) ≫ δj'a.hom.app X) =
          (γ.inv.app (La.obj X) ≫ γ.hom.app (La.obj X)) ≫ δj'a.hom.app X by
          simp only [Category.assoc]]
        rw [Iso.inv_hom_id_app γ (La.obj X), Category.id_comp]
    _ = α₂.hom.app X ≫ δk'σ.hom.app X := by
        exact (hα₂ X).symm

/-- The base-change comparison is unchanged by reindexing the affine model along an isomorphism. -/
theorem directImageBaseChange_reindex_core
    {A B C D E : Type*} [Category* A] [Category* B] [Category* C] [Category* D] [Category* E]
    {Lσ : A ⥤ B} {Rσ : B ⥤ A} (adjσ : Lσ ⊣ Rσ)
    {La : A ⥤ C}
    {Lj : C ⥤ D} {Rj : D ⥤ C} (adjj : Lj ⊣ Rj)
    {Lj' : C ⥤ E} {Rj' : E ⥤ C} (adjj' : Lj' ⊣ Rj')
    {Lw : D ⥤ E} {Rw : E ⥤ D} (adjw : Lw ⊣ Rw)
    {Lk : B ⥤ D} {Lk' : B ⥤ E}
    (α₁ : La ⋙ Lj ≅ Lσ ⋙ Lk) (α₂ : La ⋙ Lj' ≅ Lσ ⋙ Lk')
    (γ : Lj ⋙ Lw ≅ Lj') (γk : Lk ⋙ Lw ≅ Lk')
    (cwj : Rj' ≅ Rw ⋙ Rj)
    {M : B} {N : D} {N' : E}
    (pull_k : Lk.obj M ⟶ N) (pull_k' : Lk'.obj M ⟶ N')
    (pull_w : Lw.obj N ⟶ N') (u_w : N ⟶ Rw.obj N')
    (d1 : La.obj (Rσ.obj M) ⟶ Rj.obj (Lk.obj M))
    (d2 : La.obj (Rσ.obj M) ⟶ Rj'.obj (Lk'.obj M))
    (hBC1 : Lj.map d1 ≫ adjj.counit.app (Lk.obj M) =
      α₁.hom.app (Rσ.obj M) ≫ Lk.map (adjσ.counit.app M))
    (hBC2 : Lj'.map d2 ≫ adjj'.counit.app (Lk'.obj M) =
      α₂.hom.app (Rσ.obj M) ≫ Lk'.map (adjσ.counit.app M))
    (hcomp : Lj'.map (cwj.inv.app N') ≫ adjj'.counit.app N' =
      γ.inv.app (Rj.obj (Rw.obj N')) ≫
        Lw.map (adjj.counit.app (Rw.obj N')) ≫ adjw.counit.app N')
    (hpull : Lw.map pull_k ≫ pull_w = γk.hom.app M ≫ pull_k')
    (hu_w : Lw.map u_w ≫ adjw.counit.app N' = pull_w)
    (hIsoId : γ.inv.app (La.obj (Rσ.obj M)) ≫
      Lw.map (α₁.hom.app (Rσ.obj M)) ≫
      γk.hom.app (Lσ.obj (Rσ.obj M)) = α₂.hom.app (Rσ.obj M)) :
    d1 ≫ Rj.map pull_k ≫ Rj.map u_w ≫ cwj.inv.app N' =
      d2 ≫ Rj'.map pull_k' := by
  have hnatγu : Lj'.map (Rj.map u_w) ≫ γ.inv.app (Rj.obj (Rw.obj N')) =
      γ.inv.app (Rj.obj N) ≫ Lw.map (Lj.map (Rj.map u_w)) := by
    simpa only [Functor.comp_map] using γ.inv.naturality (Rj.map u_w)
  have hnatcj_u : Lj.map (Rj.map u_w) ≫ adjj.counit.app (Rw.obj N') =
      adjj.counit.app N ≫ u_w := by
    simpa only [Functor.comp_map, Functor.id_map] using
      adjj.counit.naturality u_w
  have hnatγk : Lj'.map (Rj.map pull_k) ≫ γ.inv.app (Rj.obj N) =
      γ.inv.app (Rj.obj (Lk.obj M)) ≫
        Lw.map (Lj.map (Rj.map pull_k)) := by
    simpa only [Functor.comp_map] using γ.inv.naturality (Rj.map pull_k)
  have hnatcj_k : Lj.map (Rj.map pull_k) ≫ adjj.counit.app N =
      adjj.counit.app (Lk.obj M) ≫ pull_k := by
    simpa only [Functor.comp_map, Functor.id_map] using
      adjj.counit.naturality pull_k
  have hnatγd1 : Lj'.map d1 ≫ γ.inv.app (Rj.obj (Lk.obj M)) =
      γ.inv.app (La.obj (Rσ.obj M)) ≫ Lw.map (Lj.map d1) := by
    simpa only [Functor.comp_map] using γ.inv.naturality d1
  have hnatγk_counit : Lw.map (Lk.map (adjσ.counit.app M)) ≫ γk.hom.app M =
      γk.hom.app (Lσ.obj (Rσ.obj M)) ≫ Lk'.map (adjσ.counit.app M) := by
    have h := γk.hom.naturality (adjσ.counit.app M)
    simpa only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] using h
  have hR : Lj'.map (d2 ≫ Rj'.map pull_k') ≫ adjj'.counit.app N' =
      α₂.hom.app (Rσ.obj M) ≫ Lk'.map (adjσ.counit.app M) ≫ pull_k' := by
    have hnat : Lj'.map (Rj'.map pull_k') ≫ adjj'.counit.app N' =
        adjj'.counit.app (Lk'.obj M) ≫ pull_k' := by
      simpa only [Functor.comp_map, Functor.id_map] using adjj'.counit.naturality pull_k'
    calc
      Lj'.map (d2 ≫ Rj'.map pull_k') ≫ adjj'.counit.app N'
        = Lj'.map d2 ≫ (Lj'.map (Rj'.map pull_k') ≫ adjj'.counit.app N') := by
          simp only [Functor.map_comp, Category.assoc]
      _ = Lj'.map d2 ≫ (adjj'.counit.app (Lk'.obj M) ≫ pull_k') := by rw [hnat]
      _ = (Lj'.map d2 ≫ adjj'.counit.app (Lk'.obj M)) ≫ pull_k' := by
          simp only [Category.assoc]
      _ = (α₂.hom.app (Rσ.obj M) ≫ Lk'.map (adjσ.counit.app M)) ≫ pull_k' := by
          rw [hBC2]
      _ = α₂.hom.app (Rσ.obj M) ≫ Lk'.map (adjσ.counit.app M) ≫ pull_k' := by
          simp only [Category.assoc]
  let X0 : A := Rσ.obj M
  have hL' : γ.inv.app (La.obj X0) ≫
        Lw.map (α₁.hom.app X0 ≫ Lk.map (adjσ.counit.app M)) ≫
        γk.hom.app M ≫ pull_k' =
      α₂.hom.app X0 ≫ Lk'.map (adjσ.counit.app M) ≫ pull_k' := by
    calc
      γ.inv.app (La.obj X0) ≫
          Lw.map (α₁.hom.app X0 ≫ Lk.map (adjσ.counit.app M)) ≫
          γk.hom.app M ≫ pull_k'
        = γ.inv.app (La.obj X0) ≫
            (Lw.map (α₁.hom.app X0) ≫ Lw.map (Lk.map (adjσ.counit.app M))) ≫
            γk.hom.app M ≫ pull_k' := by rw [Functor.map_comp]
      _ = γ.inv.app (La.obj X0) ≫ Lw.map (α₁.hom.app X0) ≫
            (Lw.map (Lk.map (adjσ.counit.app M)) ≫ γk.hom.app M) ≫ pull_k' := by
          simp only [Category.assoc]
      _ = γ.inv.app (La.obj X0) ≫ Lw.map (α₁.hom.app X0) ≫
            (γk.hom.app (Lσ.obj X0) ≫ Lk'.map (adjσ.counit.app M)) ≫ pull_k' := by
          rw [hnatγk_counit]
      _ = (γ.inv.app (La.obj X0) ≫ Lw.map (α₁.hom.app X0) ≫
            γk.hom.app (Lσ.obj X0)) ≫
            Lk'.map (adjσ.counit.app M) ≫ pull_k' := by
          simp only [Category.assoc]
      _ = α₂.hom.app X0 ≫ Lk'.map (adjσ.counit.app M) ≫ pull_k' := by
          rw [hIsoId]
  have hL : Lj'.map (d1 ≫ Rj.map pull_k ≫ Rj.map u_w ≫ cwj.inv.app N') ≫
        adjj'.counit.app N' =
      γ.inv.app (La.obj X0) ≫
        Lw.map (α₁.hom.app X0 ≫ Lk.map (adjσ.counit.app M)) ≫
        γk.hom.app M ≫ pull_k' := by
    calc
      Lj'.map (d1 ≫ Rj.map pull_k ≫ Rj.map u_w ≫ cwj.inv.app N') ≫
          adjj'.counit.app N'
        = Lj'.map d1 ≫ Lj'.map (Rj.map pull_k) ≫ Lj'.map (Rj.map u_w) ≫
            Lj'.map (cwj.inv.app N') ≫ adjj'.counit.app N' := by
          simp only [Functor.map_comp, Category.assoc]
      _ = Lj'.map d1 ≫ Lj'.map (Rj.map pull_k) ≫ Lj'.map (Rj.map u_w) ≫
            γ.inv.app (Rj.obj (Rw.obj N')) ≫
            Lw.map (adjj.counit.app (Rw.obj N')) ≫ adjw.counit.app N' := by
          rw [hcomp]
      _ = Lj'.map d1 ≫ Lj'.map (Rj.map pull_k) ≫
            (Lj'.map (Rj.map u_w) ≫ γ.inv.app (Rj.obj (Rw.obj N'))) ≫
            Lw.map (adjj.counit.app (Rw.obj N')) ≫ adjw.counit.app N' := by
          simp only [Category.assoc]
      _ = Lj'.map d1 ≫ Lj'.map (Rj.map pull_k) ≫ γ.inv.app (Rj.obj N) ≫
            Lw.map (Lj.map (Rj.map u_w)) ≫
            Lw.map (adjj.counit.app (Rw.obj N')) ≫ adjw.counit.app N' := by
          rw [hnatγu]
          simp only [Category.assoc]
      _ = Lj'.map d1 ≫ Lj'.map (Rj.map pull_k) ≫ γ.inv.app (Rj.obj N) ≫
            Lw.map (Lj.map (Rj.map u_w) ≫ adjj.counit.app (Rw.obj N')) ≫
            adjw.counit.app N' := by
          rw [show Lw.map (Lj.map (Rj.map u_w)) ≫
              Lw.map (adjj.counit.app (Rw.obj N')) ≫ adjw.counit.app N' =
              Lw.map (Lj.map (Rj.map u_w) ≫ adjj.counit.app (Rw.obj N')) ≫
              adjw.counit.app N' by
            calc Lw.map (Lj.map (Rj.map u_w)) ≫
                  Lw.map (adjj.counit.app (Rw.obj N')) ≫ adjw.counit.app N'
                = (Lw.map (Lj.map (Rj.map u_w)) ≫
                    Lw.map (adjj.counit.app (Rw.obj N'))) ≫ adjw.counit.app N' := by
                    rw [Category.assoc]
              _ = Lw.map (Lj.map (Rj.map u_w) ≫ adjj.counit.app (Rw.obj N')) ≫
                    adjw.counit.app N' := by
                    rw [show Lw.map (Lj.map (Rj.map u_w)) ≫
                        Lw.map (adjj.counit.app (Rw.obj N')) =
                        Lw.map (Lj.map (Rj.map u_w) ≫ adjj.counit.app (Rw.obj N')) by
                      rw [← Functor.map_comp]]]
      _ = Lj'.map d1 ≫ Lj'.map (Rj.map pull_k) ≫ γ.inv.app (Rj.obj N) ≫
            Lw.map (adjj.counit.app N ≫ u_w) ≫ adjw.counit.app N' := by
          rw [hnatcj_u]
      _ = Lj'.map d1 ≫ Lj'.map (Rj.map pull_k) ≫ γ.inv.app (Rj.obj N) ≫
            Lw.map (adjj.counit.app N) ≫ Lw.map u_w ≫ adjw.counit.app N' := by
          rw [Functor.map_comp]
          simp only [Category.assoc]
      _ = Lj'.map d1 ≫ Lj'.map (Rj.map pull_k) ≫ γ.inv.app (Rj.obj N) ≫
            Lw.map (adjj.counit.app N) ≫ pull_w := by
          rw [show Lw.map u_w ≫ adjw.counit.app N' = pull_w from hu_w]
      _ = Lj'.map d1 ≫ (Lj'.map (Rj.map pull_k) ≫ γ.inv.app (Rj.obj N)) ≫
            Lw.map (adjj.counit.app N) ≫ pull_w := by
          simp only [Category.assoc]
      _ = Lj'.map d1 ≫
            (γ.inv.app (Rj.obj (Lk.obj M)) ≫ Lw.map (Lj.map (Rj.map pull_k))) ≫
            Lw.map (adjj.counit.app N) ≫ pull_w := by
          rw [hnatγk]
      _ = Lj'.map d1 ≫ γ.inv.app (Rj.obj (Lk.obj M)) ≫
            Lw.map (Lj.map (Rj.map pull_k) ≫ adjj.counit.app N) ≫ pull_w := by
          simp only [Category.assoc]
          rw [show Lw.map (Lj.map (Rj.map pull_k)) ≫
              Lw.map (adjj.counit.app N) ≫ pull_w =
              Lw.map (Lj.map (Rj.map pull_k) ≫ adjj.counit.app N) ≫ pull_w by
            calc Lw.map (Lj.map (Rj.map pull_k)) ≫
                  Lw.map (adjj.counit.app N) ≫ pull_w
                = (Lw.map (Lj.map (Rj.map pull_k)) ≫
                    Lw.map (adjj.counit.app N)) ≫ pull_w := by
                    rw [Category.assoc]
              _ = Lw.map (Lj.map (Rj.map pull_k) ≫ adjj.counit.app N) ≫ pull_w := by
                    rw [show Lw.map (Lj.map (Rj.map pull_k)) ≫
                        Lw.map (adjj.counit.app N) =
                        Lw.map (Lj.map (Rj.map pull_k) ≫ adjj.counit.app N) by
                      rw [← Functor.map_comp]]]
      _ = Lj'.map d1 ≫ γ.inv.app (Rj.obj (Lk.obj M)) ≫
            Lw.map (adjj.counit.app (Lk.obj M) ≫ pull_k) ≫ pull_w := by
          rw [hnatcj_k]
      _ = Lj'.map d1 ≫ γ.inv.app (Rj.obj (Lk.obj M)) ≫
            Lw.map (adjj.counit.app (Lk.obj M)) ≫ Lw.map pull_k ≫ pull_w := by
          rw [Functor.map_comp]
          simp only [Category.assoc]
      _ = Lj'.map d1 ≫ γ.inv.app (Rj.obj (Lk.obj M)) ≫
            Lw.map (adjj.counit.app (Lk.obj M)) ≫ γk.hom.app M ≫ pull_k' := by
          rw [hpull]
      _ = (Lj'.map d1 ≫ γ.inv.app (Rj.obj (Lk.obj M))) ≫
            Lw.map (adjj.counit.app (Lk.obj M)) ≫ γk.hom.app M ≫ pull_k' := by
          simp only [Category.assoc]
      _ = (γ.inv.app (La.obj X0) ≫ Lw.map (Lj.map d1)) ≫
            Lw.map (adjj.counit.app (Lk.obj M)) ≫ γk.hom.app M ≫ pull_k' := by
          rw [hnatγd1]
      _ = γ.inv.app (La.obj X0) ≫
            Lw.map (Lj.map d1 ≫ adjj.counit.app (Lk.obj M)) ≫
            γk.hom.app M ≫ pull_k' := by
          simp only [Category.assoc]
          rw [show Lw.map (Lj.map d1) ≫
              Lw.map (adjj.counit.app (Lk.obj M)) ≫ γk.hom.app M ≫ pull_k' =
              Lw.map (Lj.map d1 ≫ adjj.counit.app (Lk.obj M)) ≫
                γk.hom.app M ≫ pull_k' by
            calc Lw.map (Lj.map d1) ≫
                  Lw.map (adjj.counit.app (Lk.obj M)) ≫ γk.hom.app M ≫ pull_k'
                = (Lw.map (Lj.map d1) ≫
                    Lw.map (adjj.counit.app (Lk.obj M))) ≫
                    γk.hom.app M ≫ pull_k' := by
                    rw [Category.assoc]
              _ = Lw.map (Lj.map d1 ≫ adjj.counit.app (Lk.obj M)) ≫
                    γk.hom.app M ≫ pull_k' := by
                    rw [show Lw.map (Lj.map d1) ≫
                        Lw.map (adjj.counit.app (Lk.obj M)) =
                        Lw.map (Lj.map d1 ≫ adjj.counit.app (Lk.obj M)) by
                      rw [← Functor.map_comp]]]
      _ = γ.inv.app (La.obj X0) ≫
            Lw.map (α₁.hom.app X0 ≫ Lk.map (adjσ.counit.app M)) ≫
            γk.hom.app M ≫ pull_k' := by
          rw [hBC1]
  apply (adjj'.homEquiv (La.obj (Rσ.obj M)) N').symm.injective
  rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply]
  rw [hL, hL', hR]

/-- Pure category algebra for the square reindexing coherence. -/
theorem squareReindexAlgebra {C : Type*} [Category* C]
    {S0 Y0 S1 S2 S3 S4 S5 F0 : C}
    (g : S0 ⟶ Y0) (u : Y0 ⟶ S2) (t2 : S2 ⟶ S3) (vi : S3 ⟶ F0)
    (x : S0 ⟶ S1) (t1w : S1 ⟶ S4) (vkw : S4 ⟶ S5) (gk : S5 ⟶ F0)
    (cj : S1 ⟶ S2) (ckHom : S4 ⟶ S3) (invγ : Y0 ⟶ S0)
    (h1 : g ≫ u = x ≫ cj)
    (h2 : cj ≫ t2 = t1w ≫ ckHom)
    (h3 : vkw ≫ gk = ckHom ≫ vi)
    (hinv : invγ ≫ g = 𝟙 Y0) :
    invγ ≫ x ≫ t1w ≫ vkw ≫ gk = u ≫ t2 ≫ vi := by
  have hkey : x ≫ t1w ≫ vkw ≫ gk = g ≫ u ≫ t2 ≫ vi := by
    calc x ≫ t1w ≫ vkw ≫ gk
        = x ≫ t1w ≫ (vkw ≫ gk) := by simp only [Category.assoc]
      _ = x ≫ t1w ≫ (ckHom ≫ vi) := by rw [h3]
      _ = x ≫ (t1w ≫ ckHom) ≫ vi := by simp only [Category.assoc]
      _ = x ≫ (cj ≫ t2) ≫ vi := by rw [← h2]
      _ = (x ≫ cj) ≫ t2 ≫ vi := by simp only [Category.assoc]
      _ = (g ≫ u) ≫ t2 ≫ vi := by rw [← h1]
      _ = g ≫ u ≫ t2 ≫ vi := by simp only [Category.assoc]
  calc invγ ≫ x ≫ t1w ≫ vkw ≫ gk
      = invγ ≫ (x ≫ t1w ≫ vkw ≫ gk) := by simp only [Category.assoc]
    _ = invγ ≫ (g ≫ u ≫ t2 ≫ vi) := by rw [hkey]
    _ = (invγ ≫ g) ≫ (u ≫ t2 ≫ vi) := by simp only [Category.assoc]
    _ = u ≫ t2 ≫ vi := by rw [hinv, Category.id_comp]

end HodgeAtoms
