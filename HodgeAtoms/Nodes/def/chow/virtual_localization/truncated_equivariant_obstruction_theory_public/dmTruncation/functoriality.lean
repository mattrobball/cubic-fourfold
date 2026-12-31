module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_truncated_projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation.api

/-!
# Functoriality of the pullback of a morphism to a truncated complex

The pullback `Lg^* E ⟶ τ^{≥-1} Lg^* L` of a morphism `E ⟶ τ^{≥-1} L` is natural in `E` and `L`, and
pulling back in two steps agrees with pulling back in one step.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

section Pointed

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  {P : A ⥤ A} (p : 𝟭 A ⟶ P) {Q : B ⥤ B} (q : 𝟭 B ⟶ Q) {R : C ⥤ C} (r : 𝟭 C ⟶ R)

/-- Pulling back a morphism to a truncated object is natural in the object before truncation. -/
theorem pointed_pullback_comp_map (G : A ⥤ B) {E L L' : A} (φ : E ⟶ P.obj L) (f : L ⟶ L')
    (t : G.obj E ⟶ Q.obj (G.obj L)) (t' : G.obj E ⟶ Q.obj (G.obj L'))
    [Mono (Q.map (G.map (p.app L')))]
    (ht : t ≫ Q.map (G.map (p.app L)) = G.map φ ≫ q.app (G.obj (P.obj L)))
    (ht' : t' ≫ Q.map (G.map (p.app L')) = G.map (φ ≫ P.map f) ≫ q.app (G.obj (P.obj L'))) :
    t' = t ≫ Q.map (G.map f) := by
  have hp : f ≫ p.app L' = p.app L ≫ P.map f := p.naturality f
  have hq : G.map (P.map f) ≫ q.app (G.obj (P.obj L')) =
      q.app (G.obj (P.obj L)) ≫ Q.map (G.map (P.map f)) := q.naturality (G.map (P.map f))
  rw [← cancel_mono (Q.map (G.map (p.app L'))), ht', Category.assoc, ← Q.map_comp, ← G.map_comp,
    hp, G.map_comp φ, G.map_comp (p.app L), Q.map_comp, reassoc_of% ht, Category.assoc, hq]

/-- If truncating before or after each of two functors gives the same truncation, so it does for
their composite. -/
theorem pointed_pullback_isIso (G : A ⥤ B) (H : B ⥤ C) (R : C ⥤ C) (L : A)
    (h₁ : IsIso (Q.map (G.map (p.app L)))) (h₂ : IsIso (R.map (H.map (q.app (G.obj L)))))
    (h₃ : IsIso (R.map (H.map (q.app (G.obj (P.obj L)))))) :
    IsIso (R.map (H.map (G.map (p.app L)))) := by
  have hq : G.map (p.app L) ≫ q.app (G.obj (P.obj L)) =
      q.app (G.obj L) ≫ Q.map (G.map (p.app L)) := q.naturality (G.map (p.app L))
  have h : IsIso (R.map (H.map (G.map (p.app L))) ≫ R.map (H.map (q.app (G.obj (P.obj L))))) := by
    rw [← R.map_comp, ← H.map_comp, hq, H.map_comp, R.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (R.map (H.map (q.app (G.obj (P.obj L)))))

/-- Pulling back a morphism to a truncated object in two steps agrees with pulling it back along
any functor with a map to the composite. -/
theorem pointed_pullback_comp (G : A ⥤ B) (H : B ⥤ C) (K : A ⥤ C) (θ : K ⟶ G ⋙ H)
    {E L : A} (φ : E ⟶ P.obj L) (t : G.obj E ⟶ Q.obj (G.obj L))
    (s : H.obj (G.obj E) ⟶ R.obj (H.obj (G.obj L))) (w : K.obj E ⟶ R.obj (K.obj L))
    [Mono (R.map (H.map (q.app (G.obj (P.obj L)))))] [Mono (R.map (H.map (G.map (p.app L))))]
    (ht : t ≫ Q.map (G.map (p.app L)) = G.map φ ≫ q.app (G.obj (P.obj L)))
    (hs : s ≫ R.map (H.map (q.app (G.obj L))) = H.map t ≫ r.app (H.obj (Q.obj (G.obj L))))
    (hw : w ≫ R.map (K.map (p.app L)) = K.map φ ≫ r.app (K.obj (P.obj L))) :
    θ.app E ≫ s = w ≫ R.map (θ.app L) := by
  have hq : G.map (p.app L) ≫ q.app (G.obj (P.obj L)) =
      q.app (G.obj L) ≫ Q.map (G.map (p.app L)) := q.naturality (G.map (p.app L))
  have hr : H.map (Q.map (G.map (p.app L))) ≫ r.app (H.obj (Q.obj (G.obj (P.obj L)))) =
      r.app (H.obj (Q.obj (G.obj L))) ≫ R.map (H.map (Q.map (G.map (p.app L)))) :=
    r.naturality (H.map (Q.map (G.map (p.app L))))
  have hr' : H.map (q.app (G.obj (P.obj L))) ≫ r.app (H.obj (Q.obj (G.obj (P.obj L)))) =
      r.app (H.obj (G.obj (P.obj L))) ≫ R.map (H.map (q.app (G.obj (P.obj L)))) :=
    r.naturality (H.map (q.app (G.obj (P.obj L))))
  have hs' : s ≫ R.map (H.map (G.map (p.app L))) =
      H.map (G.map φ) ≫ r.app (H.obj (G.obj (P.obj L))) := by
    rw [← cancel_mono (R.map (H.map (q.app (G.obj (P.obj L))))), Category.assoc, ← R.map_comp,
      ← H.map_comp, hq, H.map_comp, R.map_comp, reassoc_of% hs, ← hr, ← H.map_comp_assoc, ht,
      H.map_comp, Category.assoc, Category.assoc, hr']
  have hθp : K.map (p.app L) ≫ θ.app (P.obj L) = θ.app L ≫ H.map (G.map (p.app L)) :=
    θ.naturality (p.app L)
  have hθφ : K.map φ ≫ θ.app (P.obj L) = θ.app E ≫ H.map (G.map φ) := θ.naturality φ
  have hrθ : θ.app (P.obj L) ≫ r.app (H.obj (G.obj (P.obj L))) =
      r.app (K.obj (P.obj L)) ≫ R.map (θ.app (P.obj L)) := r.naturality (θ.app (P.obj L))
  rw [← cancel_mono (R.map (H.map (G.map (p.app L)))), Category.assoc, hs', Category.assoc,
    ← R.map_comp, ← hθp, R.map_comp, reassoc_of% hw, ← hrθ, reassoc_of% hθφ]

end Pointed

/-- The pullback of a composite with a morphism into the source. -/
theorem dmTruncatedPullback_comp_left {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {E' E L : DerivedCategory (DifferentialStackModules X)} (f : E' ⟶ E)
    (φ : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L) :
    dmTruncatedPullback g hX hY (f ≫ φ) =
      (dmStackDerivedPullback g hX hY).map f ≫ dmTruncatedPullback g hX hY φ := by
  have := dmDerivedPullbackTruncatedProjection g hX hY L (-1)
  refine (cancel_mono (((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE
    (-1)).map ((dmStackDerivedPullback g hX hY).map
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)))).mp ?_
  refine (dmTruncatedPullback_comp_map_truncGEπ g hX hY _).trans ?_
  refine ((congrArg (· ≫ _) (CategoryTheory.Functor.map_comp _ f φ)).trans
    (Category.assoc _ _ _)).trans ?_
  exact (congrArg (_ ≫ ·) (dmTruncatedPullback_comp_map_truncGEπ g hX hY φ).symm).trans
    (Category.assoc _ _ _).symm

/-- The pullback of a composite with the truncation of a morphism. -/
theorem dmTruncatedPullback_comp_map {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {E L L' : DerivedCategory (DifferentialStackModules X)}
    (φ : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L) (f : L ⟶ L') :
    dmTruncatedPullback g hX hY (φ ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map f) =
      dmTruncatedPullback g hX hY φ ≫
        ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).map
          ((dmStackDerivedPullback g hX hY).map f) := by
  have := dmDerivedPullbackTruncatedProjection g hX hY L' (-1)
  exact pointed_pullback_comp_map (DerivedCategory.TStructure.t.truncGEπ (-1))
    (DerivedCategory.TStructure.t.truncGEπ (-1)) (dmStackDerivedPullback g hX hY) φ f _ _
    (dmTruncatedPullback_comp_map_truncGEπ g hX hY φ)
    (dmTruncatedPullback_comp_map_truncGEπ g hX hY _)

/-- Pulling back a morphism to a truncated complex in two steps agrees with pulling it back in one
step, through any comparison of the one-step pullback with the two-step pullback. -/
theorem dmTruncatedPullback_comp_pullback {X Y Z : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (h : StackInGroupoids.Hom Z Y) (m : StackInGroupoids.Hom Z X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (θ : dmStackDerivedPullback m hX hZ ⟶
      dmStackDerivedPullback g hX hY ⋙ dmStackDerivedPullback h hY hZ)
    {E L : DerivedCategory (DifferentialStackModules X)}
    (φ : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L) :
    θ.app E ≫ dmTruncatedPullback h hY hZ (dmTruncatedPullback g hX hY φ) =
      dmTruncatedPullback m hX hZ φ ≫
        ((DerivedCategory.TStructure.t (C := DifferentialStackModules Z)).truncGE (-1)).map
          (θ.app L) := by
  have h₁ := dmDerivedPullbackTruncatedProjection h hY hZ
    ((dmStackDerivedPullback g hX hY).obj
      ((DerivedCategory.TStructure.t.truncGE (-1)).obj L)) (-1)
  have h₂ : IsIso (((DerivedCategory.TStructure.t (C := DifferentialStackModules Z)).truncGE
      (-1)).map ((dmStackDerivedPullback h hY hZ).map ((dmStackDerivedPullback g hX hY).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)))) :=
    pointed_pullback_isIso (DerivedCategory.TStructure.t.truncGEπ (-1))
      (DerivedCategory.TStructure.t.truncGEπ (-1)) _ _
      ((DerivedCategory.TStructure.t (C := DifferentialStackModules Z)).truncGE (-1)) L
      (dmDerivedPullbackTruncatedProjection g hX hY L (-1))
      (dmDerivedPullbackTruncatedProjection h hY hZ
        ((dmStackDerivedPullback g hX hY).obj L) (-1)) h₁
  exact pointed_pullback_comp (DerivedCategory.TStructure.t.truncGEπ (-1))
    (DerivedCategory.TStructure.t.truncGEπ (-1)) (DerivedCategory.TStructure.t.truncGEπ (-1))
    (dmStackDerivedPullback g hX hY) (dmStackDerivedPullback h hY hZ)
    (dmStackDerivedPullback m hX hZ) θ φ _ _ _
    (dmTruncatedPullback_comp_map_truncGEπ g hX hY φ)
    (dmTruncatedPullback_comp_map_truncGEπ h hY hZ _)
    (dmTruncatedPullback_comp_map_truncGEπ m hX hZ φ)

end HodgeAtoms
