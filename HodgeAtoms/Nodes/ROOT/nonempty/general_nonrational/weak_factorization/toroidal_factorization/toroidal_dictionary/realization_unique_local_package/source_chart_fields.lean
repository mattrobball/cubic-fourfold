module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# The chart on the source of a pullback of a toric subdivision morphism

Let `f : W' ⟶ W` be, over an open `V` of `W`, the pullback of the toric morphism of a subdivision
times a split torus along an étale morphism from `V`. Then the second projection is a toroidal
chart on `f⁻¹(V)`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A morphism isomorphic over `V` to the first projection of a pullback is a pullback. -/
theorem isPullback_of_overMk_iso {V P Z B : Scheme.{0}} (g : P ⟶ V) (a : V ⟶ B) (π : Z ⟶ B)
    (e : Over.mk g ≅ Over.mk (pullback.fst a π)) :
    IsPullback g (e.hom.left ≫ pullback.snd a π) a π := by
  refine IsPullback.of_iso (IsPullback.of_hasPullback a π)
    ((Over.forget _).mapIso e).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · have := Over.w e.inv
    simpa using this.symm
  · have := congrArg (fun k => k.left) e.inv_hom_id
    simp only [Over.comp_left, Over.id_left] at this
    simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Functor.mapIso_inv, Over.forget_map]
    rw [← Category.assoc, this]
    exact (Category.id_comp _).symm
  · simp
  · simp

/-- Let `f : W' ⟶ W` be, over the open `V`, the pullback of the toric morphism of `Δ` at `c` times a
split torus along an étale morphism `a` over `Spec ℂ`, and let `U` be the locus in `V` where all
affine coordinates are nonzero. For a toric variety `Y` identified with the product of the toric
scheme of `Δ` at `c` and the torus, so that its dense torus is the locus of nonzero coordinates, the
second projection `f⁻¹(V) ⟶ Y` is an étale morphism over `Spec ℂ` for which the dense torus of `Y`
pulls back to `f⁻¹(U)`. -/
theorem sourceChart_fields {K : ConeComplex.{0}} {Δ : K.Subdivision} {c : K.Cell}
    [Fintype (K.rays c)] {W W' : Over 𝐒} {f : W' ⟶ W} {U V : W.left.Opens} {m : ℕ}
    {a : V.toScheme ⟶ (𝔸(K.rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left} [Etale a]
    (ha : a ≫ (𝔸(K.rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).hom = V.ι ≫ W.hom)
    (hU : ∀ x : V.toScheme, V.ι x ∈ U ↔ ∀ r, (a ≫ (fst (𝔸(K.rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left) x ∉
      (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
    {q : (f.left ⁻¹ᵁ V).toScheme ⟶
      ((Δ.fan c).algebraicRealization.asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left}
    (hq : IsPullback (f.left ∣_ V) q a (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left)
    {Y : ToricVarietyOver 𝐒}
    (θ : Y.X ≅ (Δ.fan c).algebraicRealization.asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X)
    (hY : ∀ y : Y.X.left, y ∈ Set.range Y.embedding.left ↔
      ∀ r, (Δ.toricMap c).left ((θ.hom ≫ fst _ _).left y) ∉
        (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) :
    (q ≫ θ.inv.left) ≫ Y.X.hom = (f.left ⁻¹ᵁ V).ι ≫ W'.hom ∧ Etale (q ≫ θ.inv.left) ∧
      ∀ x : (f.left ⁻¹ᵁ V).toScheme, (f.left ⁻¹ᵁ V).ι x ∈ f.left ⁻¹ᵁ U ↔
        (q ≫ θ.inv.left) x ∈ Set.range Y.embedding.left := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · have h1 := Over.w θ.inv
    have h2 := Over.w (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X)
    calc (q ≫ θ.inv.left) ≫ Y.X.hom = q ≫ θ.inv.left ≫ Y.X.hom := Category.assoc _ _ _
      _ = q ≫ (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left ≫
          (𝔸(K.rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).hom :=
        congrArg (q ≫ ·) (h1.trans h2.symm)
      _ = (f.left ∣_ V) ≫ a ≫
          (𝔸(K.rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).hom := by
        rw [← Category.assoc, ← hq.w, Category.assoc]
      _ = (f.left ⁻¹ᵁ V).ι ≫ W'.hom := by
        rw [ha, ← Category.assoc, morphismRestrict_ι, Category.assoc, Over.w f]
  · have h1 : Etale q := MorphismProperty.of_isPullback hq ‹Etale a›
    have : IsIso θ.inv.left := ((Over.forget _).mapIso θ).isIso_inv
    infer_instance
  · have h1 : f.left ((f.left ⁻¹ᵁ V).ι x) = V.ι ((f.left ∣_ V) x) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
    have h2 : (a ≫ (fst (𝔸(K.rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left)
          ((f.left ∣_ V) x) =
        (Δ.toricMap c).left ((θ.hom ≫ fst _ _).left ((q ≫ θ.inv.left) x)) := by
      have e1 : (f.left ∣_ V) ≫ a ≫
          (fst (𝔸(K.rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left =
          (q ≫ θ.inv.left) ≫ (θ.hom ≫ fst _ _).left ≫ (Δ.toricMap c).left := by
        have e2 : (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left ≫
              (fst (𝔸(K.rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left =
            (fst ((Δ.fan c).algebraicRealization.asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left ≫ (Δ.toricMap c).left :=
          (Over.comp_left _ _).symm.trans ((congrArg Over.Hom.left
            (whiskerRight_fst (Δ.toricMap c) (splitTorusOver 𝐒 (Fin m)).X)).trans (Over.comp_left _ _))
        have e3 : θ.inv.left ≫ θ.hom.left = 𝟙 _ := congrArg (fun k => k.left) θ.inv_hom_id
        rw [← Category.assoc, hq.w, Category.assoc, e2, Over.comp_left, Category.assoc,
          Category.assoc, reassoc_of% e3]
      exact congrArg (fun k : (f.left ⁻¹ᵁ V).toScheme ⟶ _ => k x) e1
    refine Iff.trans ?_ (hY _).symm
    refine (iff_of_eq (congrArg (· ∈ U) h1)).trans ((hU _).trans ?_)
    exact forall_congr' fun r => iff_of_eq (congrArg (· ∉ _) h2)

end HodgeAtoms
