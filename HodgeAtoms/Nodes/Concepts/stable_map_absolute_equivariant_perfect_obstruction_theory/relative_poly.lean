module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Map
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stage_lift

public noncomputable section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe u
set_option backward.isDefEq.respectTransparency false

/-- The change of base on standard augmented polynomial resolutions is the
stagewise polynomial map on sections. -/
theorem towerRelativePolynomialLift {C : Type u} [SmallCategory C]
    {A P R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ P) (b : P ⟶ R) :
    ∃ u₀ : presheafCotangentAugmentedStages (a ≫ b) ⟶
      presheafCotangentAugmentedStages b ⋙ Over.post (Under.map a),
      ∀ n (V : Cᵒᵖ) x, stageEquiv b V (n+1) ((u₀.app (op (SimplexCategory.mk n))).left.right.app V x) =
        TauCeti.PolynomialResolution.map
          (B := @CommAlgCat.of (A.obj V) _ (R.obj V) _ ((a ≫ b).app V).hom.toAlgebra)
          (C := @CommAlgCat.of (P.obj V) _ (R.obj V) _ (b.app V).hom.toAlgebra)
          (a.app V).hom (RingHom.id _) (n+1)
          (stageEquiv (a ≫ b) V (n+1) x) := by
  let F := Under.map a
  let I := Adjunction.adjunctionOfEquivLeft (homEquiv A) (homEquiv_natural A)
  let J := Adjunction.adjunctionOfEquivLeft (homEquiv P) (homEquiv_natural P)
  let G := I.toComonad
  let H := J.toComonad
  let U := forgetFunctor A
  let k : ∀ Y, U.obj (F.obj Y) ⟶ U.obj (F.obj (H.obj Y)) :=
    fun Y => J.unit.app ((forgetFunctor P).obj Y)
  have kn {Y Z} (g : Y ⟶ Z) : U.map (F.map g) ≫ k Z = k Y ≫ U.map (F.map (H.map g)) :=
    J.unit.naturality ((forgetFunctor P).map g)
  have ke (Y) : k Y ≫ U.map (F.map (H.ε.app Y)) = 𝟙 _ := J.right_triangle_components Y
  have kd (Y) : k Y ≫ k (H.obj Y) = k Y ≫ U.map (F.map (H.δ.app Y)) :=
    J.unit.naturality (J.unit.app ((forgetFunctor P).obj Y))
  obtain ⟨p, hp, hl, r, hr, he⟩ := adjunctionResolutionComparison_stages I H F k kn ke kd (Under.mk b)
  let u₀ : presheafCotangentAugmentedStages (a ≫ b) ⟶
      presheafCotangentAugmentedStages b ⋙ Over.post F := {
    app n := Over.homMk (r.app n) (hr n).symm
    naturality := fun _ _ θ => Over.OverMorphism.ext (r.naturality θ) }
  refine ⟨u₀, ?_⟩
  intro n V x
  let X := F.obj (Under.mk b)
  let Y := Under.mk b
  let B := @CommAlgCat.of (A.obj V) _ (R.obj V) _ ((a ≫ b).app V).hom.toAlgebra
  let B' := @CommAlgCat.of (P.obj V) _ (R.obj V) _ (b.app V).hom.toAlgebra
  let m := TauCeti.PolynomialResolution.map (B := B) (C := B') (a.app V).hom (RingHom.id _)
  have constants {σ τ σ' τ' : Type u} (e : σ ≃ τ) (e' : σ' ≃ τ')
      (k : τ → τ') (y : A.obj V) :
      (MvPolynomial.renameEquiv (P.obj V) e') (MvPolynomial.C ((a.app V).hom y)) =
      ((MvPolynomial.map (a.app V).hom).comp (MvPolynomial.rename k).toRingHom)
        ((MvPolynomial.renameEquiv (A.obj V) e) (MvPolynomial.C y)) := by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C, MvPolynomial.map_C]
  have h (j : ℕ) :
      (stageEquiv b V (j+1)).toRingHom.comp ((p (j+1)).right.app V).hom =
        (m (j+1)).comp (stageEquiv (a ≫ b) V (j+1)).toRingHom := by
    induction j with
    | zero =>
      apply MvPolynomial.ringHom_ext
      · intro y
        have hC := congrArg (fun z => z.app V y) (Under.w (p 1))
        change (p 1).right.app V (MvPolynomial.C y) = MvPolynomial.C (a.app V y) at hC
        change (MvPolynomial.renameEquiv (P.obj V) (RingEquiv.refl (R.obj V)).toEquiv)
            ((p 1).right.app V (MvPolynomial.C y)) =
          TauCeti.PolynomialResolution.map (B := B) (C := B') (a.app V).hom (RingHom.id _) 1
            ((MvPolynomial.renameEquiv (A.obj V) (RingEquiv.refl (R.obj V)).toEquiv) (MvPolynomial.C y))
        rw [hC, TauCeti.PolynomialResolution.map_stage_succ]
        exact constants _ _ _ y
      · intro y
        have hX := congrArg (fun z => z.app V y) (hl 0)
        rw [hp] at hX
        change (p 1).right.app V (MvPolynomial.X y) = MvPolynomial.X y at hX
        change (MvPolynomial.renameEquiv (P.obj V) (RingEquiv.refl (R.obj V)).toEquiv)
            ((p 1).right.app V (MvPolynomial.X y)) =
          TauCeti.PolynomialResolution.map (B := B) (C := B') (a.app V).hom (RingHom.id _) 1
            ((MvPolynomial.renameEquiv (A.obj V) (RingEquiv.refl (R.obj V)).toEquiv) (MvPolynomial.X y))
        rw [hX, TauCeti.PolynomialResolution.map_stage_succ]
        simp
        rfl
    | succ j ih =>
      apply MvPolynomial.ringHom_ext
      · intro y
        have hC := congrArg (fun z => z.app V y) (Under.w (p (j+2)))
        change (p (j+2)).right.app V (MvPolynomial.C y) = MvPolynomial.C (a.app V y) at hC
        change (MvPolynomial.renameEquiv (P.obj V) (stageEquiv b V (j+1)).toEquiv)
            ((p (j+2)).right.app V (MvPolynomial.C y)) =
          TauCeti.PolynomialResolution.map (B := B) (C := B') (a.app V).hom (RingHom.id _) (j+2)
            ((MvPolynomial.renameEquiv (A.obj V) (stageEquiv (a ≫ b) V (j+1)).toEquiv) (MvPolynomial.C y))
        rw [hC, TauCeti.PolynomialResolution.map_stage_succ]
        exact constants _ _ _ y
      · intro y
        have hX := congrArg (fun z => z.app V y) (hl (j+1))
        change (p (j+2)).right.app V (MvPolynomial.X y) =
          MvPolynomial.X ((p (j+1)).right.app V y) at hX
        change (MvPolynomial.renameEquiv (P.obj V) (stageEquiv b V (j+1)).toEquiv)
            ((p (j+2)).right.app V (MvPolynomial.X y)) =
          TauCeti.PolynomialResolution.map (B := B) (C := B') (a.app V).hom (RingHom.id _) (j+2)
            ((MvPolynomial.renameEquiv (A.obj V) (stageEquiv (a ≫ b) V (j+1)).toEquiv) (MvPolynomial.X y))
        rw [hX, TauCeti.PolynomialResolution.map_stage_succ]
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.renameEquiv_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
          MvPolynomial.rename_X, MvPolynomial.map_X]
        exact congrArg (MvPolynomial.X (R := P.obj V)) (DFunLike.congr_fun ih y)
  have key := RingHom.congr_fun (h n) x
  rw [← he] at key
  exact key

end HodgeAtoms.Stack
