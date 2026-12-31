module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

universe u

namespace HodgeAtoms.Stack

variable {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]

theorem unit_left_spec : ((algΓAlgSpecAdjunction (CommRingCat.of K)).unit.app
      ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K)))).left =
    (Spec (CommRingCat.of A)).toSpecΓ := by
  simp only [algΓAlgSpecAdjunction]
  rw [Adjunction.comp_unit_app]
  refine (Over.comp_left _ _).trans ?_
  refine (congrArg (fun k => _ ≫ k) (?_ : _ = 𝟙 _)).trans (Category.comp_id _)
  exact Spec.map_id _

/-- The ring map to global sections given by a point, over a free test scheme. -/
noncomputable def torusPointsHom (G : FGCommGrpCat.{u}) {T : Over (Spec (CommRingCat.of K))}
    (p : T ⟶ (DiagonalizableGroup.groupScheme K G).X) :
    CommRingCat.of (MonoidAlgebra K G) ⟶ Γ(T.left, ⊤) :=
  CommRingCat.ofHom (groupSchemePointsAlgΓMulEquiv G T p).ofConv.toRingHom

theorem pointsHom_left (G : FGCommGrpCat.{u}) {T : Over (Spec (CommRingCat.of K))}
    (p : T ⟶ (DiagonalizableGroup.groupScheme K G).X) :
    p.left ≫ eqToHom (groupScheme_X_left K G) =
      ((algΓAlgSpecAdjunction (CommRingCat.of K)).unit.app T).left ≫
        Spec.map (torusPointsHom G p) :=
  (groupSchemePointsAlgΓMulEquiv_apply_left_comp G p).trans
    ((congrArg Over.Hom.left
      (TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv_symm_apply
        (MonoidAlgebra K G) T (groupSchemePointsAlgΓMulEquiv G T p))).trans
    ((Over.comp_left _ _).trans
      (congrArg _ (TauCeti.CommHopfAlgCat.mapMulEquiv_left _))))

/-- Over an affine test scheme, the two descriptions of the points of a diagonalizable group
agree through `ΓSpecIso`. -/
theorem pointsHom_affine (G : FGCommGrpCat.{u})
    (q : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K)) ⟶
      (DiagonalizableGroup.groupScheme K G).X) :
    torusPointsHom G q ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom =
      CommRingCat.ofHom
        ((groupSchemePointsMulEquiv (R := K) (A := A) G q).ofConv :
          MonoidAlgebra K G →+* A) := by
  have key : ∀ (g : CommRingCat.of (MonoidAlgebra K G) ⟶ Γ(Spec (CommRingCat.of A), ⊤))
      (f : CommRingCat.of (MonoidAlgebra K G) ⟶ CommRingCat.of A),
      (Spec (CommRingCat.of A)).toSpecΓ ≫ Spec.map g = Spec.map f →
      g ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom = f := fun g f h => by
    apply Spec.map_injective
    rw [Spec.map_comp, SpecMap_ΓSpecIso_hom, h]
  refine key _ _ ?_
  have h := pointsHom_left G q
  rw [unit_left_spec] at h
  exact h.symm.trans ((groupSchemePointsMulEquiv_apply_left_comp G q).trans
    (TauCeti.CommHopfAlgCat.mapMulEquiv_left _))

/-- The ring map of a torus point sends a basis monomial to the value of the point's
algebra map at that monomial. -/
theorem torusPointsHom_apply_single (G : FGCommGrpCat.{u})
    {T : Over (Spec (CommRingCat.of K))}
    (p : T ⟶ (DiagonalizableGroup.groupScheme K G).X) (g : G) :
    (torusPointsHom G p).hom (MonoidAlgebra.single g 1) =
      (groupSchemePointsAlgΓMulEquiv G T p).ofConv (MonoidAlgebra.single g 1) := by
  rfl

/-- The points of the split torus over an arbitrary test scheme are tuples of global units,
naturally in the test scheme and compatibly with the description over affine test schemes. -/
theorem exists_splitTorusPoints (K σ : Type u) [CommRing K] [Finite σ] :
    ∃ χ : ∀ X : Over (Spec (CommRingCat.of K)),
        (X ⟶ (SplitTorus.groupScheme K σ).X) ≃* (σ → Γ(X.left, ⊤)ˣ),
      (∀ (X Y : Over (Spec (CommRingCat.of K))) (p : X ⟶ Y)
          (g : Y ⟶ (SplitTorus.groupScheme K σ).X) (i : σ),
        χ X (p ≫ g) i = Units.map p.left.appTop.hom.toMonoidHom (χ Y g i)) ∧
      (∀ (A : Type u) [CommRing A] [Algebra K A]
          (g : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K)) ⟶
            (SplitTorus.groupScheme K σ).X) (i : σ),
        (χ _ g i).val =
          (Scheme.ΓSpecIso (CommRingCat.of A)).inv
            (SplitTorus.schemePointsMulEquiv (R := K) (A := A) g i)) := by
  refine ⟨fun X => (schemePointsAlgΓMulEquiv (SplitTorus.characterGroup σ) X).trans
    freeAbelianCharEquiv, fun X Y p g i => ?_, fun A _ _ g i => ?_⟩
  · simp only [MulEquiv.trans_apply, schemePointsAlgΓMulEquiv_precomp]
    exact freeAbelianCharEquiv_comp _ _ i
  · rw [SplitTorus.schemePointsMulEquiv_apply_coe]
    have haff := ConcreteCategory.congr_hom
      (pointsHom_affine (SplitTorus.characterGroup σ) g)
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)
    refine (?_ : _ = (torusPointsHom (SplitTorus.characterGroup σ) g).hom
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)).trans ?_
    · rw [MulEquiv.trans_apply, freeAbelianCharEquiv_apply]
      exact schemePointsAlgΓMulEquiv_apply_coe _ _ _
    · exact ((Scheme.ΓSpecIso (CommRingCat.of A)).hom_inv_id_apply _).symm.trans
        (congrArg (Scheme.ΓSpecIso (CommRingCat.of A)).inv haff)

end HodgeAtoms.Stack
