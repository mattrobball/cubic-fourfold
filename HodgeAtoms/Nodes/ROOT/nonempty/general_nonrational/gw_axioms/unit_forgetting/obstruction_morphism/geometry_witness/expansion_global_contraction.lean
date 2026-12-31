module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_from_old_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_descent_local_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_descent_glue_hom
public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

open MarkedCurveSections

universe u v

/-- The local contractions of the expansion glue to a single map
on the descended total space, with the prescribed models on all charts. -/
@[blueprint "HodgeAtoms.Stack.expansion_global_contraction"]
theorem expansion_global_contraction {S : Scheme.{u}} {n : ℕ} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ S) (hf : Sieve.ofArrows U f ∈ Scheme.fppfTopology S)
    {W : Scheme.{u}ᵒᵖ ⥤ Type u} (w : W ⟶ yoneda.obj S)
    (Q : ∀ i, PointedPrestableFamily (U i) n)
    (p : ∀ i, yoneda.obj (Q i).total ⟶ W)
    (hQ : ∀ i, GenusZero (Q i).toBase)
    (hp : ∀ i, IsPullback (p i) (yoneda.map (Q i).toBase) w (yoneda.map (f i)))
    (m : Fin n → (yoneda.obj S ⟶ W))
    (hm : ∀ i l, yoneda.map ((Q i).marking l) ≫ p i = yoneda.map (f i) ≫ m l)
    (d : yoneda.obj S ⟶ W)
    (hd : d ≫ w = 𝟙 _) (hw : Presieve.IsSheaf Scheme.fppfTopology W) :
    ∃ (δ : ∀ i, U i ⟶ (Q i).total) (hδ : ∀ i, δ i ≫ (Q i).toBase = 𝟙 _)
      (F : ∀ i, PrestableMap (Q i).toBase (n + 1)),
      (∀ i, yoneda.map (δ i) ≫ p i = yoneda.map (f i) ≫ d) ∧
      (∀ i, GenusZero (F i).curve.toBase) ∧ (∀ i, (F i).IsStableMap) ∧
      (∀ i, (F i).curve.marking 0 ≫ (F i).map = δ i) ∧
      (∀ i (l : Fin n), (F i).curve.marking l.succ ≫ (F i).map = (Q i).marking l) ∧
      (∀ i, IsForgottenMarkFiberContraction (F i)
        (⟨Q i, 𝟙 _, Category.id_comp _⟩ : PrestableMap (Q i).toBase n) 0 (F i).map (F i).w) ∧
      (∀ i, extraMarkFiberDescription (Nat.succ_pos n)
        (PrestableMap.const (q := 𝟙 (U i)) (F i).curve (𝟙 _) (by simp))
        (PrestableMap.const (q := 𝟙 (U i)) (Q i) (𝟙 _) (by simp))
        (Iso.refl (U i)) (F i).map (F i).w (δ i) (hδ i)) ∧
    ∃ (M : Family (n + 1) S) (c : (familyOf M).space.left.obj ⟶ W)
      (a : ∀ i, (familyOf M).pullback (f i) ≅ MarkedCurveFamily.ofPointed (F i).curve),
      ∀ i, pullback.fst (familyOf M).space.hom.hom (yoneda.map (f i)) ≫ c =
        (a i).hom.1.left.hom ≫ yoneda.map (F i).map ≫ p i := by
  obtain ⟨δ, hδ, F, hδp, hF, sF, h0, hs, hc, hx, M, X, a, e, he⟩ :=
    expansion_from_old_charts f hf w Q p hQ hp m hm d hd
  let r := fun i => (a i).hom.1.left.hom ≫ yoneda.map (F i).map ≫ p i
  let v : ∀ i, pullback (familyOf M).space.hom.hom (yoneda.map (f i)) ⟶ W :=
    fun i => (familyHom (e i).hom).left.hom ≫ r i
  have H := expansion_descent_glue_hom f hf (familyOf M).space.hom.hom hw v
  have glue : ∃! c : (familyOf M).space.left.obj ⟶ W,
      ∀ i, pullback.fst (familyOf M).space.hom.hom (yoneda.map (f i)) ≫ c = v i := by
    apply H
    intro T i j g k eq x y hx hy hxy
    obtain ⟨z, hz, hze⟩ := he T (k ≫ f j) i j g k eq rfl
    exact expansion_descent_local_agreement f M X r e g k (k ≫ f j) eq rfl
      z hz hze x y hx hy hxy
  obtain ⟨c, h, -⟩ := glue
  let b (i : ι) : (familyOf M).pullback (f i) ≅ familyOf (X i) :=
    ((ShrinkHoms.inverse ((markedCurveFamilies (n + 1)).obj ⟨op (U i)⟩)).map (e i).hom).hom.iso
  refine ⟨δ, hδ, F, hδp, hF, sF, h0, hs, hc, hx, M, c, fun i => b i ≪≫ a i, fun i => ?_⟩
  exact (h i).trans (Category.assoc (familyHom (e i).hom).left.hom
    (a i).hom.1.left.hom (yoneda.map (F i).map ≫ p i)).symm

end HodgeAtoms.Stack
