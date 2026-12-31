module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.universal_pair
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.sum_basis
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_terminal

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The two coordinate projections of the universal polynomial section follow
from the projection equations for the chosen vectors. -/
theorem coneSpecialization_projectedLaw {X : StackInGroupoids.{0}} {hX : IsDeligneMumford X}
    {d : ℕ} (Q U : StackFiniteLocallyFreeModule X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d (stackFiniteLocallyFree_biprod Q U))
    {ι κ R : Type} [Fintype ι] [Fintype κ] [CommRing R]
    (z : X.toSchPseudofunctor.CoGrothendieck)
    (b : ι → Q.carrier.val.obj (op z)) (c : κ → U.carrier.val.obj (op z))
    (v : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial (ι ⊕ κ) R)))) V.total)
    (a : (map V.proj).obj (schemePointObject v) ⟶ z) :
    let L := stackFiniteLocallyFree_biprod Q U
    let p := stackFiniteLocallyFree_biprod_fst Q U
    let q := stackFiniteLocallyFree_biprod_snd Q U
    ∀ s : ι ⊕ κ → L.carrier.val.obj (op z),
      (∀ i, p.val.app (op z) (s (.inl i)) = b i ∧ q.val.app (op z) (s (.inl i)) = 0) →
      (∀ i, p.val.app (op z) (s (.inr i)) = 0 ∧ q.val.app (op z) (s (.inr i)) = c i) →
      (∀ {x : X.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base]
        (γ : x ⟶ (map V.proj).obj (schemePointObject v)),
        L.carrier.val.map γ.op (V.universal.1 (op (schemePointObject v))) =
          -(∑ i, γ.base.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i)) •
            (show L.carrier.val.obj (op x) from L.carrier.val.map (γ ≫ a).op (s i)))) →
      ∀ {x : X.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base]
        (γ : x ⟶ (map V.proj).obj (schemePointObject v)),
        let r := fun i => γ.base.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i))
        let w := L.carrier.val.map γ.op (V.universal.1 (op (schemePointObject v)))
        p.val.app (op x) w =
          -(∑ i, r (.inl i) • (show Q.carrier.val.obj (op x) from Q.carrier.val.map (γ ≫ a).op (b i))) ∧
        q.val.app (op x) w =
          -(∑ i, r (.inr i) • (show U.carrier.val.obj (op x) from U.carrier.val.map (γ ≫ a).op (c i))) := by
  intro L p q s hl hr ev x hx γ r w
  have hw : w = -(∑ i, r i • (show L.carrier.val.obj (op x) from L.carrier.val.map (γ ≫ a).op (s i))) := ev γ
  rw [hw]
  obtain ⟨e, hp, hq, nat, _⟩ := stackFiniteLocallyFree_biprod_sections_equiv Q U
  have h₁ (i) : e (op z) (s (.inl i)) = (b i, 0) := Prod.ext ((hp _ _).trans (hl i).1) ((hq _ _).trans (hl i).2)
  have h₂ (i) : e (op z) (s (.inr i)) = (0, c i) := Prod.ext ((hp _ _).trans (hr i).1) ((hq _ _).trans (hr i).2)
  dsimp only [p, q, L]
  simp only [map_neg, map_sum, map_smul]
  simp only [Fintype.sum_sum_type, ← hp, ← hq, nat, h₁, h₂,
    map_zero, smul_zero, Finset.sum_const_zero, zero_add, add_zero, and_self]

end HodgeAtoms.Stack
