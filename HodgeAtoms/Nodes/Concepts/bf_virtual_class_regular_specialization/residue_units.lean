module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ResidueFieldFactorization
import TauCeti.AlgebraicGeometry.Limits.Coproduct

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Assemble a unit on a disjoint union of affine schemes without any
finiteness requirement on the indexing set. -/
theorem regularSpecialization_sigmaUnit {I : Type u} (R : I → CommRingCat.{u})
    (s : ∀ i, (R i)ˣ) :
    ∃ v : Γ(∐ fun i => Spec (R i), ⊤)ˣ, ∀ i,
      (Sigma.ι (fun j => Spec (R j)) i).appTop v.val = (Scheme.ΓSpecIso (R i)).inv (s i).val := by
  let S := CommRingCat.of (∀ i, R i)
  let t : Sˣ := ⟨fun i => (s i).val, fun i => ((s i)⁻¹).val,
    funext fun i => (s i).val_inv, funext fun i => (s i).inv_val⟩
  let w := Units.map (Scheme.ΓSpecIso S).inv.hom.toMonoidHom t
  refine ⟨Units.map (sigmaSpec R).appTop.hom.toMonoidHom w, fun i => ?_⟩
  change (Sigma.ι (fun j => Spec (R j)) i).appTop ((sigmaSpec R).appTop w.val) = _
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ι_sigmaSpec]
  let f : S ⟶ R i := CommRingCat.ofHom (Pi.evalRingHom _ i)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality f).symm) t.val

/-- Units indexed by pairwise incomparable chart points give a unit on
every reduced test above them. Every field evaluation is a restriction
of the prescribed unit at the corresponding chart point. -/
theorem regularSpecialization_residueUnits {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsReduced Y]
    (f : Y ⟶ X) (E : Set X) (hE : ∀ x x' : E, x.val ⤳ x'.val → x.val = x'.val)
    (hf : ∀ y : Y, f y ∈ E) (s : ∀ x : E, (X.residueField x.val)ˣ) :
    ∃ v : Γ(Y, ⊤)ˣ, ∀ (K : Type u) [Field K] (i : Spec (.of K) ⟶ Y),
      ∃ (x : E) (j : Spec (.of K) ⟶ Spec (X.residueField x.val)),
        j ≫ X.fromSpecResidueField x.val = i ≫ f ∧
        i.appTop v.val = j.appTop ((Scheme.ΓSpecIso (X.residueField x.val)).inv (s x).val) := by
  let R := fun x : E => X.residueField x.val
  let D := fun x : E => Spec (R x)
  obtain ⟨g, hg⟩ := Stacks.AlgebraicGeometry.exists_factorization_through_residueFields f E hE hf
  obtain ⟨w, hw⟩ := regularSpecialization_sigmaUnit R s
  refine ⟨Units.map g.appTop.hom.toMonoidHom w, ?_⟩
  intro K _ i
  let z : Spec (.of K) := Classical.arbitrary _
  obtain ⟨x, y, hy⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective D ((i ≫ g) z)
  have h : Set.range (i ≫ g) ⊆ Set.range (Sigma.ι D x) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨y, hy.trans (congrArg (i ≫ g) (Subsingleton.elim z a))⟩
  let j := IsOpenImmersion.lift (Sigma.ι D x) (i ≫ g) h
  have hj : j ≫ Sigma.ι D x = i ≫ g := IsOpenImmersion.lift_fac _ _ _
  refine ⟨x, j, ?_, ?_⟩
  · rw [← hg, ← Category.assoc, ← hj, Category.assoc, Sigma.ι_comp_desc]
  · change i.appTop (g.appTop w.val) = j.appTop ((Scheme.ΓSpecIso (R x)).inv (s x).val)
    rw [← hw, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← hj,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

end HodgeAtoms.Stack
