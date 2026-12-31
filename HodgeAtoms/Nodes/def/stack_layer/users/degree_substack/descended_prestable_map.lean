module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic

/-! # The descended prestable map -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- Package the descended map: given a `P`-pointed prestable family with total space
isomorphic to `pullback (π₀) (φ₀₁)` compatibly, and a map `f₀ : C0 ⟶ Y` over the base,
there is a prestable map over `T1` with curve `P` whose map to `Y` lifts `f₀` across the
pullback. -/
@[blueprint "def.stack_layer.users.degree_substack.descended_prestable_map"]
theorem descended_prestable_map
    (T0 T1 S : Scheme.{u}) (C0 : Scheme.{u}) (Y : Scheme.{u})
    (π0 : C0 ⟶ T0) (φ01 : T1 ⟶ T0)
    (sY : Y ⟶ S) (sT1 : T1 ⟶ S) (sT0 : T0 ⟶ S)
    (P : TauCeti.AlgebraicGeometry.PointedPrestableFamily T1 n)
    (i : P.total ≅ Limits.pullback π0 φ01)
    (hi : i.hom ≫ Limits.pullback.snd π0 φ01 = P.toBase)
    (f0 : C0 ⟶ Y)
    (hmapR : f0 ≫ sY = π0 ≫ sT0)
    (hcompat : φ01 ≫ sT0 = sT1) :
    ∃ F : TauCeti.AlgebraicGeometry.PrestableMap (Limits.pullback.snd sY sT1) n,
        ∃ iF : F.curve.total ≅ P.total,
          iF.inv ≫ (F.map ≫ Limits.pullback.fst sY sT1) =
            i.hom ≫ Limits.pullback.fst π0 φ01 ≫ f0 ∧
          iF.hom ≫ P.toBase = F.curve.toBase ∧
          ∀ i', F.curve.marking i' ≫ iF.hom = P.marking i' := by
  let f : P.total ⟶ Y := i.hom ≫ Limits.pullback.fst π0 φ01 ≫ f0
  let F : TauCeti.AlgebraicGeometry.PrestableMap (Limits.pullback.snd sY sT1) n :=
    { curve := P
      map := Limits.pullback.lift f P.toBase
        (by
          calc f ≫ sY = (i.hom ≫ Limits.pullback.fst π0 φ01 ≫ f0) ≫ sY := rfl
            _ = ((i.hom ≫ Limits.pullback.fst π0 φ01) ≫ f0) ≫ sY := by rw [← Category.assoc]
            _ = (i.hom ≫ Limits.pullback.fst π0 φ01) ≫ (f0 ≫ sY) := by simp only [Category.assoc]
            _ = (i.hom ≫ Limits.pullback.fst π0 φ01) ≫ (π0 ≫ sT0) := by rw [hmapR]
            _ = (i.hom ≫ (Limits.pullback.fst π0 φ01 ≫ π0)) ≫ sT0 := by simp only [Category.assoc]
            _ = (i.hom ≫ (Limits.pullback.snd π0 φ01 ≫ φ01)) ≫ sT0 := by
                rw [Limits.pullback.condition]
            _ = ((i.hom ≫ Limits.pullback.snd π0 φ01) ≫ φ01) ≫ sT0 := by rw [← Category.assoc]
            _ = (P.toBase ≫ φ01) ≫ sT0 := by rw [hi]
            _ = P.toBase ≫ sT1 := by rw [Category.assoc, hcompat])
      w := Limits.pullback.lift_snd _ _ _ }
  refine ⟨F, Iso.refl _, ?_, ?_, ?_⟩
  · rw [show (Iso.refl _).inv = 𝟙 _ from rfl, Category.id_comp]
    exact Limits.pullback.lift_fst _ _ _
  · show (Iso.refl _).hom ≫ P.toBase = P.toBase
    rw [show (Iso.refl _).hom = 𝟙 _ from rfl, Category.id_comp]
  · intro i'
    show F.curve.marking i' ≫ (Iso.refl _).hom = P.marking i'
    rw [show (Iso.refl _).hom = 𝟙 _ from rfl, Category.comp_id]

end HodgeAtoms.Stack
