module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Hironaka.Resolution.Algebraic.Kol07.Thm36.SigmaCharts
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import StacksFrontier.AlgebraicGeometry.Descent.IdealSheafFpqcDescent
import StacksFrontier.AlgebraicGeometry.Spaces.BlowupSecondCentreChart

/-!
# A condition which is closed on an fpqc cover is closed

A property of morphisms into a scheme `T` which is stable under precomposition, local for an fpqc
cover, and cut out on each member of the cover by an ideal sheaf, is factorization through a closed
subscheme of `T`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Descent of closed conditions along an fpqc cover. -/
theorem exists_isClosedImmersion_of_fpqc_local_condition {T : Scheme.{u}}
    (P : ∀ ⦃V : Scheme.{u}⦄, (V ⟶ T) → Prop)
    (hcomp : ∀ ⦃V V' : Scheme.{u}⦄ (h : V' ⟶ V) (g : V ⟶ T), P g → P (h ≫ g))
    {I : Type u} {X : I → Scheme.{u}} (q : ∀ i, X i ⟶ T)
    (hq : Presieve.ofArrows X q ∈ Scheme.fpqcPrecoverage T)
    (J : ∀ i, (X i).IdealSheafData)
    (hJ : ∀ (i : I) (V : Scheme.{u}) (g : V ⟶ X i), (J i).comap g = ⊥ ↔ P (g ≫ q i))
    (hloc : ∀ (V : Scheme.{u}) (g : V ⟶ T), (∀ i, P (pullback.fst g (q i) ≫ g)) → P g) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ T), IsClosedImmersion p ∧
      ∀ (V : Scheme.{u}) (g : V ⟶ T), P g ↔ ∃ b : V ⟶ Z, b ≫ p = g := by
  have hcompat : ∀ i j, (J i).comap (pullback.fst (q i) (q j)) =
      (J j).comap (pullback.snd (q i) (q j)) := by
    intro i j
    refine Scheme.IdealSheafData.eq_of_forall_le_ker_iff fun {V} r => ?_
    rw [Scheme.IdealSheafData.le_ker_iff_comap_eq_bot,
      Scheme.IdealSheafData.le_ker_iff_comap_eq_bot, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, hJ, hJ, Category.assoc, Category.assoc,
      pullback.condition]
  obtain ⟨K, hK⟩ := Stacks.AlgebraicGeometry.Scheme.IdealSheafData.exists_comap_eq_of_fpqc
    q hq J hcompat
  have hKi : ∀ (V : Scheme.{u}) (g : V ⟶ T) (i : I),
      (K.comap g).comap (pullback.fst g (q i)) = ⊥ ↔ P (pullback.fst g (q i) ≫ g) := by
    intro V g i
    rw [← Scheme.IdealSheafData.comap_comp, pullback.condition,
      Scheme.IdealSheafData.comap_comp, hK, hJ]
  have key : ∀ (V : Scheme.{u}) (g : V ⟶ T), K.comap g = ⊥ ↔ P g := by
    intro V g
    constructor
    · intro h
      refine hloc V g fun i => (hKi V g i).1 ?_
      rw [h, Scheme.IdealSheafData.comap_bot]
    · intro h
      have hbot : ∀ i, (K.comap g).comap (pullback.fst g (q i)) = ⊥ := fun i =>
        (hKi V g i).2 (hcomp _ g h)
      have hflat := (Scheme.ofArrows_mem_precoverage_iff @Flat).1 hq.2
      have : ∀ i, Flat (q i) := hflat.2
      have : ∀ i, Flat (pullback.fst g (q i)) := fun i => inferInstance
      let d := Sigma.desc (fun i => pullback.fst g (q i))
      have : Flat d := Hironaka.Resolution.flat_sigmaDesc _
      have : Surjective d := ⟨fun x => by
        obtain ⟨i, y, hy⟩ := hflat.1 (g x)
        obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
        refine ⟨(Sigma.ι (fun i => pullback g (q i)) i) z, ?_⟩
        rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
        exact hz⟩
      refine Stacks.AlgebraicGeometry.Scheme.IdealSheafData.comap_injective_of_flat_of_surjective d ?_
      rw [Scheme.IdealSheafData.comap_bot]
      refine Scheme.IdealSheafData.ext_of_comap_openCover
        (sigmaOpenCover (fun i => pullback g (q i))) fun (i : I) => ?_
      have e : Sigma.ι (fun i => pullback g (q i)) i ≫ d = pullback.fst g (q i) :=
        Sigma.ι_comp_desc _ _
      rw [Scheme.IdealSheafData.comap_bot, ← Scheme.IdealSheafData.comap_comp]
      exact (congrArg (fun m => (K.comap g).comap m) e).trans (hbot i)
  refine ⟨K.subscheme, K.subschemeι, inferInstance, fun V g => ?_⟩
  rw [← key, Stacks.AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_bot_iff_exists]

end HodgeAtoms
