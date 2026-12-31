module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.AlgebraicGeometry.Pullbacks

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Base change of a morphism of prestable maps is compatible with the maps to the target
and with the markings. -/
theorem prestableMap_pullback_compat {V S T : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    {F : PrestableMap q n} {G : PrestableMap q m}
    {ρ : F.curve.total ⟶ G.curve.total}
    (hbase : ρ ≫ G.curve.toBase = F.curve.toBase)
    (hmap : ρ ≫ G.map = F.map)
    (k : Fin m → Fin n)
    (hmarks : ∀ i : Fin m, F.curve.marking (k i) ≫ ρ = G.curve.marking i)
    (g : T ⟶ S) :
    let ρg : (F.pullback g).curve.total ⟶ (G.pullback g).curve.total :=
      Limits.pullback.map F.curve.toBase g G.curve.toBase g ρ (𝟙 T) (𝟙 S)
        (by simpa using hbase.symm) (by simp)
    ρg ≫ (G.pullback g).map = (F.pullback g).map ∧
      ∀ i : Fin m,
        (F.pullback g).curve.marking (k i) ≫ ρg = (G.pullback g).curve.marking i := by
  intro ρg
  have hFtoBase : (F.pullback g).curve.toBase =
      Limits.pullback.snd F.curve.toBase g :=
    PointedPrestableFamily.pullback_toBase F.curve g
  have hGtoBase : (G.pullback g).curve.toBase =
      Limits.pullback.snd G.curve.toBase g :=
    PointedPrestableFamily.pullback_toBase G.curve g
  have hρfst : ρg ≫ Limits.pullback.fst G.curve.toBase g =
      Limits.pullback.fst F.curve.toBase g ≫ ρ :=
    Limits.pullback.lift_fst _ _ _
  have hρsnd : ρg ≫ Limits.pullback.snd G.curve.toBase g =
      Limits.pullback.snd F.curve.toBase g :=
    (Limits.pullback.lift_snd _ _ _).trans
      (Category.comp_id (Limits.pullback.snd F.curve.toBase g))
  have hmapG : (G.pullback g).map ≫ Limits.pullback.snd q g =
      Limits.pullback.snd G.curve.toBase g := by
    rw [← hGtoBase]
    exact (G.pullback g).w
  have hmapF : (F.pullback g).map ≫ Limits.pullback.snd q g =
      Limits.pullback.snd F.curve.toBase g := by
    rw [← hFtoBase]
    exact (F.pullback g).w
  constructor
  · apply Limits.pullback.hom_ext (f := q) (g := g)
    · exact (Category.assoc _ _ _).trans
        ((congrArg (fun k => ρg ≫ k) (G.pullback_map_fst g)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (fun k => k ≫ G.map) hρfst).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (fun k => Limits.pullback.fst F.curve.toBase g ≫ k) hmap).trans
                  (F.pullback_map_fst g).symm)))))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (fun k => ρg ≫ k) hmapG).trans
          (hρsnd.trans hmapF.symm))
  · intro i
    have hmF : (F.pullback g).curve.marking (k i) ≫
          Limits.pullback.fst F.curve.toBase g = g ≫ F.curve.marking (k i) :=
      PointedPrestableFamily.pullback_marking_fst F.curve g (k i)
    have hmG : (G.pullback g).curve.marking i ≫
          Limits.pullback.fst G.curve.toBase g = g ≫ G.curve.marking i :=
      PointedPrestableFamily.pullback_marking_fst G.curve g i
    have hsF : (F.pullback g).curve.marking (k i) ≫
          Limits.pullback.snd F.curve.toBase g = 𝟙 T :=
      PointedPrestableFamily.pullback_marking_snd F.curve g (k i)
    have hsG : (G.pullback g).curve.marking i ≫
          Limits.pullback.snd G.curve.toBase g = 𝟙 T :=
      PointedPrestableFamily.pullback_marking_snd G.curve g i
    apply Limits.pullback.hom_ext (f := G.curve.toBase) (g := g)
    · calc
        ((F.pullback g).curve.marking (k i) ≫ ρg) ≫
              Limits.pullback.fst G.curve.toBase g
            = (F.pullback g).curve.marking (k i) ≫
                (ρg ≫ Limits.pullback.fst G.curve.toBase g) :=
              Category.assoc _ _ _
        _ = (F.pullback g).curve.marking (k i) ≫
              (Limits.pullback.fst F.curve.toBase g ≫ ρ) := by rw [hρfst] <;> rfl
        _ = ((F.pullback g).curve.marking (k i) ≫
              Limits.pullback.fst F.curve.toBase g) ≫ ρ :=
              (Category.assoc _ _ _).symm
        _ = (g ≫ F.curve.marking (k i)) ≫ ρ := by rw [hmF] <;> rfl
        _ = g ≫ (F.curve.marking (k i) ≫ ρ) := Category.assoc _ _ _
        _ = g ≫ G.curve.marking i := by rw [hmarks i] <;> rfl
        _ = (G.pullback g).curve.marking i ≫
              Limits.pullback.fst G.curve.toBase g := hmG.symm
    · calc
        ((F.pullback g).curve.marking (k i) ≫ ρg) ≫
              Limits.pullback.snd G.curve.toBase g
            = (F.pullback g).curve.marking (k i) ≫
                (ρg ≫ Limits.pullback.snd G.curve.toBase g) :=
              Category.assoc _ _ _
        _ = (F.pullback g).curve.marking (k i) ≫
              Limits.pullback.snd F.curve.toBase g := by rw [hρsnd] <;> rfl
        _ = 𝟙 T := hsF
        _ = (G.pullback g).curve.marking i ≫
              Limits.pullback.snd G.curve.toBase g := hsG.symm

end HodgeAtoms
