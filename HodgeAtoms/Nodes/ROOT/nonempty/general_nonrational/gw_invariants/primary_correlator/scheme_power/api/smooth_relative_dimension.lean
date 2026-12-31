module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- An n-fold fibre power of a smooth S-scheme of relative dimension d has relative dimension n*d. -/
@[blueprint "gw_scheme_power_smooth_relative_dimension"]
theorem schemePower_smoothOfRelativeDimension {S : Scheme.{u}} (Y : Over S)
    (d n : ℕ) [SmoothOfRelativeDimension d Y.hom] :
    SmoothOfRelativeDimension (n * d) (schemePower Y n).hom := by
  let cone (k : ℕ) : Fan (fun _ : Fin k => Y) := Fan.mk (schemePower Y k)
    (fun i => Over.homMk (WidePullback.π (fun _ : Fin k => Y.hom) i)
      (WidePullback.π_arrow (fun _ : Fin k => Y.hom) i))
  have lim (k : ℕ) : IsLimit (cone k) := Fan.IsLimit.mk _ (fun s => schemePowerLift Y k s.proj)
    (fun s i => Over.OverMorphism.ext (WidePullback.lift_π _ _ _ _ i))
    (by
      intro s m hm
      apply Over.OverMorphism.ext
      apply WidePullback.hom_ext
      · intro i
        change m.left ≫ WidePullback.π (fun _ : Fin k => Y.hom) i =
          WidePullback.lift s.pt.hom (fun j => (s.proj j).left) (fun j => Over.w (s.proj j)) ≫
            WidePullback.π (fun _ : Fin k => Y.hom) i
        rw [WidePullback.lift_π]
        exact congrArg CommaMorphism.left (hm i)
      · change m.left ≫ WidePullback.base (fun _ : Fin k => Y.hom) =
          WidePullback.lift s.pt.hom (fun j => (s.proj j).left) (fun j => Over.w (s.proj j)) ≫
            WidePullback.base (fun _ : Fin k => Y.hom)
        rw [WidePullback.lift_base]
        exact Over.w m)
  induction n with
  | zero =>
    let g : S ⟶ widePullback S (fun _ : Fin 0 => Y.left) (fun _ => Y.hom) :=
      WidePullback.lift (𝟙 S) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    have : IsIso (schemePower Y 0).hom := by
      refine ⟨⟨g, ?_, ?_⟩⟩
      · apply WidePullback.hom_ext
        · exact fun i => i.elim0
        · change (WidePullback.base (fun _ : Fin 0 => Y.hom) ≫ g) ≫
            WidePullback.base (fun _ : Fin 0 => Y.hom) =
            𝟙 _ ≫ WidePullback.base (fun _ : Fin 0 => Y.hom)
          rw [Category.assoc, Category.id_comp]
          have h : g ≫ WidePullback.base (fun _ : Fin 0 => Y.hom) = 𝟙 S :=
            WidePullback.lift_base _ _ _ _
          rw [h, Category.comp_id]
      · exact WidePullback.lift_base _ _ _ _
    rw [Nat.zero_mul]
    infer_instance
  | succ k ih =>
    let P := schemePower Y k
    let e := (lim (k + 1)).conePointUniqueUpToIso
      (extendFanIsLimit (fun _ : Fin (k + 1) => Y) (lim k)
        (IsLimit.pullbackConeEquivBinaryFanFunctor (pullbackIsPullback Y.hom P.hom)))
    have : IsIso e.hom.left := ⟨⟨e.inv.left,
      congrArg CommaMorphism.left e.hom_inv_id,
      congrArg CommaMorphism.left e.inv_hom_id⟩⟩
    have w : e.hom.left ≫ pullback.fst Y.hom P.hom ≫ Y.hom = (schemePower Y (k + 1)).hom :=
      Over.w e.hom
    have : SmoothOfRelativeDimension (k * d) P.hom := ih
    have : SmoothOfRelativeDimension (k * d) (pullback.fst Y.hom P.hom) := inferInstance
    have hcomp : SmoothOfRelativeDimension (k * d + d) (pullback.fst Y.hom P.hom ≫ Y.hom) :=
      smoothOfRelativeDimension_comp (n := k * d) (m := d) (pullback.fst Y.hom P.hom) Y.hom
    have he : SmoothOfRelativeDimension 0 e.hom.left := inferInstance
    rw [← w, show (k + 1) * d = 0 + (k * d + d) by ring]
    exact @smoothOfRelativeDimension_comp 0 (k * d + d) _ _ e.hom.left _
      (pullback.fst Y.hom P.hom ≫ Y.hom) he hcomp

end HodgeAtoms
